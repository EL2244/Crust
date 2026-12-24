//! Key generation in any of the three forms, with the bytes that a test needs to play one party again.
use pingo::bound::Form;
use pingo::key::Store;
use pingo::params::Row;
use pingo::{Abort, bound, keygen};

pub enum Run {
    Plain(keygen::KeyGen),
    Bound(bound::KeyGen),
}

/// The next run or the string for the disk, and the message.
pub type Step = (Result<Run, Vec<u8>>, Vec<u8>);

/// A whole run on one description: the replies to party 0, the last of which is the certificate, and all strings.
pub struct Tape {
    pub row: Row,
    pub form: Option<Form>,
    pub description: Vec<u8>,
    pub fresh: u8,
    pub replies: Vec<Vec<u8>>,
    pub stored: Vec<Vec<u8>>,
}

impl Tape {
    pub fn start(&self, i: usize) -> Result<(Run, Vec<u8>), Abort> {
        let (seed, d, fresh) = ([i as u8; 64], &self.description, [self.fresh; 64]);
        match self.form {
            None => {
                keygen::KeyGen::start(&seed, &keygen::digest(d), i, d, &fresh).map(|x| (Run::Plain(x.0), x.1))
            }
            Some(_) => bound::KeyGen::start(&seed, &keygen::digest(d), i, d, &[7; 32], &fresh)
                .map(|x| (Run::Bound(x.0), x.1)),
        }
    }

    pub fn reply(run: Run, msg: &[u8]) -> Result<Step, Abort> {
        Ok(match run {
            Run::Plain(k) => match k.reply(msg)? {
                keygen::Next::Send(k, out) => (Ok(Run::Plain(*k)), out),
                keygen::Next::Certify(_, mut stored, out) => (Err(std::mem::take(&mut *stored)), out),
            },
            Run::Bound(k) => match k.reply(msg)? {
                bound::Next::Send(k, out) => (Ok(Run::Bound(*k)), out),
                bound::Next::Certify(_, mut stored, out) => (Err(std::mem::take(&mut *stored)), out),
            },
        })
    }

    /// The first run from these bytes on that passes its key check.
    pub fn new(row: Row, form: Option<Form>, fresh: u8) -> Tape {
        let mut t = Tape::described(row, form, fresh);
        while !t.play() {
            t.fresh += 1;
        }
        t
    }

    /// The description alone.
    pub fn described(row: Row, form: Option<Form>, fresh: u8) -> Tape {
        let keys: Vec<_> = (0..row.n).map(|i| keygen::enrol(&[i as u8; 64])).collect();
        let description = match form {
            None => keygen::describe(&row, &keys),
            Some(form) => bound::describe(form, &row, &keys),
        };
        let (replies, stored) = (Vec::new(), Vec::new());
        Tape { row, form, description: description.unwrap(), fresh, replies, stored }
    }

    fn play(&mut self) -> bool {
        let mut plain = keygen::Relay::new(&self.description).ok();
        let mut other = bound::Relay::new(&self.description).ok();
        let mut relay = |sent: &[Vec<u8>]| match (&mut plain, &mut other) {
            (Some(r), _) => r.round(sent).unwrap(),
            (_, r) => r.as_mut().unwrap().round(sent).unwrap(),
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..self.row.n).map(|i| self.start(i).unwrap()).unzip();
        self.replies.clear();
        self.stored.clear();
        for _ in 0..4 {
            let replies = relay(&sent);
            sent.clear();
            for (i, k) in std::mem::take(&mut runs).into_iter().enumerate() {
                let Ok((next, out)) = Tape::reply(k, &replies[i]) else { return false };
                match next {
                    Ok(k) => runs.push(k),
                    Err(stored) => self.stored.push(stored),
                }
                sent.push(out);
            }
            self.replies.push(replies[0].clone());
        }
        self.replies.push(relay(&sent).swap_remove(0));
        true
    }

    pub fn kid(&self) -> [u8; 64] {
        keygen::named(&self.stored[0]).unwrap().1
    }

    /// Loads the string of party i as filed under a kid and a party.
    pub fn load<T>(
        &self,
        filed: (&[u8; 64], usize),
        i: usize,
        then: impl Fn(&Store) -> T,
    ) -> Result<T, Abort> {
        let (d, stored, certificate) = (&self.description, &self.stored[i], &self.replies[4]);
        match self.form {
            None => keygen::load(d, filed, stored, certificate).map(|s| then(&s)),
            Some(_) => bound::load(d, filed, stored, certificate, &[7; 32]).map(|s| then(s.plain())),
        }
    }
}
