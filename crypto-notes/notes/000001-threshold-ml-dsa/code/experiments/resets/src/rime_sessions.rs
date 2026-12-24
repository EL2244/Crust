//! Rime's signing sessions in the masked form, plain and bound.
use crate::algebra::{forge, from_signatures};
use crate::rime_keys::{description, keygen, seed};
use crate::{Forgery, source};
use rime::{Abort, Committed, Group, Session, Signer};

const RESPONSE: usize = 3680;

/// A key whose first T parties sign.
pub struct World {
    group: Group,
    signers: Vec<Signer>,
}

/// What the coordinator holds after Commit. A party's states follow from its draw and these requests.
struct Prepared {
    draws: Vec<u64>,
    handles: Vec<Vec<u8>>,
    salts: Vec<[u8; 32]>,
    commits: Vec<Vec<u8>>,
}

/// The replies of a whole session.
struct Signed {
    message: Vec<u8>,
    reveals: Vec<Vec<u8>>,
    requests: Vec<Vec<u8>>,
    signs: Vec<Vec<u8>>,
}

/// What a copy shows beside a good signer.
#[derive(Debug, PartialEq)]
pub enum Branch {
    /// The copy refuses to sign.
    Refused(Abort),
    /// The copy sends its accept bits and masked responses, and this many signatures combine.
    Answered(usize),
}

impl World {
    /// Honest key generation, for plain or bound sessions.
    pub fn new(t: usize, n: usize, bound: bool) -> World {
        let (d, data) = (description(t, n, bound), keygen(t, n, bound));
        let signers = (1..=t).map(|i| Signer::recover(&seed(i), &d, &data).unwrap()).collect();
        World { group: rime::group(&d, &data).unwrap(), signers }
    }
    fn begin(&self, handles: &[Vec<u8>], salts: &[[u8; 32]]) -> (Session, Vec<Vec<u8>>) {
        Session::begin(&self.group, (1 << self.signers.len()) - 1, handles, salts).unwrap()
    }
    /// A process of signer m from its draw to the state after Commit.
    fn commit(&self, m: usize, draw: u64, request: &[u8]) -> (Committed, Vec<u8>) {
        let offer = self.signers[m].offer(&source("handle", m, draw)).0;
        let (state, _, reply) = self.signers[m].commit(offer, request, &source("next", m, draw)).unwrap();
        (state, reply)
    }
    /// Offer and Commit. The coordinator repeats its salts.
    fn prepare(&self, draws: &[u64]) -> Prepared {
        let t = draws.len();
        let handles: Vec<_> =
            (0..t).map(|m| self.signers[m].offer(&source("handle", m, draws[m])).1).collect();
        let salts: Vec<_> = (0..t).map(|m| source("salt", m, 0)).collect();
        let requests = self.begin(&handles, &salts).1;
        let commits = (0..t).map(|m| self.commit(m, draws[m], &requests[m]).1).collect();
        Prepared { draws: draws.to_vec(), handles, salts, commits }
    }
    /// A coordinator that has sent Reveal, with its Commit and Reveal requests.
    fn coordinator(&self, p: &Prepared, message: &[u8]) -> (Session, Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let (mut session, first) = self.begin(&p.handles, &p.salts);
        session.committed(&self.group, &p.commits).unwrap();
        let second = session.reveal(b"", message).unwrap();
        (session, first, second)
    }
    /// Reveal and Sign on a message. For a signer in absent, the coordinator replays the replies of an old session, and
    /// its Sign requests, which hold all seeds in the clear.
    fn sign(&self, p: &Prepared, message: &[u8], absent: Option<(usize, &Signed)>) -> Result<Signed, Abort> {
        let (mut session, first, second) = self.coordinator(p, message);
        let (mut states, mut reveals, mut signs) = (Vec::new(), Vec::new(), Vec::new());
        let set: u16 = self.signers.iter().map(|x| 1u16 << (x.party() - 1)).sum();
        for (m, signer) in self.signers.iter().enumerate() {
            if let Some((_, old)) = absent.filter(|a| a.0 == m) {
                states.push(None);
                reveals.push(old.reveals[m].clone());
                continue;
            }
            let state = self.commit(m, p.draws[m], &first[m]).0;
            let (state, reply) = signer.reveal(
                signer.read_reveal(state, &second[m])?,
                signer.group().gid(),
                set,
                b"",
                message,
            )?;
            states.push(Some(state));
            reveals.push(reply);
        }
        let third = match absent {
            Some((_, old)) => old.requests.clone(),
            None => session.revealed(&self.group, &reveals)?,
        };
        for (m, state) in states.into_iter().enumerate() {
            signs.push(match state {
                Some(state) => self.signers[m].sign(state, &third[m])?,
                None => absent.unwrap().1.signs[m].clone(),
            });
        }
        Ok(Signed { message: message.to_vec(), reveals, requests: third, signs })
    }
    /// The signature of attempt k, if all signers answered it and it combines.
    fn signature(&self, p: &Prepared, s: &Signed, k: usize) -> Option<Vec<u8>> {
        let bytes = attempts(p).div_ceil(8);
        let mut only = Vec::new();
        for reply in &s.signs {
            let set = |j: usize| reply[j / 8] >> (j % 8) & 1 == 1;
            if !set(k) {
                return None;
            }
            let at = bytes + RESPONSE * (0..k).filter(|&j| set(j)).count();
            let mut flags = vec![0; bytes];
            flags[k / 8] = 1 << (k % 8);
            only.push([&flags, &reply[at..at + RESPONSE]].concat());
        }
        let mut session = self.coordinator(p, &s.message).0;
        session.revealed(&self.group, &s.reveals).ok()?;
        session.signed(&self.group, &only).ok()?
    }

    /// Two messages. The signers in fresh draw anew for the second session, and all others repeat their draws, as hit
    /// parties do and corrupt ones may. It gives whether signer 0 sent the same commitment twice, and a forgery from
    /// two signatures on one attempt, of which it tries three pairs or more.
    pub fn two_sessions(&self, fresh: &[usize]) -> (bool, Option<Forgery>) {
        let t = self.signers.len();
        let one = self.prepare(&vec![0; t]);
        let two = self.prepare(&(0..t).map(|m| u64::from(fresh.contains(&m))).collect::<Vec<_>>());
        let first = self.sign(&one, b"one", None).unwrap();
        let signed: Vec<_> =
            (0..attempts(&one)).filter_map(|k| Some((k, self.signature(&one, &first, k)?))).collect();
        let (again, mut pairs) = (one.commits[0][..64] == two.commits[0][..64], 0);
        for count in 0..20 {
            let second = self.sign(&two, format!("two {count}").as_bytes(), None).unwrap();
            for (k, a) in &signed {
                if let Some(b) = self.signature(&two, &second, *k) {
                    if let Some(s1) = from_signatures(a, &b) {
                        return (again, forge(self.group.public_key(), &s1));
                    }
                    pairs += 1;
                }
            }
            if pairs >= 3 {
                return (again, None);
            }
        }
        panic!("no three pairs of signatures")
    }

    /// All signers sign one message. Then copies taken after Commit meet three further messages. Signer 1 is good if it is
    /// not copied: the coordinator can only replay its replies.
    pub fn copy_after_commit(&self, good: bool) -> Branch {
        let p = self.prepare(&vec![0; self.signers.len()]);
        let first = self.sign(&p, b"one", None).unwrap();
        let mut count = 0;
        for j in 0..3 {
            match self.sign(&p, format!("two {j}").as_bytes(), good.then_some((1, &first))) {
                Err(why) => return Branch::Refused(why),
                Ok(s) => count += (0..attempts(&p)).filter(|&k| self.signature(&p, &s, k).is_some()).count(),
            }
        }
        Branch::Answered(count)
    }
}

fn attempts(p: &Prepared) -> usize {
    (p.commits[0].len() - 128) / 1920
}
