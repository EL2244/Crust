//! A list that a test plays by hand, message by message.
use super::World;
use frazil::coordinator::{entry, list_entry, response, xor};
use frazil::profile::Form;
use frazil::view::{self, Name};
use frazil::{Abort, Announcement, Approval, Waiting, garble};
use seed_engine::large::{self, Six};
use seed_engine::program::members;
use seed_engine::{Set, wire};

/// The keys of the signers for b = 0 and 1.
pub type Keys = [Vec<Vec<u8>>; 2];

/// The coordinator's side of one list.
pub struct Play {
    pub signers: Set,
    pub message: Vec<u8>,
    pub coin: Name,
    pub positions: Vec<(Name, Name)>,
    pub mu: [u8; 64],
    pub first: [u8; 64],
    pub d: [u8; 64],
    /// The reported coin, the true reply to the last round, and the entry that is out with its answers so far.
    pub shown: Vec<u8>,
    pub reply: Vec<u8>,
    pub out: Vec<u8>,
    pub answers: Vec<Option<Vec<u8>>>,
    /// The positions that were named before the last Step, those that it named, and those with bodies.
    pub named: usize,
    pub asked: usize,
    pub sent: usize,
    pub chains: Vec<[u8; 64]>,
    /// For each opened position the keys that were read, for b = 0 and 1, and the response if it is short.
    pub opened: Vec<(Keys, Option<Vec<u32>>)>,
    /// The locked points of the last one, by rank.
    pub locked: Vec<Vec<u8>>,
    /// Whether its List comes with an announcement.
    pub announced: bool,
    /// Whether the index goes first.
    pub index: bool,
}

impl Play {
    /// A List that is not sent yet.
    pub fn new(w: &World, signers: Set, message: &[u8], coin: Name, positions: &[(Name, Name)]) -> Play {
        let group = w.parties[0].group();
        let mu = mldsa::hash::mu(group.tr(), b"", message).unwrap();
        let digests: Vec<_> = positions.iter().map(|x| (w.coordinator.kept(&x.0).unwrap().d, x.1)).collect();
        let first = view::list(group, signers, &mu, &coin, &digests);
        Play {
            signers,
            message: message.to_vec(),
            coin,
            positions: positions.to_vec(),
            mu,
            first,
            d: first,
            shown: Vec::new(),
            reply: Vec::new(),
            out: list_entry(&w.p, signers, &coin, positions),
            answers: vec![None; w.p.t],
            named: 0,
            asked: 0,
            sent: 0,
            chains: Vec::new(),
            opened: Vec::new(),
            locked: Vec::new(),
            announced: false,
            index: false,
        }
    }

    /// The same under a key with two forms of lists.
    pub fn formed(mut self, index: bool) -> Play {
        self.first = seed_engine::hash::digest("frazil/form", &[&self.first, &[index as u8]]);
        (self.d, self.out[0], self.index) = (self.first, 5 * index as u8, index);
        self
    }

    /// The kind of its showings.
    pub fn shows(&self) -> u8 {
        if self.index { 6 } else { view::SHOW }
    }

    /// A List on the next free items of the coordinator.
    pub fn fresh(w: &mut World, signers: Set, message: &[u8], count: usize) -> Play {
        let (three, c) = (w.p.form == Form::Three, &mut w.coordinator);
        let all: Vec<_> = (0..count).map(|_| c.draw(0)).collect();
        let all: Vec<_> = all.into_iter().map(|a| (a, if three { c.draw(1) } else { a })).collect();
        let coin = c.draw(2);
        Play::new(w, signers, message, coin, &all)
    }

    /// An approval of this list.
    pub fn approval(&self, w: &World) -> Option<Approval> {
        Approval::new(w.parties[0].group(), self.signers, b"", &self.message)
    }

    /// Hands the entry that is out to the signer of this rank.
    pub fn hand(&mut self, w: &mut World, rank: usize) -> Result<(), Abort> {
        let announcement = Announcement::new(w.parties[0].group(), self.signers, b"", &self.message).unwrap();
        let (approval, j, out) = (self.approval(w), members(self.signers)[rank], &self.out);
        let party = &mut w.parties[j];
        let answer =
            if self.announced { party.announce(announcement, out) } else { party.sign(approval, out) };
        self.answers[rank] = Some(answer?);
        Ok(())
    }

    /// What Party::waiting gives for this list.
    pub fn waiting(&self) -> Waiting {
        Waiting { list: self.first, mu: self.mu, signers: self.signers, coin: self.coin }
    }

    /// The late approval at the signer of this rank.
    pub fn approve(&self, w: &mut World, rank: usize) -> Result<(), Abort> {
        let approval = self.approval(w).unwrap();
        w.parties[members(self.signers)[rank]].approve(approval, &self.first)
    }

    /// Hands it to all, and reads the answers.
    pub fn round(&mut self, w: &mut World) -> Result<(), Abort> {
        (0..w.p.t).try_for_each(|rank| self.hand(w, rank))?;
        assert!(self.read(w));
        Ok(())
    }

    /// Puts out a Step with this reply.
    pub fn step(&mut self, w: &World, count: usize, reply: &[u8]) {
        if self.shown.is_empty() {
            self.shown = reply.to_vec();
        }
        let (from, view) = (self.named + self.asked, (&self.mu, &self.shown[..], &self.first));
        let named = self.positions.iter().enumerate().skip(from).take(count);
        let all: Vec<u8> = named.flat_map(|(i, x)| w.coordinator.challenge(view, i, &x.0)).collect();
        (self.named, self.asked, self.d) = (from, count, view::step(&self.d, count, &all, reply));
        self.out = entry(view::STEP, &self.coin, &[&[count as u8], reply]);
        self.answers.fill(None);
    }

    /// A Step with the true reply, to all.
    pub fn go(&mut self, w: &mut World, count: usize) -> Result<(), Abort> {
        self.step(w, count, &self.reply.clone());
        self.round(w)
    }

    /// The entry that shows signer rank the accept key that was read at a position.
    pub fn show(&self, position: usize, rank: usize) -> Vec<u8> {
        entry(self.shows(), &self.coin, &[&[position as u8], &self.opened[position].0[1][rank]])
    }

    /// Reads the answers of all signers, and opens all bodies, on either key behind a pass. False if a length does not fit.
    pub fn read(&mut self, w: &World) -> bool {
        let (p, all) = (w.p, members(self.signers));
        let answers: Vec<_> = self.answers.iter().map(|x| x.clone().unwrap()).collect();
        if self.shown.is_empty() {
            self.reply = xor(&answers, 0, 64);
            return true;
        }
        let three = p.form == Form::Three;
        let (bodies, masks) = if three { (self.named - self.sent, self.asked) } else { (self.asked, 0) };
        let rest = self.index as usize * (wire::bytes(p.bundles(), 23) - 8);
        let (mut at, each) = (0, view::body_bytes(&p) - rest);
        let keys = 32 * p.t * (self.sent == 0) as usize + Six::BYTES * (p.late() + 1) * three as usize;
        let len = keys * (bodies > 0) as usize + each * bodies + wire::bytes(masks, 49);
        if answers.iter().any(|a| a.len() != len) {
            return false;
        }
        for l in 0..p.t * (self.sent == 0 && bodies > 0) as usize {
            self.chains.push(view::chain(self.start(w), all[l], &xor(&answers, at, 32)));
            at += 32;
        }
        for g in 0..(p.late() + 1) * (three && bodies > 0) as usize {
            let (mut key, part) = (Vec::new(), |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap());
            answers.iter().fold(Six::default(), |s, a| s.plus(&part(a))).encode(&mut key);
            self.chains[g] = view::kept(&self.chains[g], &key);
            at += Six::BYTES;
        }
        for _ in 0..bodies {
            self.open(w, answers.iter().map(|a| a[at..at + each].to_vec()).collect());
            (at, self.sent) = (at + each, self.sent + 1);
        }
        let terms: Vec<_> = answers.iter().map(|a| large::take(&a[at..], masks).unwrap()).collect();
        let sums: Vec<_> = (0..masks).map(|i| terms.iter().fold(0, |s, x| large::add(s, x[i]))).collect();
        self.reply.clear();
        wire::put_wide(&mut self.reply, &sums, 49);
        true
    }

    fn open(&mut self, w: &World, mut parts: Vec<Vec<u8>>) {
        let (p, all, i) = (w.p, members(self.signers), self.sent);
        let locked = if self.index { 8 } else { wire::bytes(p.bundles(), 23) };
        let (name, cut) = (self.positions[i].0, parts[0].len() - locked);
        let kept = w.coordinator.kept(&name).unwrap();
        (0..p.t).for_each(|j| view::wrap(&self.d, i, &self.chains[j], &mut parts[j]));
        let terms: Vec<_> = parts.iter().map(|x| x[..cut].to_vec()).collect();
        let keys: Keys = match &kept.left {
            None => [0, 1].map(|_| (0..p.t).map(|l| xor(&parts, 32 * l, 32)).collect()),
            Some(left) => {
                match garble::open(w.parties[0].group(), (&name.batch, name.index), left, &terms, 0) {
                    Some(both) => both.map(|x| all.iter().map(|&l| x[l].to_vec()).collect()),
                    None => [vec![vec![0; 64]; p.t], vec![vec![0; 64]; p.t]],
                }
            }
        };
        let mut points: Vec<_> = parts.iter().map(|x| x[cut..].to_vec()).collect();
        self.locked = points.clone();
        (0..p.t).for_each(|j| self.lock(w, &self.d, (i, all[j]), &keys[1][j], &mut points[j]));
        let zero = points.iter().all(|x| *x == [0; 8]).then(Vec::new);
        let z = if self.index { zero } else { response(&p, self.signers, &points, &kept.e) };
        (0..p.t)
            .for_each(|j| self.chains[j] = view::rejected(&self.chains[j], &keys[z.is_some() as usize][j]));
        self.opened.push((keys, z));
    }

    /// The digest on which chains start.
    pub fn start(&self, _w: &World) -> &[u8; 64] {
        #[cfg(feature = "sealed")]
        if _w.p.sealed() && _w.rules & frazil::rule::TAGS == 0 {
            return &self.d;
        }
        &self.first
    }

    /// The lock on the point of holder j at position i.
    pub fn lock(&self, _w: &World, d: &[u8; 64], (i, j): (usize, usize), key: &[u8], point: &mut [u8]) {
        #[cfg(feature = "sealed")]
        frazil::sealed::lock((_w.p.sealed(), &self.positions[i].1), d, (i, j), key, point);
        #[cfg(not(feature = "sealed"))]
        view::lock(d, i, j, key, point);
    }

    /// The first position that passed.
    pub fn passed(&self) -> Option<usize> {
        self.opened.iter().position(|x| x.1.is_some())
    }
}
