//! A list that a test plays by hand, letter by letter.
use super::World;
use frazil::coordinator::{list_entry, response, xor};
use frazil::view::{self, Name, Picked};
use frazil_robust::rule::{COIN_KEY, KEEPER_KEY};
use frazil_robust::story::{self, TAG};
use frazil_robust::{Abort, Approval, letter};
use harness::Meter;
use mldsa::ring;
use seed_engine::large::{self, Six};
use seed_engine::program::members;
use seed_engine::{Set, fq, wire};

/// An opened position: the chain over each body, the keys that were read, and at a pass mu + c s_1 + e.
pub struct Opened {
    pub chains: Vec<[u8; 64]>,
    pub keys: Vec<Vec<u8>>,
    pub z: Option<Vec<u32>>,
}

/// The coordinator's side of one list.
pub struct Play {
    pub signers: Set,
    pub message: Vec<u8>,
    pub coin: Name,
    pub positions: Vec<(Name, Name)>,
    pub mu: [u8; 64],
    pub first: [u8; 64],
    pub d: [u8; 64],
    /// The reported coin, the true reply to the last round, and the letter that is out with its answers so far.
    pub shown: Vec<u8>,
    pub reply: Vec<u8>,
    pub out: Vec<u8>,
    pub answers: Vec<Option<Vec<u8>>>,
    /// The positions that were named before the last step, those that it named, and those with bodies.
    pub named: usize,
    pub asked: usize,
    pub sent: usize,
    pub picks: Vec<Option<Picked>>,
    pub chains: Vec<[u8; 64]>,
    pub opened: Vec<Opened>,
    /// The rules that the parties leave out.
    pub rules: u64,
}

/// A batch, whose free attempts, kits and coins leave the coordinator's stock.
pub fn stock(w: &mut World) -> [Vec<Name>; 3] {
    w.batch(&mut Meter::new(w.p.n));
    [0, 1, 2].map(|kind| w.coordinator.take(kind))
}

/// c s_1 by place.
pub fn times(w: &World, c: &[i64]) -> Vec<u32> {
    let one = |i: usize| {
        let term = |b: usize| {
            c[b] * w.secret[i - i % 256 + (256 + i % 256 - b) % 256] as i64 * if b > i % 256 { -1 } else { 1 }
        };
        (0..256).map(term).sum::<i64>().rem_euclid(mldsa::Q as i64) as u32
    };
    (0..1280).map(one).collect()
}

/// Twelve factors, the last one 1, under which the first twelve weights sum to zero.
pub fn kernel(weights: &[fq::F]) -> Vec<u32> {
    let mut rows: Vec<Vec<u32>> = (0..11).map(|i| weights[..12].iter().map(|w| w.0[i]).collect()).collect();
    for i in 0..11 {
        let pivot: Vec<_> = rows[i].iter().map(|v| ring::mul(*v, fq::inverse(rows[i][i]))).collect();
        for row in &mut rows {
            *row = row.iter().zip(&pivot).map(|(a, b)| ring::sub(*a, ring::mul(row[i], *b))).collect();
        }
        rows[i] = pivot;
    }
    rows.iter().map(|row| ring::sub(0, row[11])).chain([1]).collect()
}

/// The values at their lanes, from the points of places that f + 1 holders have sent.
pub fn values(w: &World, from: Set, points: &[Vec<u8>]) -> Vec<u32> {
    let all: Vec<_> = points.iter().map(|x| wire::take_residues(x, 1280).unwrap()).collect();
    let weight = |j, i: usize| fq::lagrange_at(from, j, i % w.p.lanes() + 1) as u64;
    let one = |i: usize| {
        members(from)
            .into_iter()
            .zip(&all)
            .map(|(j, x)| weight(j, i) * x[i] as u64 % mldsa::Q as u64)
            .sum::<u64>()
    };
    (0..1280).map(|i| (one(i) % mldsa::Q as u64) as u32).collect()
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
            out: letter::seal(&[(letter::LIST, list_entry(&w.p, signers, &coin, positions)[1..].to_vec())]),
            answers: vec![None; w.p.t],
            named: 0,
            asked: 0,
            sent: 0,
            picks: Vec::new(),
            chains: Vec::new(),
            opened: Vec::new(),
            rules: 0,
        }
    }

    /// A letter with one part on this list.
    pub fn part(&self, kind: u8, rest: &[&[u8]]) -> Vec<u8> {
        let mut out = vec![kind];
        self.coin.put(8, &mut out);
        [&out[..], &rest.concat()].concat()
    }

    /// An approval of this list.
    pub fn approval(&self, w: &World) -> Option<Approval> {
        Approval::new(w.parties[0].group(), b"", &self.message)
    }

    /// Hands the letter that is out to the signer of this rank.
    pub fn hand(&mut self, w: &mut World, rank: usize) -> Result<(), Abort> {
        let approval = self.approval(w);
        self.answers[rank] = Some(w.parties[members(self.signers)[rank]].take(approval, &self.out)?);
        Ok(())
    }

    /// Hands it to all, and reads the answers.
    pub fn round(&mut self, w: &mut World) -> Result<(), Abort> {
        (0..w.p.t).try_for_each(|rank| self.hand(w, rank))?;
        assert!(self.read(w));
        Ok(())
    }

    /// Puts out a step with this reply.
    pub fn step(&mut self, w: &World, count: usize, reply: &[u8]) {
        if self.shown.is_empty() {
            self.shown = reply.to_vec();
        }
        let (from, mut all) = (self.named + self.asked, Vec::new());
        for (i, x) in self.positions.iter().enumerate().skip(from).take(count) {
            self.picks.push(w.coordinator.picked((&self.mu, &self.shown, &self.first), i, &x.0));
            self.picks[i].iter().for_each(|x| view::challenge(&x.pick, &mut all));
        }
        (self.named, self.asked, self.d) = (from, count, view::step(&self.d, count, &all, reply));
        self.out = self.part(letter::NEXT, &[&[count as u8], reply]);
        self.answers.fill(None);
    }

    /// A step with the true reply, to all.
    pub fn go(&mut self, w: &mut World, count: usize) -> Result<(), Abort> {
        self.step(w, count, &self.reply.clone());
        self.round(w)
    }

    /// List, a Mask on all positions and their Release.
    pub fn all(mut self, w: &mut World) -> Result<Play, Abort> {
        self.round(w)?;
        self.go(w, self.positions.len())?;
        self.go(w, 0)?;
        Ok(self)
    }

    /// The part of a kind that shows the signer of this rank the key that was read at a position.
    pub fn show(&self, kind: u8, position: usize, rank: usize, rest: &[u8]) -> Vec<u8> {
        self.part(kind, &[&[position as u8], &self.opened[position].keys[rank], rest])
    }

    /// (D1) for the signer of this rank.
    pub fn dispute(&self, height: usize, rank: usize, dl: u8) -> Vec<u8> {
        let chain = if height > 0 { &self.opened[height - 1].chains[rank][..] } else { &[] };
        self.part(letter::DISPUTE, &[&[height as u8], &[dl; 64], chain])
    }

    /// Reads the answers of all signers, and opens all bodies on the keys that it reads. False if a length does not fit.
    pub fn read(&mut self, w: &World) -> bool {
        let (p, all) = (w.p, members(self.signers));
        let answers: Vec<_> = self.answers.iter().map(|x| x.clone().unwrap()).collect();
        if self.shown.is_empty() {
            self.reply = xor(&answers, 0, 64);
            return true;
        }
        let (bodies, masks, mut at) = (self.named - self.sent, self.asked, 0);
        let (each, keys) = (2 * TAG + view::body_bytes(&p), 32 * p.t * (self.sent == 0) as usize);
        let head = (keys + Six::BYTES * (p.f + 1) + TAG) * (bodies > 0) as usize;
        if answers.iter().any(|a| a.len() != head + each * bodies + wire::bytes(masks, 49)) {
            return false;
        }
        for l in 0..p.t * (self.sent == 0 && bodies > 0) as usize {
            let key = xor(&answers, at, 32 * (self.rules & COIN_KEY == 0) as usize);
            self.chains.push(view::chain(&self.first, all[l], &key));
            at += 32;
        }
        for g in 0..(p.f + 1) * (bodies > 0) as usize {
            let (mut key, part) = (Vec::new(), |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap());
            answers.iter().fold(Six::default(), |s, a| s.plus(&part(a))).encode(&mut key);
            key.truncate(Six::BYTES * (self.rules & KEEPER_KEY == 0) as usize);
            self.chains[g] = view::kept(&self.chains[g], &key);
            at += Six::BYTES;
        }
        for i in 0..bodies {
            self.open(w, answers.iter().map(|a| a[head + each * i..][..each].to_vec()).collect());
            self.sent += 1;
        }
        let terms: Vec<_> =
            answers.iter().map(|a| large::take(&a[head + each * bodies..], masks).unwrap()).collect();
        let sums: Vec<_> = (0..masks).map(|i| terms.iter().fold(0, |s, x| large::add(s, x[i]))).collect();
        self.reply.clear();
        wire::put_wide(&mut self.reply, &sums, 49);
        true
    }

    fn open(&mut self, w: &World, mut parts: Vec<Vec<u8>>) {
        let (p, all, i, chains) = (w.p, members(self.signers), self.sent, self.chains.clone());
        (0..p.t).for_each(|j| view::wrap(&self.d, i, &chains[j], &mut parts[j][2 * TAG..]));
        let keys: Vec<_> = (0..p.t).map(|l| xor(&parts, 2 * TAG + 32 * l, 32)).collect();
        let mut points: Vec<_> = parts.iter().map(|x| x[2 * TAG + 32 * p.t..].to_vec()).collect();
        (0..p.t).for_each(|j| view::lock(&self.d, i, all[j], &keys[j], &mut points[j]));
        let z = response(&p, self.signers, &points, &w.coordinator.kept(&self.positions[i].0).unwrap().e);
        let tags = (0..p.t).all(|j| story::tag(&self.d, i, all[j], 1, &keys[j]) == parts[j][TAG..2 * TAG]);
        assert!(tags == z.is_some());
        (0..p.t).for_each(|j| self.chains[j] = view::rejected(&chains[j], &keys[j]));
        self.opened.push(Opened { chains, keys, z });
    }

    /// The first position that passed.
    pub fn passed(&self) -> Option<usize> {
        self.opened.iter().position(|x| x.z.is_some())
    }

    /// The challenge at a position.
    pub fn c(&self, position: usize) -> &[i64] {
        &self.picks[position].as_ref().unwrap().pick.c
    }
}
