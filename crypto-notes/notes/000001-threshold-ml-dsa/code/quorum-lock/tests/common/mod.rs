//! One dealt instance with all its parties, and the tools of a cheater.
#![allow(dead_code)]
use harness::seed::Seeds;
use harness::{Meter, Phase, To, meter};
use mldsa::Q;
use mldsa::ring::{mul, sub};
use quorum_lock::field::{Elem, ZERO, decode, eval, point, scale_add, weight};
use quorum_lock::hash::{self, Digest};
use quorum_lock::{Abort, K, MAX_N, Opened, Params, Share, TAG, Vote, deal, lab, load, open};
use zeroize::Zeroizing;

pub const INSTANCE: [u8; 32] = [7; 32];

pub struct World {
    pub p: Params,
    pub terms: usize,
    pub tag: usize,
    pub seeds: Seeds,
    /// The stored share of each party.
    pub stored: Vec<Zeroizing<Vec<u8>>>,
    pub payloads: Vec<Vec<u8>>,
}

impl World {
    /// The design at n parties, with payloads of 32 bytes.
    pub fn new(n: usize, seeds: Seeds, counter: u64) -> World {
        World::weakened(n, K, TAG, seeds, counter)
    }

    pub fn weakened(n: usize, terms: usize, tag: usize, seeds: Seeds, counter: u64) -> World {
        let payloads = (0..n).map(|i| seeds.get::<32>("payload", i, counter).to_vec()).collect();
        World::with(payloads, terms, tag, seeds, counter)
    }

    pub fn with(payloads: Vec<Vec<u8>>, terms: usize, tag: usize, seeds: Seeds, counter: u64) -> World {
        let p = lab::weakened(payloads.len(), payloads[0].len(), terms, tag).unwrap();
        let stored = deal(&p, &INSTANCE, &seeds.get("deal", 0, counter)).unwrap();
        World { p, terms, tag, seeds, stored, payloads }
    }

    pub fn share(&self, i: usize) -> Share {
        load(&self.p, &INSTANCE, i, &self.stored[i]).unwrap()
    }

    pub fn seed(&self, i: usize) -> [u8; 32] {
        self.seeds.get("salt", i, 0)
    }

    pub fn vote(&self, i: usize, message: &[u8]) -> Vote {
        self.share(i).vote(message, &self.payloads[i], &self.seed(i)).unwrap()
    }

    /// The votes of all parties for one message.
    pub fn votes(&self, message: &[u8]) -> Vec<Vote> {
        (0..self.p.n()).map(|i| self.vote(i, message)).collect()
    }

    /// What a thief reads in a stored share: the rows and the columns.
    pub fn stolen(&self, i: usize) -> (Vec<Elem>, Vec<Elem>) {
        let mut rows = decode(&self.stored[i], 0, (self.terms + 1) * (self.p.n() + 1)).unwrap();
        let columns = rows.split_off((self.terms + 1) * (self.p.f() + 1));
        (rows, columns)
    }

    /// Opens the votes that are present.
    pub fn open(&self, message: &[u8], votes: &[Option<Vote>]) -> Result<Opened, Abort> {
        let sent: Vec<_> = votes.iter().map(|v| v.as_ref().map_or(Vec::new(), Vote::encode)).collect();
        open(&self.p, &INSTANCE, message, &sent)
    }

    /// One instance on the meter. All parties lock, cheat alters the votes on their way, and the coordinator opens.
    /// It panics if a vote that came unaltered opens to another payload, or if T such votes stay closed.
    pub fn run(
        &self,
        meter: &mut Meter,
        message: &[u8],
        cheat: impl Fn(&mut [Vote]),
    ) -> Result<Opened, Abort> {
        let (p, ids) = (self.p, (0..self.p.n()).collect::<Vec<_>>());
        let shares = ids.iter().map(|&i| self.share(i)).collect();
        let seeds: Vec<_> = ids.iter().map(|&i| self.seed(i)).collect();
        meter.store(p.stored_len() + 32);
        meter.begin(Phase::Online);
        let lock = |i: usize, share: Share, m: &[u8]| {
            let sent = share.lock(m, &self.payloads[i], &seeds[i])?;
            ct::open_slice(&sent);
            Ok::<_, Abort>(((m == message).then(|| sent.clone()), sent))
        };
        let replies = meter::present(meter.round_by_value(&ids, shares, To::All(message), lock));
        let (made, mut sent): (Vec<_>, Vec<_>) = replies.into_iter().map(Option::unwrap_or_default).unzip();
        if let Ok(mut votes) = sent.iter().map(|s| Vote::decode(&p, s)).collect::<Result<Vec<_>, _>>() {
            cheat(&mut votes);
            sent = votes.iter().map(Vote::encode).collect();
        }
        let result = meter.coordinator(|| open(&p, &INSTANCE, message, &sent));
        let honest: Vec<_> = ids.iter().copied().filter(|&i| made[i].as_ref() == Some(&sent[i])).collect();
        match &result {
            Ok(opened) => {
                for &i in &honest {
                    ct::open_slice(&self.payloads[i]);
                    assert!(opened.payloads[i].as_ref() == Some(&self.payloads[i]), "a false payload");
                }
                meter.signed();
            }
            Err(_) => assert!(honest.len() < p.t(), "a quorum stayed closed"),
        }
        result
    }
}

/// Rows and columns with the check that the specification gives them.
pub fn checked(p: &Params, i: usize, body: &[u8]) -> Vec<u8> {
    let names = [i as u8 + 1, p.n() as u8];
    let last = mldsa::Xof::labelled(b"quorum-lock/stored").with(&INSTANCE).with(&names).with(body).digest32();
    [body, &last].concat()
}

pub fn digest(message: &[u8]) -> Digest {
    hash::digest(&INSTANCE, message)
}

/// A field element that follows from a number.
pub fn elem(k: u64) -> Elem {
    hash::coefficients(&ct::open(harness::seed::fixed("element", k)), &[0; 32], 1)[0]
}

/// The rows of these parties, interpolated at X = 0.
pub fn interpolate(n: usize, rows: &[(usize, &[Elem])]) -> Vec<Elem> {
    let mut set = [false; MAX_N];
    rows.iter().for_each(|r| set[r.0] = true);
    let mut out = vec![ZERO; rows[0].1.len()];
    for (j, row) in rows {
        let w = weight(&set, n, *j);
        out.iter_mut().zip(*row).for_each(|(sum, a)| *sum = scale_add(a, w, sum));
    }
    out
}

/// The coefficients of the polynomial that vanishes at the points of these parties.
pub fn vanishing(parties: &[usize]) -> Vec<u32> {
    let mut z = vec![1];
    for &i in parties {
        z.insert(0, 0);
        for e in 0..z.len() - 1 {
            z[e] = sub(z[e], mul(z[e + 1], point(i)));
        }
    }
    z
}

/// The row plus c times the polynomial that vanishes on at most f parties: a false row that is true at these.
pub fn false_row(row: &[Elem], exact: &[usize], c: &Elem) -> Vec<Elem> {
    let z = vanishing(exact);
    (0..row.len()).map(|e| scale_add(c, z.get(e).copied().unwrap_or(0), &row[e])).collect()
}

/// The tag that the vote of i needs in order to accept this row of j.
pub fn fitting_tag(digest: &Digest, vote: &Vote, i: usize, j: usize, row: &[Elem], len: usize) -> Vec<u8> {
    hash::tag(digest, &vote.salt, i as u8 + 1, j as u8 + 1, &eval(row, 0, 1, row.len(), point(i)), len)
}

/// Makes the cheaters accept all rows of cheaters.
fn close_ranks(w: &World, digest: &Digest, votes: &mut [Vote], cheaters: usize) {
    for i in 0..cheaters {
        for j in 0..cheaters {
            let tag = fitting_tag(digest, &votes[i], i, j, &votes[j].row, w.tag);
            votes[i].tags[j * w.tag..(j + 1) * w.tag].copy_from_slice(&tag);
        }
    }
}

/// How a false row comes to fit a tag where it is not true.
#[derive(Clone, Copy, PartialEq)]
pub enum Collisions {
    /// By search, which short tags allow.
    Searched,
    /// The honest tag is rewritten, as if a search had succeeded.
    Granted,
}

/// The first f parties send false rows. Each is true at the next f parties, fits the tags of the count parties
/// after these by collisions, and is rejected by all other honest parties.
pub fn false_rows(w: &World, message: &[u8], votes: &mut [Vote], count: usize, how: Collisions) {
    let (f, n, digest) = (w.p.f(), w.p.n(), digest(message));
    let exact: Vec<_> = (f..2 * f).collect();
    for j in 0..f {
        let fits = |i: usize, row: &[Elem]| !votes[i].rejects(&w.p, &digest, i, j, row);
        let wanted = if how == Collisions::Searched { count } else { 0 };
        let mut c = elem(j as u64);
        let row = loop {
            c[0] = (c[0] + 1) % Q;
            let row = false_row(&votes[j].row, &exact, &c);
            if (2 * f..n).all(|i| fits(i, &row) == (i < 2 * f + wanted)) {
                break row;
            }
        };
        for i in 2 * f + wanted..2 * f + count {
            let tag = fitting_tag(&digest, &votes[i], i, j, &row, w.tag);
            votes[i].tags[j * w.tag..(j + 1) * w.tag].copy_from_slice(&tag);
        }
        votes[j].row = row;
    }
    close_ranks(w, &digest, votes, f);
}

/// The most collisions for each false row under which the tags are sound: T - rho - f.
pub fn most_collisions(p: &Params) -> usize {
    p.t() - (p.f() / 2 + 1) - p.f()
}
