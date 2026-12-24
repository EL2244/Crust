//! Moves that several plays on Freshet share. A play that includes this file also includes the drivers of the crate's
//! own tests, as common and support.
#![allow(dead_code)]
use crate::common::lie::{Votes, in_clear, order};
use crate::common::{Committee, Session};
use crate::support::{Run, prepare, shape};
use attacks_varve_freshet::key::{divided, slots};
use freshet::{Opened, Setting, Shares, Table, label};
use harness::Meter;
use mldsa::Poly;
use mldsa::ring::sub;
use range_keys::share::{blend, lagrange, sub_values};
use std::collections::BTreeMap;

/// A session that all parties prepare by the steps of the crate, under an honest coordinator.
pub fn prepared(c: &Committee, views: usize) -> Session {
    let made = prepare(&mut Meter::new(c.setting.n), c, &Run::new(c, shape(views, views, 2, 1)));
    made.expect("an honest preparation ends").session(c).0
}

/// The identity keys that the adversary holds. It signs with these alone.
pub struct Keys<'a> {
    pub c: &'a Committee,
    pub held: Vec<usize>,
}

impl Keys<'_> {
    pub fn sign(&self, i: usize, body: &[u8]) -> Vec<u8> {
        assert!(self.held.contains(&i), "the adversary lacks the key of {i}");
        self.c.sign(i, body)
    }
}

/// The shares in these finalize votes on one message, without their pads, if their rows open the second lock.
pub fn unpadded(table: &Table, m: &[u8], votes: &Votes) -> Option<Vec<Vec<u32>>> {
    let s = &table.setting;
    let mut shares = Shares::new(s, &table.tab, m);
    votes.iter().for_each(|(i, vote)| shares.add(s, *i, vote).unwrap());
    let keys = shares.tally.open(s, &order(votes))?.to_vec();
    Some(in_clear(s, &label::digest(&table.tab, m), &keys, votes))
}

/// The shares of one key that the adversary has found, by party.
#[derive(Default)]
pub struct Found(pub BTreeMap<usize, Vec<u32>>);

impl Found {
    /// Takes shares in clear on one nonce: e + 1 or more under the challenge c, and others under c2. The first fix the
    /// polynomials of y + c s1, and each other share then shows (c2 - c) times the share of s1.
    pub fn two_challenges(
        &mut self,
        s: &Setting,
        (c, first): (&Poly, &[(usize, Vec<u32>)]),
        (c2, others): (&Poly, &[(usize, Vec<u32>)]),
    ) {
        let (points, rows): (Vec<u32>, Vec<Vec<u32>>) =
            first[..s.degree + 1].iter().map(|(i, v)| (*i as u32, v.clone())).unzip();
        let gap: Poly = std::array::from_fn(|j| sub(c2[j], c[j]));
        for (i, share) in others {
            let mut moved = share.clone();
            sub_values(&mut moved, &blend(&rows, &lagrange(&points, *i as u32), 0, share.len()));
            self.0.extend(divided(&moved, &gap).map(|found| (*i, found)));
        }
    }

    /// The same from finalize votes on one message, cast on two notarizations.
    pub fn two_salts(&mut self, table: &Table, m: &[u8], one: (&Opened, &Votes), two: (&Opened, &Votes)) {
        let all: Votes = one.1.iter().chain(two.1).cloned().collect();
        let Some(clear) = unpadded(table, m, &all) else { return };
        let clear: Vec<_> = order(&all).into_iter().zip(clear).collect();
        let (first, others) = clear.split_at(one.1.len());
        let [c, c2] = [one.0, two.0].map(|opened| opened.challenge(table).unwrap().c);
        self.two_challenges(&table.setting, (&c, first), (&c2, others));
    }

    /// The claim on s1, once e + 1 shares are in.
    pub fn key(&self, s: &Setting) -> Option<[Poly; 5]> {
        let (points, shares): (Vec<usize>, Vec<Vec<u32>>) =
            self.0.iter().take(s.degree + 1).map(|(i, v)| (*i, v.clone())).unzip();
        (points.len() > s.degree).then(|| slots(s, &points, &shares))
    }
}
