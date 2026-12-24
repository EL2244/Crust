//! Witnesses for the application constraints. Those of pay, sign and join are the recursive design's; variable numbers are those of GateAlgebraRelations.lean.
use crate::fill::Inputs;
use ledger::{chain::*, keys::Policy, net::*, witness::*, W, Z};
use std::collections::HashMap;
pub const GROUPS: usize = 13;
pub const RECORDS: usize = 8;
pub const OPENED: usize = 1800;
/// A step's witness, with the words of the history proof's verifier for a pay.
#[derive(Default)]
pub struct Wit {
    pub w: Witness,
    pub history: Option<inner::Columns>,
}
impl Wit {
    /// proves the history statement, if there is one
    pub fn new(net: &Net, w: Witness) -> Option<Wit> {
        let history = match &w.inner {
            None => None,
            Some(h) => {
                let f = inner::Format::history(net.chid);
                let mut t = inner::Table::new(&f, h.hist);
                for (j, r) in h.reads.iter().enumerate() {
                    t.key_run(&f, j, h.ports[j].1, r);
                }
                Some(inner::columns(&f, &t.statement, &inner::prove(&f, &t)?))
            }
        };
        Some(Wit { w, history })
    }
    /// all that the witness holds, for seeding
    pub fn words(&self) -> Vec<u64> {
        let mut v: Vec<u64> = self.w.sigs.concat();
        for (_, p) in &self.w.parts {
            v.extend(p.w.as_flattened());
            v.extend(&p.n);
            v.extend(p.b.iter().map(|b| *b as u64));
        }
        if let Some(h) = &self.history {
            v.extend(h.calls.iter().flatten());
        }
        v
    }
}
impl Inputs for Wit {
    fn var(&self, name: &str, _: usize) -> Box<dyn Fn(u32) -> u64 + '_> {
        if let Some(i) = name.strip_prefix("sig") {
            let s = &self.w.sigs[i.parse::<usize>().unwrap()];
            return Box::new(|i| s.get(i as usize).copied().unwrap_or(0));
        }
        let v = self.w.part(name);
        Box::new(|i| v.limb(i as usize))
    }
    fn column(&self, c: u32) -> u64 {
        self.history.as_ref().unwrap().get(c as usize)
    }
}
/// finish: opens the join of up to 8 records and the join of up to 13 leaves in its child, makes one check, and pairs each leaf with its authority item. With no auths it passes the join on.
pub fn finish(
    net: &Net,
    book: &mut Book,
    a: &Anchor,
    k: &Kid,
    records: &[Count],
    policy: &Policy,
    check: Check,
    leaves: &[W],
    auths: &[Auth],
) -> Option<(Witness, W)> {
    let (mut wit, mut v, s, seats) = (Witness::new(4, Z, vec![]), Vars::default(), net.lg_e + 9, 1 << SEAT_BITS);
    anchor(&mut v, a);
    kid(&mut v, 5, k);
    if leaves.len() > GROUPS || records.len() > RECORDS {
        return None;
    }
    let (u, x) = (
        book.join(net, leaves),
        if records.is_empty() { k.y } else { book.join(net, &records.iter().map(|c| c.word(net)).collect::<Vec<_>>()) },
    );
    let find = book.picks(k.y, 5);
    slot(&mut v, s, x, false, &find(&x)?);
    slot(&mut v, s + 17, u, false, &find(&u)?);
    let (leaf, mut sum) = (|i: usize| net.lg_e + 55 + SEAT_BITS + seats + (C + 12) * i, records.first().copied());
    let e = leaf(GROUPS);
    join_bits(RECORDS, records.len()).into_iter().enumerate().for_each(|(i, b)| v.b(e + i, b));
    for (i, r) in records.iter().enumerate().skip(1) {
        let (o, c) = (e + 7 + (2 * seats + 1) * (i - 1), sum.as_mut().unwrap());
        v.b(o, true);
        v.n(o, r.need);
        for j in 0..seats {
            v.b(o + 1 + j, r.used >> j & 1 == 1);
            v.b(o + 1 + seats + j, c.used >> j & 1 == 1);
        }
        (c.need, c.used) = (c.need.checked_sub(policy.t - r.need)?, c.used | r.used);
    }
    let c = core(net, &mut wit, &mut v, s + 34, &[8], sum, check.approval.msg, policy, &[check]);
    if let Some(r) = records.first() {
        v.n(s + 34, r.need);
        v.n(s + 35, r.used);
    }
    if !auths.is_empty() && (c.need != 0 || auths.len() != leaves.len()) {
        return None;
    }
    let (filler, bits) = (Auth::filler(net), join_bits(GROUPS, leaves.len()));
    for i in 0..GROUPS {
        let (o, au) = (leaf(i), auths.get(i).or(auths.first()).unwrap_or(&filler));
        v.w(o, *leaves.get(i).unwrap_or(&Z));
        v.b(o, i < auths.len());
        v.b(o + 2, *bits.get(i).unwrap_or(&false));
        au.words.iter().enumerate().for_each(|(j, x)| v.w(o + 3 + j, *x));
        au.numbers.iter().enumerate().for_each(|(j, x)| v.n(o + 3 + j, *x));
    }
    let out: Vec<W> = leaves.iter().enumerate().map(|(i, u)| auths.get(i).map_or(*u, |au| book.sn(net, *u, au.item))).collect();
    let y = book.join(net, &out);
    wit.out = net.item(&y, &a.word);
    wit.parts.push(("app".into(), v));
    Some((wit, y))
}
/// the values of the chain over l, from 0
pub fn prefixes(net: &Net, l: &[W]) -> Vec<W> {
    let mut p = vec![Z];
    for x in l {
        p.push(net.h2(tag::LS, p.last().unwrap(), x));
    }
    p
}
/// gather: the chain of the words of the first n of four children
pub fn gather(net: &Net, a: &Anchor, kids: &[Kid], n: usize) -> (Witness, W) {
    let mut v = Vars::default();
    anchor(&mut v, a);
    for (i, k) in kids.iter().enumerate() {
        let o = 5 + (net.lg_e + 5) * i;
        kid(&mut v, o, k);
        v.b(o + net.lg_e + 4, i < n);
    }
    let y = prefixes(net, &kids[..n].iter().map(|k| k.y).collect::<Vec<_>>())[n];
    (Witness::new(5, net.item(&y, &a.word), vec![("app", v)]), y)
}
/// walk: the chain of target from the chains of the two lists. With no second list, the second child stays closed. None if 1,800 openings do not suffice, or the orders disagree.
pub fn walk(net: &Net, a: &Anchor, kids: [&Kid; 2], first: &[W], second: &[W], target: &[W]) -> Option<(Witness, W)> {
    let mut v = Vars::default();
    anchor(&mut v, a);
    kid(&mut v, 5, kids[0]);
    kid(&mut v, net.lg_e + 10, kids[1]);
    let (l, pt, r) = ([first, second], prefixes(net, target), 2 * net.lg_e + 15);
    let mut p = l.map(|x| prefixes(net, x));
    if second.is_empty() {
        p[1][0] = kids[1].y;
    }
    let place: HashMap<W, usize> = target.iter().enumerate().map(|(i, x)| (*x, i)).collect();
    let (mut n, mut t) = ([first.len(), second.len()], target.len());
    for step in 0..=OPENED {
        let o = r + 6 * step;
        v.w(o, p[0][n[0]]);
        v.w(o + 1, p[1][n[1]]);
        v.w(o + 2, pt[t]);
        let end = [0, 1].map(|i| t > 0 && pt[t] == p[i][n[i]]);
        let done = t == 0 || end[0] || end[1];
        if step == OPENED {
            v.b(r + 3, end[0]);
            v.b(r + 4, end[1]);
            let y = pt[target.len()];
            return done.then(|| (Witness::new(6, net.item(&y, &a.word), vec![("app", v)]), y));
        }
        if done {
            continue;
        }
        // take the wanted word off one chain, or else a word that the rest of the target lacks
        let last = |i: usize| n[i].checked_sub(1).map(|j| l[i][j]);
        let (i, keep) = match (0..2).find(|i| last(*i) == Some(target[t - 1])) {
            Some(i) => (i, true),
            None => ((0..2).find(|i| last(*i).is_some_and(|x| place.get(&x).is_none_or(|q| *q >= t)))?, false),
        };
        n[i] -= 1;
        t -= keep as usize;
        v.b(o + i, true);
        v.b(o + 2, keep);
        v.w(o + 3, p[i][n[i]]);
        v.w(o + 4, l[i][n[i]]);
        v.w(o + 5, pt[t]);
    }
    None
}
