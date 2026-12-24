//! A test on the recorded outer circuits: the statement, the words that calls read freely and a few named
//! hints fix all other words, and each statement word up to the last one named stands in a row. It can miss
//! a dropped check, a lost tie of a rate lane and a row that a later check replaces. Pinned keys guard these.
use super::common::Class;
use super::*;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::*;
use crate::outer::field::*;
use crate::outer::layout::Stack;
use std::collections::{BTreeMap, HashMap};

type Row<'a> = &'a [(u64, E)];
/// Whether at most four elements are independent over the field of words.
fn independent(of: impl Iterator<Item = E>) -> bool {
    let mut m: Vec<[u64; ED]> = of.map(|e| e.0).collect();
    let mut rank = 0;
    for l in 0..ED {
        let Some(i) = (rank..m.len()).find(|&i| m[i][l] != 0) else { continue };
        m.swap(rank, i);
        let (pivot, inv) = (m[rank], kinv(m[rank][l]));
        for row in &mut m[rank + 1..] {
            let f = kmul(row[l], inv);
            (0..ED).for_each(|k| row[k] ^= kmul(f, pivot[k]))
        }
        rank += 1
    }
    rank == m.len()
}
/// Whether words are independent over GF(2).
fn independent_bits(of: impl Iterator<Item = u64>) -> bool {
    let mut basis: Vec<u64> = vec![];
    for c in of {
        basis.push(basis.iter().fold(c, |v, x| v.min(v ^ x)));
        basis.sort_unstable_by(|a, b| b.cmp(a));
    }
    !basis.contains(&0)
}
/// The state of the pass. Variables are numbered: free words, lanes of calls, words of AND slots, statement.
struct Pass {
    first: [usize; 4],
    known: Vec<bool>,
    bit: Vec<bool>,
    /// Words that a row shows to be a sum of bits with these weights.
    sums: HashMap<usize, Vec<(usize, u64)>>,
}
impl Pass {
    fn id(&self, v: u64) -> usize {
        self.first[(v >> 60) as usize] + (v & ((1 << 60) - 1)) as usize
    }
    fn fixed(&self, r: Row) -> bool {
        r.iter().all(|t| self.known[self.id(t.0)])
    }
    fn open(&self, r: Row) -> Vec<(usize, E)> {
        r.iter().map(|t| (self.id(t.0), t.1)).filter(|t| !self.known[t.0]).collect()
    }
    /// An output of a call or of an AND slot, which only its inputs may fix.
    fn output(&self, v: usize) -> bool {
        let [_, calls, ands, stmt] = self.first;
        (calls..ands).contains(&v) && (v - calls) % 64 >= 24
            || (ands..stmt).contains(&v) && (v - ands) % 4 == 2
    }
    /// Takes r as a sum whose value is fixed, and tells whether something was learnt.
    fn solve(&mut self, r: Row) -> bool {
        let open = self.open(r);
        if !open.iter().any(|t| self.output(t.0)) && independent(open.iter().map(|t| t.1)) {
            open.iter().for_each(|t| self.known[t.0] = true);
            return !open.is_empty();
        }
        let mut learnt = false;
        for l in 0..ED {
            let limb = open.iter().filter(|t| t.1.0[l] != 0 && !self.known[t.0]);
            let limb: Vec<(usize, u64)> = limb.map(|t| (t.0, t.1.0[l])).collect();
            if limb.is_empty() || limb.iter().any(|t| self.output(t.0)) {
                continue;
            }
            let words: Vec<_> =
                limb.iter().filter(|t| !self.bit[t.0] && !self.sums.contains_key(&t.0)).collect();
            if let [(x, _)] = limb[..] {
                (self.known[x], learnt) = (true, true)
            } else if let [&(x, by)] = words[..]
                && limb.iter().all(|t| t.0 == x || self.bit[t.0])
            {
                let rest = limb.iter().filter(|t| t.0 != x).map(|t| (t.0, kmul(t.1, kinv(by))));
                self.sums.insert(x, rest.collect());
                learnt = true
            } else if words.is_empty() {
                let mut bits = BTreeMap::new();
                for &(x, by) in &limb {
                    let parts = if self.bit[x] { &vec![(x, 1)] } else { &self.sums[&x] };
                    let parts = parts.iter().filter(|p| !self.known[p.0]);
                    parts.for_each(|p| *bits.entry(p.0).or_insert(0) ^= kmul(p.1, by))
                }
                bits.retain(|_, c| *c != 0);
                if !bits.is_empty() && independent_bits(bits.values().copied()) {
                    bits.keys().for_each(|b| self.known[*b] = true);
                    learnt = true
                }
            }
        }
        learnt
    }
}
/// The count of words that stay open when the hints with these names are given and the row skip is left out,
/// and the statement words that stand in no row.
fn open_words(sh: &mut Shape, given: &[&str], skip: Option<usize>) -> (usize, Vec<usize>) {
    sh.flush();
    let (w, calls, ands) = (sh.words as usize, sh.lanes_set.len(), sh.nand as usize);
    let first = [0, w, w + 64 * calls, w + 64 * calls + 4 * ands];
    let n = first[3] + sh.nstmt;
    let mut p = Pass { first, known: vec![false; n], bit: vec![false; n], sums: HashMap::new() };
    p.known[first[3]..].fill(true);
    for (at, len, _) in sh.named.iter().filter(|x| given.contains(&x.2)) {
        p.known[*at as usize..][..*len].fill(true)
    }
    // The lanes of a call that no row ties are free words of the proof. The capacity is never among them.
    let mut tied = vec![0u32; calls];
    for (i, (k, _)) in sh.lin_call.iter().enumerate().filter(|x| x.1.0 != u32::MAX) {
        let id = u64::from(sh.run_order[*k as usize]);
        let own = sh.lin.row(i).iter().filter(|t| t.0 >> 6 == K_CALL << 54 | id);
        own.for_each(|t| tied[id as usize] |= 1 << (t.0 & 63))
    }
    for (id, tied) in tied.into_iter().enumerate() {
        assert_eq!(tied >> 16 & 0xff, 0xff, "a lane of the capacity is free");
        (0..24).filter(|l| tied >> l & 1 == 0).for_each(|l| p.known[w + 64 * id + l] = true)
    }
    let plain = |i: usize| [0, 1, 2].map(|k| sh.plain[k].row(i));
    let mut rows: Vec<usize> = (0..sh.plain[0].rows()).filter(|i| Some(*i) != skip).collect();
    for [a, b, c] in rows.iter().map(|i| plain(*i)) {
        let y = E::basis;
        let squares = a == b && a.len() == c.len() && a.iter().zip(c).all(|(x, z)| *z == (x.0, x.1.sq()));
        // (s + y t)(s + y^2 t) = s + (y + y^2) u + y^3 t holds two bits and their product.
        let pair = (a.len(), b.len(), c.len()) == (2, 2, 3)
            && (a[0], a[0].1, a[1].1, b[1]) == (b[0], E::ONE, y(1), (a[1].0, y(2)))
            && c.contains(&a[0])
            && c.contains(&(a[1].0, y(3)))
            && c.iter().any(|t| t.1 == y(1) + y(2));
        if squares && independent(a.iter().map(|t| t.1)) || pair {
            a.iter()
                .for_each(|t| p.bit[first[(t.0 >> 60) as usize] + (t.0 & ((1 << 60) - 1)) as usize] = true)
        }
    }
    let (mut lins, mut groups): (Vec<_>, Vec<_>) =
        ((0..sh.lin.rows()).collect(), (0..sh.grp[0].rows() / GROUP).collect());
    loop {
        let mut learnt = false;
        lins.retain(|i| {
            learnt |= p.solve(sh.lin.row(*i));
            !p.fixed(sh.lin.row(*i))
        });
        let outputs = (0..calls).map(|c| (first[1] + 64 * c, 24, 64));
        for (at, ins, end) in outputs.chain((0..ands).map(|s| (first[2] + 4 * s, 2, 3))) {
            if !p.known[at + ins] && p.known[at..at + ins].iter().all(|x| *x) {
                p.known[at + ins..at + end].fill(true);
                learnt = true
            }
        }
        rows.retain(|i| {
            let [a, b, c] = plain(*i);
            let other = if p.fixed(a) { b } else { a };
            let open = p.open(other);
            // A quotient by a fixed element is fixed, unless that element is zero.
            let quotient =
                (p.fixed(a) || p.fixed(b)) && open.len() == ED && open.iter().all(|t| !p.bit[t.0] && t.0 < w);
            if open.is_empty() {
                learnt |= p.solve(c)
            } else if p.fixed(c) && (a == b || quotient) {
                learnt |= p.solve(other)
            }
            !(p.fixed(a) && p.fixed(b) && p.fixed(c))
        });
        groups.retain(|g| {
            let ready =
                (GROUP * g..GROUP * (g + 1)).all(|k| p.fixed(sh.grp[0].row(k)) && p.fixed(sh.grp[1].row(k)));
            learnt |= ready && p.solve(sh.grp[2].row(GROUP * g));
            !(ready && p.fixed(sh.grp[2].row(GROUP * g)))
        });
        if !learnt {
            break;
        }
    }
    let spare = |v: usize| (first[2]..first[3]).contains(&v) && (v - first[2]) % 4 == 3;
    let mut read = vec![false; sh.nstmt];
    let all = sh.plain.iter().chain(&sh.grp).chain([&sh.lin]).flat_map(|m| &m.ent);
    all.filter(|t| t.0 >> 60 == K_STMT).for_each(|t| read[p.id(t.0) - first[3]] = true);
    ((0..n).filter(|v| !p.known[*v] && !spare(*v)).count(), (0..sh.nstmt).filter(|i| !read[*i]).collect())
}
const STACK: Stack = Stack { mu: 22, m: 21, lty: 4 };
/// The count s is the prover's choice here, and the rank rounds tie it to the bitmap.
const INNER: [&str; 1] = ["signer count bit"];
fn closed(mut sh: Shape, given: &[&str]) {
    assert_eq!(open_words(&mut sh, given, None), (0, vec![]))
}

#[test]
fn two_layers() {
    let (class, base) = (Class { lc: 10, ln: 8 }, systems::base(InnerSystem::registered(8), STACK).unwrap());
    let mut sh = two_layer::record(class, 1, &base);
    // The controls: a row of bits and a product are left out.
    let find = |bits: bool| (10..).find(|i| (sh.plain[0].row(*i) == sh.plain[1].row(*i)) == bits);
    for skip in [find(true), find(false)] {
        assert!(open_words(&mut sh, &INNER, skip).0 > 0)
    }
    closed(sh, &INNER)
}
#[cfg(not(feature = "module"))]
mod variants {
    use super::*;
    use crate::outer::layout::Layout;
    use crate::outer::params::*;
    use crate::outer::system::Kind;

    #[test]
    fn unregistered_keys() {
        let base = systems::base(InnerSystem::any(6), STACK).unwrap();
        closed(any_keys::record(1, &base), &[])
    }
    #[test]
    fn category_3() {
        let (base, format) =
            (systems::base(InnerSystem::registered(8), STACK).unwrap(), level3::format(&STACK, 8));
        closed(level3::record(&format, &base), &INNER)
    }
    /// The gaps and carries of orders are given here, and tree::tests covers them.
    #[test]
    fn the_tree() {
        let class = Class { lc: 14, ln: 10 };
        let (base, middle) =
            (systems::base(InnerSystem::registered(10), STACK).unwrap(), class.middle_format(&STACK));
        closed(tree::record_wrap(class, &base), &["shard digit", "bitmap word", "carries"]);
        let lay = Layout { mu: 21, lu: 6, nb: 300, na: 40, mi: 15, sl: 14, cut: 0 };
        let levels = levels("6 4 104 16 1, 4 6 72 12 1, 4 8 52 13 1");
        let m = Kind { params: Params { lay, levels, format: ProofFormat::Inner }, fmt: middle, ix: 0 };
        closed(tree::record_join(class, &STACK, &m), &["order", "gap", "level gap", "level carry"]);
        closed(tree::record_outer(class, &STACK, &m, 2), &["level gap", "level carry"])
    }
}
