//! Indexes the slot circuit's terms once for the linear check of specs/aggregate-inner-proof.md, section 8.
//! The slot circuit is that of section 2: generic rows and units of Keccak rounds.
use super::*;

/// The slot circuit's terms, indexed once so that an evaluation needs no lookups.
/// It reads the terms of each expression alone, not its constant.
/// The terms of one expression on one word form a combination, a set of patterns.
#[derive(Clone)]
pub struct Plan {
    /// Distinct word numbers that terms read, in order of first use.
    pub words: Vec<u32>,
    /// Distinct patterns, in order of first use.
    pub pats: Vec<Pat>,
    /// Distinct combinations, each a list of indices into `pats`.
    pub combos: Vec<Vec<u32>>,
    /// Counts of patterns and of combinations from generic rows, which come first in `pats` and `combos`.
    pub n_lag: (usize, usize),
    /// Generic expressions with terms, as (row, expression, first pair, end pair).
    /// Index 0 holds `c1` and `c2`; index 1 holds `a1`, `b1`, `a2` and `b2`.
    pub r#gen: [Vec<(u32, u8, u32, u32)>; 2],
    /// For each unit, the range of `pairs` that its 25 input expressions fill.
    pub units: Vec<(u32, u32)>,
    /// One (word index, combination index) for each word that an expression reads, in expression order.
    pub pairs: Vec<(u32, u32)>,
    /// Sorted entries (word number, side, combination, weight) for the prover.
    /// Generic expressions lie on side 0, and each unit lies on sides 0 and 1.
    /// A weight indexes `gen[0]`, then `gen[1]`, then the units on side 0, then the units on side 1.
    pub by_word: Vec<(u32, u32, u32, u32)>,
}
/// A pattern: the shape of one term, apart from the word that it reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pat {
    /// The source: 25 for a generic row, else the unit's input lane.
    pub src: u8,
    /// True for a term that gives `mask` when a bit is set, false for a rotation.
    pub spread: bool,
    /// The rotation, or the bit tested when `spread` is set.
    pub k: u8,
    /// The term's mask.
    pub mask: u64,
}
impl Plan {
    /// Indexes the terms of circuit `c`: the generic rows first, then the units.
    pub fn new(c: &Circuit) -> Self {
        /// Returns the index of `k` in `v`, and appends it on first sight.
        fn id<T: Clone + Eq + std::hash::Hash>(m: &mut HashMap<T, u32>, v: &mut Vec<T>, k: T) -> u32 {
            *m.entry(k.clone()).or_insert_with(|| {
                v.push(k);
                v.len() as u32 - 1
            })
        }
        let mut p = Self {
            words: vec![],
            pats: vec![],
            combos: vec![],
            n_lag: (0, 0),
            r#gen: [vec![], vec![]],
            units: vec![],
            pairs: vec![],
            by_word: vec![],
        };
        let (mut mw, mut mp, mut mc) = (HashMap::default(), HashMap::default(), HashMap::default());
        // Groups an expression's terms by word and records one pair for each word.
        let mut add = |p: &mut Self, e: &WordExpr, src: u8| {
            let mut ts: Vec<(u32, Pat)> = e
                .terms
                .iter()
                .map(|t| match *t {
                    Term::Rot { word, mask, rot } => (word, Pat { src, spread: false, k: rot, mask }),
                    Term::Spread { word, bit, mask } => (word, Pat { src, spread: true, k: bit, mask }),
                })
                .collect();
            ts.sort();
            for g in ts.chunk_by(|a, b| a.0 == b.0) {
                let set = g.iter().map(|t| id(&mut mp, &mut p.pats, t.1)).collect();
                let x = (id(&mut mw, &mut p.words, g[0].0), id(&mut mc, &mut p.combos, set));
                p.pairs.push(x);
            }
        };
        for (g, r) in c.gen_rows.iter().enumerate() {
            for (k, x, e) in
                [(0, 0, &r.c1), (0, 1, &r.c2), (1, 0, &r.a1), (1, 1, &r.b1), (1, 2, &r.a2), (1, 3, &r.b2)]
            {
                if !e.terms.is_empty() {
                    let a = p.pairs.len() as u32;
                    add(&mut p, e, 25);
                    let b = p.pairs.len() as u32;
                    p.r#gen[k].push((g as u32, x, a, b));
                }
            }
        }
        // Patterns and combinations of generic rows come first; `n_lag` counts them.
        p.n_lag = (p.pats.len(), p.combos.len());
        for u in &c.units {
            let a = p.pairs.len() as u32;
            for l in 0..25 {
                add(&mut p, &u.input[l], l as u8);
            }
            let b = p.pairs.len() as u32;
            p.units.push((a, b));
        }
        // Weight sources: generic expressions on side 0, then every unit on side 0 and again on side 1.
        let src: Vec<(u32, u32, u32)> = p
            .r#gen
            .iter()
            .flatten()
            .map(|x| (0, x.2, x.3))
            .chain((0..2).flat_map(|k| p.units.iter().map(move |x| (k, x.0, x.1))))
            .collect();
        for (i, (k, a, b)) in src.into_iter().enumerate() {
            for t in &p.pairs[a as usize..b as usize] {
                p.by_word.push((p.words[t.0 as usize], k, t.1, i as u32))
            }
        }
        p.by_word.sort_unstable();
        p
    }
}
