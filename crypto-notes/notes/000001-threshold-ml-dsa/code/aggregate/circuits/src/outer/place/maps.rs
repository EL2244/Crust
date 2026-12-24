//! Arrays and their modes: how the items of a level map to lines and positions.
use super::*;
use crate::det::HashSet;
use std::hash::Hash;

/// Runs that cover a set of (row, column) pairs: from each uncovered pair in order, the longest diagonal
/// (stride 1 or 2), broadcast along its column or gather along its row. A run of two pairs needs stride 1.
pub(super) fn cover(pairs: &mut [(u32, u32)], mut out: impl FnMut((u32, u32), (u32, u32), u32)) {
    if pairs.len() == 1 {
        return out(pairs[0], (0, 0), 1);
    }
    pairs.sort_unstable();
    let mut left: HashSet<(u32, u32)> = pairs.iter().copied().collect();
    let mut bycol: Vec<usize> = (0..pairs.len()).collect();
    bycol.sort_unstable_by_key(|&i| (pairs[i].1, pairs[i].0));
    let mut down = vec![0; pairs.len()];
    for w in bycol.windows(2) {
        if pairs[w[0]].1 == pairs[w[1]].1 {
            down[w[0]] = pairs[w[1]].0 - pairs[w[0]].0
        }
    }
    for (i, &p) in pairs.iter().enumerate() {
        if !left.contains(&p) {
            continue;
        }
        let right = pairs.get(i + 1).filter(|q| q.0 == p.0).map_or(0, |q| q.1 - p.1);
        let mut best = ((0, 0), 1);
        for d in [(1, 1), (down[i], 0), (0, right), (2, 2)] {
            if d == (0, 0) {
                continue;
            }
            let n = (1..).take_while(|&i| left.contains(&(p.0 + d.0 * i, p.1 + d.1 * i))).count() as u32 + 1;
            if n > best.1 && (n > 2 || d.0.max(d.1) == 1) {
                best = (d, n)
            }
        }
        for i in 0..best.1 {
            left.remove(&(p.0 + best.0.0 * i, p.1 + best.0.1 * i));
        }
        out(p, best.0, best.1);
    }
}

/// How an array's digits map to lines and positions: laid out, with the digit pd split into p positions a
/// line, the digit fd running fastest (reversed or not), or inlined into the enclosing array.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Mode {
    Lay { pd: u8, p: u8, fd: u8, rev: bool },
    Inline,
}
/// The mode with its digits counted from the other end, as a memo keeps it.
pub(super) fn flip(m: Mode, d: usize) -> Option<Mode> {
    match m {
        Mode::Lay { pd, p, fd, rev } if (pd.max(fd) as usize) < d => {
            Some(Mode::Lay { pd: d as u8 - 1 - pd, p, fd: d as u8 - 1 - fd, rev })
        }
        _ => None,
    }
}
/// A mode applied: the (line, position) of each index, positions a line and lines.
pub(super) struct Map {
    pub(super) id: usize,
    pub(super) at: Vec<(u32, u32)>,
    pub(super) p: u32,
    pub(super) h: u32,
    pub(super) inline: bool,
}
/// The map of a laid-out mode over digits of these sizes.
pub(super) fn lay_map(ds: &[u32], m: Mode, id: usize) -> Map {
    let Mode::Lay { pd, p, fd, rev } = m else { unreachable!() };
    let (pd, p, fd, d) = (pd as usize, p as u32, fd as usize, ds.len());
    if d == 0 {
        return Map { id, at: vec![(0, 0)], p: 1, h: 1, inline: false };
    }
    let order: Vec<usize> = (fd..d).chain((0..fd).rev()).collect();
    let size = |i: usize| if i == pd { ds[i].div_ceil(p) } else { ds[i] };
    let mut v = vec![0u32; d];
    let at = (0..ds.iter().product::<u32>())
        .map(|j| {
            let mut r = j;
            for i in (0..d).rev() {
                v[i] = r % ds[i];
                r /= ds[i]
            }
            if rev {
                v[fd] = ds[fd] - 1 - v[fd]
            }
            let pos = v[pd] % p;
            v[pd] /= p;
            (order.iter().rev().fold(0, |l, &i| l * size(i) + v[i]), pos)
        })
        .collect();
    Map { id, at, p, h: (0..d).map(size).product(), inline: false }
}
/// An array: the items that the iterations of one level allocate directly.
pub(super) struct Arr {
    pub(super) lv: usize,
    pub(super) ds: Vec<u32>,
    /// The array that the enclosing iteration's items belong to.
    pub(super) home: usize,
    pub(super) mode: Mode,
    /// Admissible modes with their prices, lowest first.
    pub(super) alt: Vec<(usize, Mode)>,
    /// The items by kind, slot and index of the iteration.
    pub(super) items: [Vec<Vec<u32>>; 6],
}
impl Arr {
    pub(super) fn n(&self, k: usize) -> u32 {
        self.items[k].len() as u32
    }
    pub(super) fn free(&self) -> bool {
        self.n(KU) == 0 && self.n(KG) == 0
    }
    pub(super) fn size(&self) -> u32 {
        self.ds.iter().product()
    }
    pub(super) fn map(&self, m: Mode) -> Map {
        lay_map(&self.ds, m, 0)
    }
}
/// A pass over the tree of loops that fills the arrays.
pub(super) struct Walk<'a> {
    pub(super) lvs: &'a [Lv],
    pub(super) inline: &'a [bool],
    pub(super) arrs: Vec<Arr>,
    pub(super) ids: Vec<usize>,
    pub(super) own: [Vec<(u32, u32, u32)>; 6],
}
impl Walk<'_> {
    pub(super) fn go(
        &mut self,
        b: &Body,
        lv: usize,
        ds: &mut Vec<u32>,
        j: u32,
        home: (usize, u32),
        c: &mut Cnt,
    ) {
        let mut q = 0;
        for p in &b.parts {
            match p {
                Part::Gap(s, t) => {
                    for k in 0..6 {
                        for item in s[k]..t[k] {
                            let (ar, slot) = (&mut self.arrs[home.0], c[k] as usize);
                            if ar.items[k].len() == slot {
                                let n = ar.size();
                                ar.items[k].push(vec![NONE; n as usize])
                            }
                            ar.items[k][slot][home.1 as usize] = item;
                            self.own[k][item as usize] = (home.0 as u32, slot as u32, home.1);
                            c[k] += 1;
                        }
                    }
                }
                Part::Run(_, its) => {
                    let klv = self.lvs[lv].children[q];
                    q += 1;
                    ds.push(its.len() as u32);
                    let inl = self.inline[klv];
                    if !inl && self.ids[klv] == usize::MAX {
                        self.ids[klv] = self.arrs.len();
                        self.arrs.push(Arr {
                            lv: klv,
                            ds: ds.clone(),
                            home: home.0,
                            mode: Mode::Inline,
                            alt: Vec::new(),
                            items: Default::default(),
                        });
                    }
                    for (i, it) in its.iter().enumerate() {
                        let jj = j * its.len() as u32 + i as u32;
                        if inl {
                            self.go(it, klv, ds, jj, home, c)
                        } else {
                            let ar = self.ids[klv];
                            self.go(it, klv, ds, jj, (ar, jj), &mut [0; 6])
                        }
                    }
                    ds.pop();
                }
            }
        }
    }
}
