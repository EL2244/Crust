//! Binary Merkle trees (Section 0): roots of lists, frontiers, and append-only trees that serve paths.
use crate::net::Net;
use crate::word::*;

/// root_t^d(l).
pub fn root(net: &Net, t: u8, d: usize, l: &[W]) -> W {
    if l.is_empty() {
        return ZERO;
    }
    let mut level = l[..l.len().min(1usize.checked_shl(d as u32).unwrap_or(usize::MAX))].to_vec();
    for _ in 0..d {
        level = level.chunks(2).map(|p| net.h(t, &[p[0], *p.get(1).unwrap_or(&ZERO)])).collect();
    }
    level[0]
}

pub fn least_depth(n: usize) -> usize {
    n.max(1).next_power_of_two().ilog2() as usize
}

/// tree_t(l).
pub fn tree(net: &Net, t: u8, l: &[W]) -> W {
    root(net, t, least_depth(l.len()), l)
}

pub fn path(net: &Net, t: u8, d: usize, l: &[W], i: usize) -> Path {
    let tree = Append::from(net, t, l);
    tree.path(net, d, l.len(), i)
}

/// One slot a level, lowest first.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Frontier(pub Vec<Option<W>>);

impl Frontier {
    pub fn new(d: usize) -> Self {
        Frontier(vec![None; d])
    }

    pub fn push(&mut self, net: &Net, t: u8, mut x: W) {
        for slot in &mut self.0 {
            match slot.take() {
                None => {
                    *slot = Some(x);
                    return;
                }
                Some(l) => x = net.h(t, &[l, x]),
            }
        }
    }

    pub fn root(&self, net: &Net, t: u8) -> W {
        Self::root_of(net, t, &self.0)
    }

    pub fn root_of(net: &Net, t: u8, slots: &[Option<W>]) -> W {
        let up = |a: Option<W>, slot: &Option<W>| match (a, slot) {
            (None, None) => None,
            (Some(a), None) => Some(net.h(t, &[a, ZERO])),
            (a, Some(l)) => Some(net.h(t, &[*l, a.unwrap_or(ZERO)])),
        };
        slots.iter().fold(None, up).unwrap_or(ZERO)
    }
}

/// All complete nodes of a growing list, from which paths in any prefix follow.
#[derive(Clone)]
pub struct Append {
    tag: u8,
    levels: Vec<Vec<W>>,
}

impl Append {
    pub fn new(tag: u8) -> Self {
        Append { tag, levels: vec![vec![]] }
    }

    pub fn from(net: &Net, tag: u8, l: &[W]) -> Self {
        let mut t = Append::new(tag);
        l.iter().for_each(|x| t.push(net, *x));
        t
    }

    pub fn len(&self) -> usize {
        self.levels[0].len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn leaves(&self) -> &[W] {
        &self.levels[0]
    }

    pub fn push(&mut self, net: &Net, mut x: W) {
        for k in 0.. {
            if self.levels.len() == k {
                self.levels.push(vec![]);
            }
            self.levels[k].push(x);
            let n = self.levels[k].len();
            if n % 2 == 1 {
                return;
            }
            x = net.h(self.tag, &self.levels[k][n - 2..]);
        }
    }

    pub fn truncate(&mut self, n: usize) {
        for (k, level) in self.levels.iter_mut().enumerate() {
            level.truncate(n >> k);
        }
    }

    /// Node j of level k in the tree of the first n members.
    fn node(&self, net: &Net, n: usize, k: usize, j: usize) -> W {
        let (lo, hi) = ((j as u128) << k, (j as u128 + 1) << k);
        if lo >= n as u128 {
            ZERO
        } else if hi <= n as u128 {
            self.levels[k][j]
        } else {
            net.h(self.tag, &[self.node(net, n, k - 1, 2 * j), self.node(net, n, k - 1, 2 * j + 1)])
        }
    }

    pub fn root(&self, net: &Net, d: usize, n: usize) -> W {
        self.node(net, n, d, 0)
    }

    /// The path of member i in the tree of depth d on the first n members.
    pub fn path(&self, net: &Net, d: usize, n: usize, i: usize) -> Path {
        (0..d).map(|k| (i >> k & 1 == 1, self.node(net, n, k, (i >> k) ^ 1))).collect()
    }
}
