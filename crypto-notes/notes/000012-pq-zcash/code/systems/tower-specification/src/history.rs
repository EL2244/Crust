//! Epoch trees, records, reads and the history check (Section 13).
use crate::blake3::{self, END, ROOT};
use crate::checks::*;
use crate::keccak::turbo_block;
use crate::net::{tag, Net};
use crate::word::*;

const LEAF_LANE: u64 = 0xab04 << 48;
const QUAD_LANE: u64 = 0xab05 << 48;

pub fn h_leaf(net: &Net, q: &[W; 4]) -> W {
    turbo_block(&net.chain_id, q, LEAF_LANE)
}

pub fn h_quad(net: &Net, q: &[W; 4]) -> W {
    turbo_block(&net.chain_id, q, QUAD_LANE)
}

pub fn h_record(prev: &W, f: u64, lo: u64, fmt: u64, q: &[W; 4]) -> W {
    let lane = f.wrapping_add(lo.wrapping_mul(1 << 24)).wrapping_add(fmt.wrapping_mul(1 << 48)).wrapping_add(0xac << 56);
    turbo_block(prev, q, lane)
}

/// ka: the chaining value of H_nf after (mk, 0).
pub fn h_ka(net: &Net, mk: &W) -> W {
    blake3::compress(&net.tag_cv(tag::NF), mk, &ZERO, 0, 64, 0)
}

pub fn h_fin(ka: &W, f: u64) -> W {
    blake3::compress(ka, &num(f), &ZERO, 0, 32, END | ROOT)
}

/// One row of evidence: words, numbers, bits and a path.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Row {
    pub ws: Vec<W>,
    pub ns: Vec<u64>,
    pub bs: Vec<bool>,
    pub path: Path,
}

impl Row {
    pub fn shape(&self) -> (usize, usize, usize, usize) {
        (self.ws.len(), self.ns.len(), self.bs.len(), self.path.len())
    }
}

/// A closed epoch: its sorted words, the nodes up to level lambda, and its record.
pub struct EpochTree {
    pub words: Vec<W>,
    levels: Vec<Vec<W>>,
    pub epoch: u64,
    pub prev: W,
    pub record: W,
}

/// f on 0..n, on all cores when n is large.
pub fn par_map<T: Send>(n: usize, grain: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get());
    if n < grain || threads == 1 {
        return (0..n).map(f).collect();
    }
    let step = n.div_ceil(threads);
    let f = &f;
    std::thread::scope(|s| {
        let parts: Vec<_> = (0..n).step_by(step).map(|lo| s.spawn(move || (lo..n.min(lo + step)).map(f).collect::<Vec<T>>())).collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    })
}

impl EpochTree {
    pub fn new(net: &Net, epoch: u64, prev: W, mut words: Vec<W>) -> Self {
        words.sort_unstable_by(cmp);
        let mut t = EpochTree { words, levels: vec![], epoch, prev, record: ZERO };
        let last = t.words.len() / 3;
        let leaves = par_map(last + 1, 1 << 14, |a| h_leaf(net, &std::array::from_fn(|i| t.z(3 * a + i))));
        t.levels.push(leaves);
        for l in 0..t.lambda() {
            let next = par_map((last >> (2 * l + 2)) + 1, 1 << 14, |a| h_quad(net, &t.four(l, 4 * a)));
            t.levels.push(next);
        }
        t.record = h_record(&prev, epoch, net.lo(epoch), 0, &t.four(t.lambda(), 0));
        t
    }

    /// z_i: 0, the sorted words, then all ones.
    pub fn z(&self, i: usize) -> W {
        if i == 0 { ZERO } else { *self.words.get(i - 1).unwrap_or(&ONES) }
    }

    /// The least lambda with s' < 4^(lambda + 1).
    pub fn lambda(&self) -> usize {
        (self.words.len() / 3).max(1).ilog2() as usize / 2
    }

    fn four(&self, l: usize, a: usize) -> [W; 4] {
        std::array::from_fn(|i| *self.levels[l].get(a + i).unwrap_or(&ZERO))
    }

    /// The number of words below g.
    pub fn rank(&self, g: &W) -> usize {
        self.words.partition_point(|x| lt(x, g))
    }

    /// The read that opens the gap after z_i.
    pub fn read_at(&self, net: &Net, ka: W, i: usize, go: bool, port: Option<usize>) -> Row {
        let (d, m, lambda, a) = (net.p.depth, net.p.m, self.lambda(), i / 3);
        let mut ws = vec![self.prev];
        ws.extend((0..4).map(|j| self.z(3 * a + j)));
        for l in 0..=d {
            let l = l.min(lambda);
            ws.extend(self.four(l, 4 * (a >> (2 * l + 2))));
        }
        ws.push(ka);
        let mut bs = vec![true, i % 3 == 1, i % 3 == 2];
        for l in 0..=d {
            let q = a.checked_shr(2 * l as u32).unwrap_or(0);
            bs.extend([q & 1 == 1, q & 2 == 2]);
        }
        bs.extend((1..=d).map(|l| l > lambda));
        bs.push(go);
        bs.extend((0..m).map(|j| port == Some(j)));
        Row { ws, ns: vec![net.lo(self.epoch), self.epoch, 0], bs, path: vec![] }
    }

    /// The read for the nullifier of ka in this epoch, if that word is absent.
    pub fn read(&self, net: &Net, ka: W, go: bool, port: Option<usize>) -> Option<Row> {
        let g = h_fin(&ka, self.epoch);
        let i = self.rank(&g);
        (lt(&self.z(i), &g) && lt(&g, &self.z(i + 1))).then(|| self.read_at(net, ka, i, go, port))
    }
}

/// History evidence. Only reads up to the last live one are kept; idle reads, which are all 0, fill the rest up to K.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct History {
    /// m rows (ka; lo; use).
    pub ports: Vec<Row>,
    /// C rows of m bits.
    pub picks: Vec<Row>,
    pub reads: Vec<Row>,
}

pub fn idle_read(net: &Net) -> Row {
    let (d, m) = (net.p.depth, net.p.m);
    Row { ws: vec![ZERO; 4 * d + 10], ns: vec![0; 3], bs: vec![false; 3 * d + 6 + m], path: vec![] }
}

/// What the history check reads of a position: it spends, mk, birth epoch.
pub type Keyed = (bool, W, u64);

impl History {
    /// Honest evidence under an anchor whose records cover the epochs below n = x_0. `tree(f)` serves epoch f.
    pub fn build<'a>(net: &Net, n: u64, ps: &[Keyed], tree: impl Fn(u64) -> &'a EpochTree) -> Option<History> {
        let m = net.p.m;
        let owes = |p: &Keyed| p.0 && p.2 < n;
        let mut reads = vec![];
        for (j, p) in ps.iter().enumerate().filter(|y| y.1 .0) {
            let ka = h_ka(net, &p.1);
            let (mut cursor, mut go) = (n, false);
            while cursor > p.2 {
                let f = cursor - 1;
                cursor = net.lo(f);
                reads.push(tree(f).read(net, ka, go, (cursor <= p.2).then_some(j))?);
                go = true;
            }
        }
        if reads.len() > net.p.k {
            return None;
        }
        let port = |j: usize| match ps.get(j) {
            Some(p) if owes(p) => Row { ws: vec![h_ka(net, &p.1)], ns: vec![net.lo(p.2)], bs: vec![true], path: vec![] },
            _ => Row { ws: vec![ZERO], ns: vec![0], bs: vec![false], path: vec![] },
        };
        let pick = |(i, p): (usize, &Keyed)| Row { bs: (0..m).map(|j| owes(p) && j == i).collect(), ..Row::default() };
        Some(History { ports: (0..m).map(port).collect(), picks: ps.iter().enumerate().map(pick).collect(), reads })
    }

    pub fn shape_ok(&self, net: &Net) -> bool {
        let (d, m) = (net.p.depth, net.p.m);
        self.ports.len() == m
            && self.ports.iter().all(|r| r.shape() == (1, 1, 1, 0))
            && self.picks.len() == net.p.c
            && self.picks.iter().all(|r| r.shape() == (0, 0, m, 0))
            && self.reads.len() <= net.p.k
            && self.reads.iter().all(|r| r.shape() == (4 * d + 10, 3, 3 * d + 6 + m, 0))
    }

    /// The part that V checks: positions against ports.
    pub fn outer(&self, net: &Net, x: u64, ps: &[Keyed]) -> Verdict {
        for (p, pick) in ps.iter().zip(&self.picks) {
            net.need(COVER, !(p.0 && p.2 < net.x0(x)) || pick.bs.contains(&true))?;
            for (port, _) in self.ports.iter().zip(&pick.bs).filter(|y| *y.1) {
                net.need(slot(16), port.bs[0])?;
                net.need(slot(17), port.ws[0] == h_ka(net, &p.1))?;
                net.need(slot(18), port.ns[0] <= p.2)?;
            }
        }
        Ok(())
    }

    /// The relation of the history proof: reads against hist and the ports.
    pub fn inner(&self, net: &Net, hist: &W) -> Verdict {
        let d = net.p.depth;
        for r in &self.reads {
            net.need(slot(19), r.ns[1] < 1 << 24 && r.ns[0] < 1 << 24 && r.ns[2] < 256)?;
        }
        let (mut live, mut prev, mut key) = (false, ZERO, ZERO);
        for r in &self.reads {
            let (go, ka) = (r.bs[3 * d + 5], r.ws[4 * d + 9]);
            net.need(slot(11), !go || live)?;
            net.need(GAP_MK, !go || ka == key)?;
            check_read(net, if go { &prev } else { hist }, r)?;
            (live, prev, key) = (r.bs[0], r.ws[0], ka);
        }
        for (j, port) in self.ports.iter().enumerate() {
            let mut answers = self.reads.iter().filter(|r| r.bs[3 * d + 6 + j]).peekable();
            net.need(slot(12), !port.bs[0] || answers.peek().is_some())?;
            for r in answers {
                net.need(slot(13), r.bs[0])?;
                net.need(slot(14), r.ws[4 * d + 9] == port.ws[0])?;
                net.need(slot(15), r.ns[0] == port.ns[0])?;
            }
        }
        Ok(())
    }
}

fn check_read(net: &Net, record: &W, r: &Row) -> Verdict {
    let d = net.p.depth;
    let block = |l: usize| -> [W; 4] { r.ws[4 * l + 1..4 * l + 5].try_into().unwrap() };
    let live = r.bs[0];
    if live {
        let g = h_fin(&r.ws[4 * d + 9], r.ns[1]);
        let u = if r.bs[2] { 2 } else { r.bs[1] as usize };
        net.need(GAP_AT, *record == h_record(&r.ws[0], r.ns[1], r.ns[0], r.ns[2], &block(d + 1)))?;
        net.need(GAP_LO, lt(&r.ws[1 + u], &g))?;
        net.need(GAP_HI, lt(&g, &r.ws[2 + u]))?;
    }
    for l in 0..=d {
        if l > 0 && r.bs[2 * d + 4 + l] {
            net.need(slot(10), block(l + 1) == block(l))?;
        } else if live {
            let q = r.bs[2 * l + 3] as usize + 2 * r.bs[2 * l + 4] as usize;
            let h = if l == 0 { h_leaf(net, &block(0)) } else { h_quad(net, &block(l)) };
            net.need(GAP_IN, h == block(l + 1)[q])?;
        }
    }
    Ok(())
}
