//! The statement and the witness table.
use crate::format::*;
use crate::tree::{Quad, Read, POS_LEAF, POS_NODE};

/// A claim handed to the outer circuit: a run under the key (H) or ending in the digest (Sv) chi, back to epoch lo.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Port {
    pub chi: Quad,
    pub lo: u64,
    pub on: u64,
}
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Statement {
    pub hist: Quad,
    pub free: [u64; 2],
    pub ports: [Port; PORTS],
}
impl Statement {
    pub fn words(&self) -> Vec<u64> {
        let mut w = [&self.hist[..], &self.free[..]].concat();
        for p in &self.ports {
            w.extend(p.chi);
            w.extend([p.lo, p.on]);
        }
        w
    }
}

/// Lines in use, a multiple of 16; all later lines are zero.
#[derive(Clone)]
pub struct Table {
    pub statement: Statement,
    pub words: Vec<u64>,
    pub width: usize,
    /// Live lines so far.
    pub live: usize,
}

/// The borrow out of each bit of a - b.
fn borrows(a: &[u64], b: &[u64]) -> Quad {
    let mut c = false;
    std::array::from_fn(|h| {
        let (d, c1) = a[h].overflowing_sub(b[h]);
        let (d, c2) = d.overflowing_sub(c as u64);
        c = c1 | c2;
        (d ^ a[h] ^ b[h]) >> 1 | (c as u64) << 63
    })
}

/// Fills the sums of a line's compression from its first state, g and ww, and returns the digest.
pub fn fill_sums(f: &Format, x: &mut [u64]) -> Quad {
    let mut v: Vec<u32> = x[G..].iter().flat_map(|w| [*w as u32, (*w >> 32) as u32]).collect();
    for g in &f.gates {
        match *g {
            Gate::Add { i, x, y } => v[sum_half(i)] = x.map_or(0, |x| v[x]).wrapping_add(y.map_or(0, |y| v[y])),
            Gate::Rot { x, y, r } => v.push((v[x] ^ v[y]).rotate_right(r)),
        }
    }
    for w in SUMS..f.words() {
        x[w] = v[2 * (w - G)] as u64 | (v[2 * (w - G) + 1] as u64) << 32;
    }
    let rot = |w: u64| (w as u32).rotate_right(16) as u64 | (((w >> 32) as u32).rotate_right(16) as u64) << 32;
    [x[396] ^ x[399], x[397] ^ x[398], rot(x[402]), rot(x[403])]
}

impl Table {
    pub fn new(f: &Format, hist: Quad) -> Table {
        Table { statement: Statement { hist, ..Default::default() }, words: vec![], width: f.words(), live: 0 }
    }
    pub fn lines(&self) -> usize {
        self.words.len() / self.width
    }
    pub fn line(&mut self, i: usize) -> &mut [u64] {
        &mut self.words[i * self.width..(i + 1) * self.width]
    }
    /// H: a run under `key` on port j. The reads go from the newest epoch down, each around the key's nullifier.
    pub fn key_run(&mut self, f: &Format, j: usize, key: Quad, reads: &[Read]) {
        assert!(!f.service_kind());
        self.run(f, j, key, &[], &[], reads);
    }
    /// Sv: a run on port j over the given values, one for each read. Returns the end of the trail.
    pub fn service_run(&mut self, f: &Format, j: usize, values: &[Quad], reads: &[Read]) -> Quad {
        assert!(f.service_kind() && values.len() == reads.len());
        self.run(f, j, K0, values, &[], reads);
        self.statement.ports[j].chi
    }
    /// A list: a run on port j < 4 over the given values, newest first, from the digest of the older values.
    /// Port j shows that digest, and port j + 4 the digest of all.
    pub fn list_run(&mut self, f: &Format, j: usize, start: Quad, values: &[Quad], reads: &[Read]) {
        assert!(f.kind == Kind::List && values.len() == reads.len());
        let mut d = vec![start];
        values.iter().rev().for_each(|g| d.push(prover::hash::compress(&KL, [*g, *d.last().unwrap()].as_flattened().try_into().unwrap(), 0, length_flags(f.kind))));
        d.reverse();
        self.run(f, j, KL, values, &d[1..], reads);
        (self.statement.ports[j].chi, self.statement.ports[j + PORTS / 2].chi) = (start, d[0]);
    }
    fn run(&mut self, f: &Format, j: usize, mut key: Quad, values: &[Quad], older: &[Quad], reads: &[Read]) {
        let Some(last) = reads.last() else { return };
        let (sv, most) = (f.service_kind(), 4 << f.lr);
        assert!(self.live + reads.len() <= most, "no room for the run");
        self.words.resize((self.live + reads.len() + 1).next_multiple_of(16).min(most) * self.width, 0);
        for (i, r) in reads.iter().enumerate() {
            let n = self.live;
            let x = self.line(n);
            x[STATE + 4..STATE + 6].copy_from_slice(&key[..2]);
            x[STATE + 2..STATE + 4].copy_from_slice(&key[2..]);
            x[STATE + 1] = length_flags(f.kind);
            x[STATE + 6] = 0xA54FF53A3C6EF372;
            x[STATE + 7] = 0xBB67AE856A09E667;
            x[WW] = r.epoch | r.epoch << 32;
            if sv {
                x[G..G + 4].copy_from_slice(&values[i]);
            }
            if let Some(d) = older.get(i) {
                x[IN..IN + 4].copy_from_slice(d);
            }
            let out = fill_sums(f, x);
            x[if sv { OUT } else { G }..][..4].copy_from_slice(&out);
            let depth = r.quads.len() - 1;
            for (h, q) in r.quads.iter().enumerate() {
                x[16 * if h < depth { h } else { 14 }..][..16].copy_from_slice(q.as_flattened());
            }
            x.copy_within(4 * r.at..4 * r.at + 8, ZL);
            let (b0, b1) = (borrows(&x[ZL..], &x[G..]), borrows(&x[G..], &x[ZH..]));
            x[BORROWS..BORROWS + 4].copy_from_slice(&b0);
            x[BORROWS + 4..BORROWS + 8].copy_from_slice(&b1);
            let digit = |h: usize| (r.leaf >> (2 * h) & 3) as usize;
            x[SEL] = (0..depth - 1).fold(0, |s, h| s | 1 << (4 * h + digit(h)));
            let top = digit(depth - 1);
            x.copy_within(224 + 4 * top..228 + 4 * top, TT);
            x[FL] = 1 << (depth - 1) | 1 << (BIT_U + r.at) | 1 << (BIT_E + top) | 1 << LIVE | 1 << if i == 0 { SA } else { CT };
            x[PV..PV + 4].copy_from_slice(&r.prev);
            x[PK..PK + 4].copy_from_slice(&f.pk);
            (x[PN], x[PL], x[PC]) = (POS_NODE, POS_LEAF, r.position());
            x[ID] = 1 << j;
            x[ST] = ((i == 0) as u64) << j;
            x[EN] = ((i + 1 == reads.len()) as u64) << j;
            if sv && older.is_empty() {
                key = out;
            }
            self.live += 1;
            if self.live < most {
                let y = self.line(n + 1);
                y[NX..NX + 4].copy_from_slice(&r.prev);
                if sv {
                    y[NK..NK + 4].copy_from_slice(older.get(i).unwrap_or(&out));
                }
            }
        }
        self.statement.ports[j] = Port { chi: key, lo: last.epoch, on: 1 };
    }
}
