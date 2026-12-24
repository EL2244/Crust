//! The virtual Keccak trace of Section D as a layered relation.
//!
//! Each committed state has a forward and a backward track. A track works in the first depths and is copied after that.
//! The wires of one state at a depth are the forward state, the backward values and the backward step's extra values,
//! 1,600 each, with bit z of lane x + 5y at 64 (x + 5y) + z. The linear part of a round always stands below the gates, so
//! that after a whole step the backward values are the inputs of Chi.
use crate::field::{El, Gf, LinMap};
use crate::keccak::State;
use crate::relation::Layered;
use crate::weights::{mask4, select, Run};
use rayon::prelude::*;
use std::{arch::x86_64::*, mem::MaybeUninit};

type Z = __m512i;
const BITS: usize = 1600;
const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// where pi sends lane x + 5y
const fn pi(l: usize) -> usize {
    l / 5 + 5 * ((2 * (l % 5) + 3 * (l / 5)) % 5)
}

/// The gates on one row: up to ten inputs and outputs, the first five in the track's lanes and the others in the extra lanes.
/// Output c is the sum of the inputs in lin[c] and of (input left[p]) (sum of the inputs in right[c][p]).
#[derive(Clone, Copy)]
struct Spec {
    ins: usize,
    outs: usize,
    lefts: usize,
    left: [usize; 5],
    lin: [u16; 10],
    right: [[u16; 5]; 10],
}
impl Spec {
    const fn new(ins: usize, outs: usize, left: &[usize]) -> Spec {
        let mut s = Spec { ins, outs, lefts: left.len(), left: [0; 5], lin: [0; 10], right: [[0; 5]; 10] };
        let mut p = 0;
        while p < left.len() {
            s.left[p] = left[p];
            p += 1;
        }
        s
    }
    /// Chi of inputs 0..5 on the outputs from 'at', with the left operands 0, 2 and 4
    const fn chi(mut self, at: usize) -> Spec {
        let mut i = 0;
        while i < 5 {
            let (j, k) = ((i + 1) % 5, (i + 2) % 5);
            self.lin[at + i] = 1 << i | 1 << k;
            if j % 2 == 1 || j == 4 {
                self.right[at + i][k / 2] = 1 << j;
            } else {
                self.right[at + i][j / 2] = 1 << k;
            }
            i += 1;
        }
        self
    }
    const fn copy(mut self) -> Spec {
        let mut i = 0;
        while i < 5 {
            self.lin[i] = 1 << i;
            i += 1;
        }
        self
    }
    const fn gated(&self, c: usize) -> bool {
        let r = self.right[c];
        r[0] | r[1] | r[2] | r[3] | r[4] != 0
    }
}
/// the products b0 b1, b0 b2, b1 b2 and b1 b3 are the extra values 5..9
const PAIRS: [(usize, usize); 4] = [(0, 1), (0, 2), (1, 2), (1, 3)];
const fn low22() -> Spec {
    let mut s = Spec::new(5, 9, &[0, 1]).copy();
    let mut q = 0;
    while q < 4 {
        s.right[5 + q][PAIRS[q].0] = 1 << PAIRS[q].1;
        q += 1;
    }
    s
}
/// the wire that holds a monomial of b, given as a set, if there is one
const fn wire22(m: u16) -> u16 {
    if m.count_ones() == 1 {
        return m;
    }
    let mut q = 0;
    while q < 4 {
        if m == 1 << PAIRS[q].0 | 1 << PAIRS[q].1 {
            return 32 << q;
        }
        q += 1;
    }
    0
}
const fn high22() -> Spec {
    let mut s = Spec::new(9, 5, &[3, 4]);
    let terms: [u16; 7] = [1, 4, 16, 24, 6, 18, 26];
    let mut i = 0;
    while i < 5 {
        let mut t = 0;
        while t < 7 {
            let m = (terms[t] << i | terms[t] >> (5 - i)) & 31;
            if wire22(m) != 0 {
                s.lin[i] ^= wire22(m);
            } else if m & 16 != 0 {
                s.right[i][1] ^= wire22(m ^ 16);
            } else {
                s.right[i][0] ^= wire22(m ^ 8);
            }
            t += 1;
        }
        i += 1;
    }
    s
}
const fn high35() -> Spec {
    let mut s = Spec::new(10, 5, &[0, 1, 2, 3, 4]);
    let mut i = 0;
    while i < 5 {
        let t = 32 << ((i + 2) % 5);
        s.lin[i] = 1 << i | t;
        s.right[i][(i + 1) % 5] = t;
        i += 1;
    }
    s
}
const FORWARD: usize = 0;
const SPECS: [Spec; 5] = [Spec::new(5, 5, &[0, 2, 4]).chi(0), Spec::new(5, 10, &[0, 2, 4]).copy().chi(5), high35(), low22(), high22()];

/// place of wire c of row y among two sets of 25 lanes; the extra values of row y take lanes 25 + 5y..
#[inline(always)]
const fn lane(y: usize, c: usize) -> usize {
    5 * y + c % 5 + 25 * (c / 5)
}

fn sum(x: &[u64], y: usize, mut set: u16) -> u64 {
    let mut s = 0;
    while set != 0 {
        s ^= x[lane(y, set.trailing_zeros() as usize)];
        set &= set - 1;
    }
    s
}
fn gates(g: &Spec, x: &[u64]) -> [u64; 50] {
    let mut o = [0; 50];
    for y in 0..5 {
        for c in 0..g.outs {
            o[lane(y, c)] = (0..g.lefts).fold(sum(x, y, g.lin[c]), |s, p| s ^ x[lane(y, g.left[p])] & sum(x, y, g.right[c][p]));
        }
    }
    o
}

/// On column parities, theta is multiplication by T = 1 + x + x^4 z, of order 192. The factors T^(2^k) of T^191, as shifts.
fn inverse_factors() -> impl Iterator<Item = (usize, usize, usize)> {
    [0, 1, 2, 3, 4, 5, 7].into_iter().map(|k| ((1 << k) % 5, (4 << k) % 5, (1 << k) % 64))
}

/// theta, rho and pi
fn linear(s: &[u64]) -> State {
    let p: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |t, y| t ^ s[x + 5 * y]));
    let mut o = [0; 25];
    for l in 0..25 {
        o[pi(l)] = (s[l] ^ p[(l + 4) % 5] ^ p[(l + 1) % 5].rotate_left(1)).rotate_left(RHO[l]);
    }
    o
}
fn linear_inverse(a: &[u64]) -> State {
    let mut s: State = std::array::from_fn(|l| a[pi(l)].rotate_right(RHO[l]));
    let p: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |t, y| t ^ s[x + 5 * y]));
    let mut q = p;
    for (i, j, r) in inverse_factors() {
        q = std::array::from_fn(|x| q[x] ^ q[(x + 5 - i) % 5] ^ q[(x + 5 - j) % 5].rotate_left(r as u32));
    }
    for l in 0..25 {
        s[l] ^= p[l % 5] ^ q[l % 5];
    }
    s
}

#[inline(always)]
unsafe fn ld(p: *const El, i: usize) -> Z {
    _mm512_loadu_si512(p.add(i) as *const _)
}
#[inline(always)]
unsafe fn st(p: *mut El, i: usize, x: Z) {
    _mm512_storeu_si512(p.add(i) as *mut _, x)
}
#[inline(always)]
unsafe fn xor3(a: Z, b: Z, c: Z) -> Z {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}

/// Five lanes of column sums, each stored twice so that a rotation is an offset.
#[repr(align(64))]
struct Columns(MaybeUninit<[[El; 128]; 5]>);
impl Columns {
    fn new() -> Columns {
        Columns(MaybeUninit::uninit())
    }
    #[inline(always)]
    unsafe fn put(&mut self, x: usize, z: usize, v: Z) {
        let p = self.0.as_mut_ptr() as *mut El;
        st(p, 128 * x + z, v);
        st(p, 128 * x + z + 64, v);
    }
    #[inline(always)]
    unsafe fn get(&self, x: usize, z: usize) -> Z {
        ld(self.0.as_ptr() as *const El, 128 * (x % 5) + z)
    }
}
unsafe fn parities(a: *const El, c: &mut Columns) {
    for x in 0..5 {
        for z in (0..64).step_by(4) {
            let l = |y: usize| ld(a, 64 * (x + 5 * y) + z);
            c.put(x, z, xor3(xor3(l(0), l(1), l(2)), l(3), l(4)));
        }
    }
}
/// dst[z] = src[z + r], indices modulo 64
#[inline(always)]
unsafe fn rotate(dst: *mut El, src: *const El, r: usize) {
    // four elements at a time; the group that wraps around is read in two parts
    let (q, m) = (r & !3, (0xffu32 << (2 * (4 - r % 4))) as u8);
    for z in (0..64).step_by(4) {
        let at = (z + q) % 64;
        let x = if at < 60 {
            ld(src, at + r % 4)
        } else {
            _mm512_mask_loadu_epi64(_mm512_maskz_loadu_epi64(!m, src.add(60 + r % 4) as *const i64), m, src.add(r % 4).sub(4) as *const i64)
        };
        st(dst, z, x);
    }
}
/// from coefficients on linear(s) to coefficients on s, in place; t is scratch
fn linear_transposed(a: &mut [El], t: &mut [El]) {
    assert!(a.len() >= BITS && t.len() >= BITS);
    let mut c = Columns::new();
    unsafe {
        let (o, t) = (a.as_mut_ptr(), t.as_mut_ptr());
        for l in 0..25 {
            rotate(t.add(64 * l), o.add(64 * pi(l)), RHO[l] as usize);
        }
        parities(t, &mut c);
        for x in 0..5 {
            for z in (0..64).step_by(4) {
                let (u, w) = (c.get(x + 1, z), c.get(x + 4, z + 1));
                for y in 0..5 {
                    let i = 64 * (x + 5 * y) + z;
                    st(o, i, xor3(ld(t, i), u, w));
                }
            }
        }
    }
}
/// from coefficients on linear_inverse(a) to coefficients on a, in place; t is scratch
fn linear_inverse_transposed(s: &mut [El], t: &mut [El]) {
    assert!(s.len() >= BITS && t.len() >= BITS);
    let mut c = [Columns::new(), Columns::new(), Columns::new()];
    unsafe {
        let (o, t) = (s.as_mut_ptr(), t.as_mut_ptr());
        parities(o, &mut c[0]);
        // c[0] keeps the parities, and the products alternate between the other two, ending in c[1]
        for (k, (i, j, r)) in inverse_factors().enumerate() {
            let (from, to) = (if k == 0 { 0 } else { 2 - k % 2 }, 1 + k % 2);
            for x in 0..5 {
                for z in (0..64).step_by(4) {
                    let p = xor3(c[from].get(x, z), c[from].get(x + i, z), c[from].get(x + j, z + r));
                    c[to].put(x, z, p);
                }
            }
        }
        for x in 0..5 {
            for z in (0..64).step_by(4) {
                let (u, w) = (c[0].get(x, z), c[1].get(x, z));
                for y in 0..5 {
                    let i = 64 * (x + 5 * y) + z;
                    st(t, i, xor3(ld(o, i), u, w));
                }
            }
        }
        for l in 0..25 {
            rotate(o.add(64 * pi(l)), t.add(64 * l), (64 - RHO[l] as usize) % 64);
        }
    }
}

/// From coefficients a on the outputs of the gates to coefficients on their inputs. wr and wl weigh the right and left factors.
/// The result replaces a, which has room for both.
fn pull_gates<const G: usize>(e: &Gf, a: &mut [El], phi: &LinMap, wr: &[El], wl: &[El]) {
    let g = const { SPECS[G] };
    assert!(a.len() >= BITS * g.outs.max(g.ins).div_ceil(5) && wr.len() == 320 * g.lefts && wl.len() == wr.len());
    unsafe {
        let mut mapped = [[MaybeUninit::uninit(); 16]; 10];
        for y in 0..5 {
            for c in 0..g.outs {
                if g.gated(c) {
                    let p = a.as_ptr().add(64 * lane(y, c));
                    for k in (0..16).step_by(2) {
                        let t = phi.ap8(ld(p, 4 * k), ld(p, 4 * k + 4));
                        mapped[c][k].write(t.0);
                        mapped[c][k + 1].write(t.1);
                    }
                }
            }
            for k in 0..16 {
                let at = |p: usize| 64 * (y * g.lefts + p) + 4 * k;
                let mut w = [_mm512_setzero_si512(); 5];
                for p in 0..g.lefts {
                    w[p] = e.up4(ld(wr.as_ptr(), at(p)));
                }
                let mut x = [_mm512_setzero_si512(); 10];
                for c in 0..g.outs {
                    x[c] = ld(a.as_ptr(), 64 * lane(y, c) + 4 * k);
                }
                for r in 0..g.ins {
                    let (mut s, mut m, mut any) = (_mm512_setzero_si512(), Gf::zero4(), false);
                    for c in 0..g.outs {
                        if g.lin[c] >> r & 1 == 1 {
                            s = _mm512_xor_si512(s, x[c]);
                        }
                    }
                    for p in 0..g.lefts {
                        if g.left[p] == r {
                            s = _mm512_xor_si512(s, ld(wl.as_ptr(), at(p)));
                        }
                        let (mut t, mut some) = (_mm512_setzero_si512(), false);
                        for c in 0..g.outs {
                            if g.right[c][p] >> r & 1 == 1 {
                                t = _mm512_xor_si512(t, mapped[c][k].assume_init());
                                some = true;
                            }
                        }
                        if some {
                            Gf::mac4(&mut m, w[p], t);
                            any = true;
                        }
                    }
                    if any {
                        s = _mm512_xor_si512(s, e.red4(m));
                    }
                    st(a.as_mut_ptr(), 64 * lane(y, r) + 4 * k, s);
                }
            }
        }
    }
}

/// one step of one track: its gates, the place of its wires among the state's, and its first left operand
#[derive(Clone, Copy)]
struct Step {
    gate: usize,
    at: usize,
    operand: usize,
}

pub struct Trace {
    pub calls: usize,
    schedule: Vec<(usize, usize)>,
    /// the round of the 24 that follows each committed state
    next: Vec<usize>,
    /// steps[d - 1][state] = the forward and the backward step
    steps: Vec<Vec<[Option<Step>; 2]>>,
    /// left operands of one call at each depth
    per_call: Vec<usize>,
}
pub struct Wires {
    bits: Vec<u64>,
    /// inputs[d - 1] has 75 words for each state: the inputs of the gates of depth d
    inputs: Vec<Vec<u64>>,
    /// the ends of the tracks, as states: forward, backward
    ends: Vec<[State; 2]>,
}
const STRIDE: usize = 3 * BITS;

impl Trace {
    /// schedule: (rounds backward, rounds forward) for each committed state; inv: 35 or 22 left operands for the inverse of Chi
    pub fn new(calls: usize, schedule: &[(usize, usize)], rounds: usize, inv: usize) -> Trace {
        assert!(schedule.iter().map(|s| s.0 + s.1).sum::<usize>() == rounds && rounds <= 24 && (inv == 35 || inv == 22));
        let depth = schedule.iter().map(|s| s.1.max(2 * s.0)).max().unwrap();
        let mut done = 24 - rounds;
        let next = schedule
            .iter()
            .map(|s| {
                done += s.0 + s.1;
                done - s.1
            })
            .collect();
        let (mut steps, mut per_call) = (vec![], vec![]);
        for d in 1..=depth {
            let mut n = 0;
            let mut step = |on: bool, gate: usize, at| {
                on.then(|| {
                    n += 320 * SPECS[gate].lefts;
                    Step { gate, at, operand: n - 320 * SPECS[gate].lefts }
                })
            };
            steps.push(
                schedule
                    .iter()
                    .map(|s| [step(d <= s.1, FORWARD, 0), step(d <= 2 * s.0, if inv == 35 { 2 } else { 4 } - d % 2, BITS)])
                    .collect(),
            );
            per_call.push(n);
        }
        Trace { calls, schedule: schedule.to_vec(), next, steps, per_call }
    }
    fn states(&self) -> usize {
        self.schedule.len()
    }

    /// the honest witness, from the whole input state of every call
    pub fn wires(&self, inputs: &[State]) -> Wires {
        assert_eq!(inputs.len(), self.calls);
        let first = self.next[0] - self.schedule[0].0;
        self.wires_of(
            inputs
                .par_iter()
                .flat_map_iter(|s| {
                    let (mut s, mut r, mut o) = (*s, first, vec![]);
                    for n in &self.next {
                        while r < *n {
                            s = gates(&SPECS[FORWARD], &linear(&s))[..25].try_into().unwrap();
                            s[0] ^= RC[r];
                            r += 1;
                        }
                        o.extend(s);
                    }
                    o
                })
                .collect(),
        )
    }
    /// the wires of any committed states
    pub fn wires_of(&self, bits: Vec<u64>) -> Wires {
        let runs: Vec<(Vec<[u64; 75]>, [State; 2])> = bits
            .par_chunks(25)
            .enumerate()
            .map(|(n, s)| {
                let i = n % self.states();
                let (mut f, mut b, mut run) = ([0; 50], [0; 50], vec![]);
                f[..25].copy_from_slice(s);
                b[..25].copy_from_slice(s);
                for (d, steps) in self.steps.iter().enumerate() {
                    let mut x = [0; 75];
                    if steps[i][0].is_some() {
                        x[..25].copy_from_slice(&linear(&f));
                        f = gates(&SPECS[FORWARD], &x);
                        f[0] ^= RC[self.next[i] + d];
                    }
                    if let Some(t) = steps[i][1] {
                        if d % 2 == 0 {
                            if d > 0 {
                                let s = linear_inverse(&b);
                                b[..25].copy_from_slice(&s);
                            }
                            b[0] ^= RC[self.next[i] - 1 - d / 2];
                        }
                        x[25..].copy_from_slice(&b);
                        b = gates(&SPECS[t.gate], &x[25..]);
                    }
                    run.push(x);
                }
                let end = if self.schedule[i].0 > 0 { linear_inverse(&b) } else { b[..25].try_into().unwrap() };
                (run, [f[..25].try_into().unwrap(), end])
            })
            .collect();
        let inputs = (0..self.steps.len()).map(|d| runs.iter().flat_map(|r| r.0[d]).collect()).collect();
        Wires { bits, inputs, ends: runs.into_iter().map(|r| r.1).collect() }
    }
    /// the input I_c and the output O_c of a call, as the wires have them
    pub fn ends(&self, w: &Wires, call: usize) -> (State, State) {
        (w.ends[call * self.states()][1], w.ends[(call + 1) * self.states() - 1][0])
    }

    /// the number of elements tau that batch the junctions, s equations to an element
    pub fn junctions(&self, s: u32) -> usize {
        (self.calls * (self.states() - 1) * BITS).div_ceil(s as usize)
    }
    /// The coefficients at depth J of the batched junctions, plus <w_in, I> + <w_out, O>; these have 1,600 entries for each call.
    pub fn claim(&self, e: &Gf, tau: &[El], w_in: &[El], w_out: &[El]) -> Vec<El> {
        let c = self.states();
        assert!(tau.len() == self.junctions(e.s) && w_in.len() == BITS * self.calls && w_out.len() == w_in.len());
        let mut a = vec![0; self.calls * c * STRIDE];
        a.par_chunks_mut(STRIDE).enumerate().for_each_init(
            || (Run::default(), vec![0; BITS]),
            |(run, t), (n, a)| {
                let (call, i) = (n / c, n % c);
                let junction = (n - call) * BITS;
                a[..BITS].copy_from_slice(if i + 1 < c { run.basis(e, tau, junction, BITS) } else { &w_out[BITS * call..][..BITS] });
                a[BITS..2 * BITS].copy_from_slice(if i > 0 {
                    run.basis(e, tau, junction - BITS, BITS)
                } else {
                    &w_in[BITS * call..][..BITS]
                });
                if self.schedule[i].0 > 0 {
                    linear_inverse_transposed(&mut a[BITS..], t)
                }
            },
        );
        a
    }
}

impl Layered for Trace {
    type Wires = Wires;
    fn depth(&self) -> usize {
        self.steps.len()
    }
    fn witness_bits(&self) -> usize {
        BITS * self.states() * self.calls
    }
    fn operands(&self, d: usize) -> usize {
        self.calls * self.per_call[d - 1]
    }
    fn witness<'a>(&self, w: &'a Wires) -> &'a [u64] {
        &w.bits
    }
    fn left(&self, w: &Wires, d: usize) -> Vec<u64> {
        let mut o = Vec::with_capacity(self.operands(d) / 64);
        for (n, x) in w.inputs[d - 1].chunks(75).enumerate() {
            for t in self.steps[d - 1][n % self.states()].iter().flatten() {
                let g = &SPECS[t.gate];
                for y in 0..5 {
                    o.extend(g.left[..g.lefts].iter().map(|l| x[t.at / 64 + lane(y, *l)]));
                }
            }
        }
        o
    }
    fn right(&self, w: &Wires, d: usize, a: &[El]) -> Vec<El> {
        let c = self.states();
        let mut out = vec![0; self.operands(d)];
        out.par_chunks_mut(self.per_call[d - 1]).enumerate().for_each(|(call, o)| {
            for (i, steps) in self.steps[d - 1].iter().enumerate() {
                for t in steps.iter().flatten() {
                    let (g, n) = (&SPECS[t.gate], call * c + i);
                    let (x, a) = (&w.inputs[d - 1][75 * n + t.at / 64..], &a[STRIDE * n + t.at..STRIDE * (n + 1)]);
                    for y in 0..5 {
                        for p in 0..g.lefts {
                            let o = &mut o[t.operand + 64 * (y * g.lefts + p)..][..64];
                            for c in (0..g.outs).filter(|c| g.right[*c][p] != 0) {
                                let (m, a) = (sum(x, y, g.right[c][p]), &a[64 * lane(y, c)..][..64]);
                                for z in (0..64).step_by(4) {
                                    unsafe {
                                        let s = ld(o.as_ptr(), z);
                                        st(o.as_mut_ptr(), z, _mm512_mask_xor_epi64(s, mask4(m >> z), s, ld(a.as_ptr(), z)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        });
        out
    }
    fn pull(&self, e: &Gf, d: usize, mut a: Vec<El>, phi: &LinMap, wu: &[El], wy: &[El], v: &mut El) -> Vec<El> {
        let c = self.states();
        let scratch = || (Run::default(), Run::default(), vec![0; BITS]);
        let state = |(ru, ry, t): &mut (Run, Run, Vec<El>), n: usize, a: &mut [El]| {
            let (i, mut v) = (n % c, 0);
            for step in self.steps[d - 1][i].iter().flatten() {
                let (from, len) = (n / c * self.per_call[d - 1] + step.operand, 320 * SPECS[step.gate].lefts);
                let (wr, wl, a) = (ru.dual(e, wu, from, len), ry.basis(e, wy, from, len), &mut a[step.at..]);
                let forward = step.gate == FORWARD;
                if forward {
                    v ^= select(a, RC[self.next[i] + d - 1]);
                }
                [pull_gates::<0>, pull_gates::<1>, pull_gates::<2>, pull_gates::<3>, pull_gates::<4>][step.gate](e, a, phi, wr, wl);
                if forward {
                    linear_transposed(a, t);
                } else if d % 2 == 1 {
                    v ^= select(a, RC[self.next[i] - 1 - d / 2]);
                    if d > 1 {
                        linear_inverse_transposed(a, t)
                    }
                }
            }
            v
        };
        if d > 1 {
            *v ^= a.par_chunks_mut(STRIDE).enumerate().map_init(scratch, |s, (n, a)| state(s, n, a)).reduce(|| 0, |x, y| x ^ y);
            return a;
        }
        let mut out = vec![0; self.witness_bits()];
        *v ^= a
            .par_chunks_mut(STRIDE)
            .zip(out.par_chunks_mut(BITS))
            .enumerate()
            .map_init(scratch, |s, (n, (a, o))| {
                let v = state(s, n, a);
                for z in 0..BITS {
                    o[z] = a[z] ^ a[BITS + z];
                }
                v
            })
            .reduce(|| 0, |x, y| x ^ y);
        out
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::weights::tests::random;

    /// Descends with random maps and weights. A claim <A, x> = v at depth d splits as <A', x> + sum_p y_p G_p, so after pull
    /// the new claim holds with v + sum_p (y_p G_p + wu b_i^* phi(G_p) + wy b_i y_p). Returns the discrepancy at depth 0.
    pub fn descend<R: Layered>(r: &R, w: &R::Wires, e: &Gf, mut a: Vec<El>, mut v: El) -> El {
        let s = e.s as usize;
        for d in (1..=r.depth()).rev() {
            let n = r.operands(d);
            let (y, g) = (r.left(w, d), r.right(w, d, &a));
            assert!(g.len() == n && y.len() == n.div_ceil(64));
            let phi = LinMap::new(&random(s, e, 3 * d as u128));
            let (wu, wy) = (random(n.div_ceil(s), e, 3 * d as u128 + 1), random(n.div_ceil(s), e, 3 * d as u128 + 2));
            for p in 0..n {
                v ^= e.mul(e.mul(wu[p / s], e.dual[p % s]), phi.ap(g[p]));
                if y[p / 64] >> (p % 64) & 1 == 1 {
                    v ^= g[p] ^ e.mul(wy[p / s], 1 << (p % s));
                }
            }
            a = r.pull(e, d, a, &phi, &wu, &wy, &mut v);
        }
        assert_eq!(a.len(), r.witness_bits());
        a.chunks(64).zip(r.witness(w)).fold(v, |s, (a, x)| s ^ select(a, *x))
    }
    fn check(schedule: &[(usize, usize)], rounds: usize, inv: usize) {
        let (e, t) = (Gf::new(106), Trace::new(3, schedule, rounds, inv));
        let inputs: Vec<State> =
            (0..3).map(|c| std::array::from_fn(|l| random(1, &e, 100 * c + l as u128)[0] as u64 * (c as u64).min(1))).collect();
        let w = t.wires(&inputs);
        if rounds == 24 {
            assert_eq!(t.ends(&w, 0).1[..2], [0xf1258f7940e1dde7, 0x84d5ccf933c0478a]);
        }
        let (tau, wi, wo) = (random(t.junctions(e.s), &e, 7), random(3 * BITS, &e, 8), random(3 * BITS, &e, 9));
        let mut v = 0;
        for c in 0..3 {
            let (i, o) = t.ends(&w, c);
            assert_eq!(i, inputs[c]);
            for l in 0..25 {
                v ^= select(&wi[BITS * c + 64 * l..], i[l]) ^ select(&wo[BITS * c + 64 * l..], o[l]);
            }
        }
        assert_eq!(descend(&t, &w, &e, t.claim(&e, &tau, &wi, &wo), v), 0);
        for bit in [0, 1777, t.witness_bits() - 1] {
            let mut b = w.bits.clone();
            b[bit / 64] ^= 1 << (bit % 64);
            assert_ne!(descend(&t, &t.wires_of(b), &e, t.claim(&e, &tau, &wi, &wo), v), 0);
        }
    }
    #[test]
    fn schedules() {
        for inv in [35, 22] {
            check(&[(4, 8); 2], 24, inv);
            check(&[(1, 2); 8], 24, inv);
            check(&[(2, 4); 2], 12, inv);
            check(&[(1, 2); 4], 12, inv);
            check(&[(0, 9), (3, 6), (3, 3)], 24, inv);
        }
        check(&[(0, 1); 24], 24, 35);
    }
    #[test]
    fn inverse_of_chi_and_counts() {
        for (lo, hi) in [(1, 2), (3, 4)] {
            let mut a = [0; 50];
            for i in 0..5 {
                a[i] = (0..32).fold(0u64, |s, n| s | (n >> i & 1) << n);
            }
            assert_eq!(gates(&SPECS[hi], &gates(&SPECS[lo], &gates(&SPECS[FORWARD], &a)))[..5], a[..5]);
        }
        let t = Trace::new(217, &[(4, 8); 2], 24, 35);
        for d in 1..=8 {
            assert_eq!(t.operands(d), 64 * 217 * 2 * (15 + if d % 2 == 1 { 15 } else { 25 }));
        }
        assert_eq!(t.witness_bits(), 694400);
    }
}
