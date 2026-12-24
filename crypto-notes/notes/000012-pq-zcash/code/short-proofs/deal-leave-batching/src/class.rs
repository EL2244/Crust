//! Classes (Section A.2): the lane circuit, the glue, the levels, and the demonstration relation.
use crate::large::*;
use crate::small::tables;
use prover::hash::{GI, IV, SCHED};

pub const WIRES: usize = 13312;
pub const REAL: usize = 12800;
pub const PORTS: usize = 23;
pub const GATE_WORDS: usize = 367;
/// tail bits of a row, and N_0
pub const TAIL: usize = 4096;
pub const N0: usize = 108 << 12;
/// (strata t, log size d, grinding g) of levels 0 to 3
pub const LEVELS: [(usize, usize, u32); 4] = [(218, 8, 18), (222, 8, 13), (87, 7, 12), (48, 6, 12)];
// Ports are 64-bit words; port i is the pair of 32-bit wire words 2i, 2i + 1.
pub const VALUE: usize = 0;
pub const SIBLINGS: usize = 4;
pub const SELECT: usize = 12;
pub const COUNTER: usize = 13;
pub const OUT: usize = 14;
pub const X: usize = 18;
pub const Y: usize = 19;
pub const SUM: usize = 20;
pub const AND: usize = 21;
pub const OVERFLOW: usize = 22;
const ALU_CARRY: usize = 46;
const SWAP: usize = 48;
const CARRY: usize = 64;
/// The counters of the lanes' hash calls start with four one bits, which no tweak does.
pub const LANE_COUNTER: u64 = 0xf << 60;

/// Bit j of the result is bit s[j] of the argument, or zero if s[j] is 32.
pub type Sel = [u8; 32];
pub fn rot(n: usize) -> Sel {
    std::array::from_fn(|j| ((j + n) % 32) as u8)
}
pub fn up() -> Sel {
    std::array::from_fn(|j| if j == 0 { 32 } else { j as u8 - 1 })
}
fn top() -> Sel {
    std::array::from_fn(|j| if j == 0 { 31 } else { 32 })
}

/// A way to evaluate words of 32 affine forms. Gate word k holds the gates (p, u) = (32 (k / 16) + j, k % 16) for j <
/// 32.
pub trait Forms {
    type W: Clone;
    fn wire(&mut self, j: usize) -> Self::W;
    fn konst(&mut self, c: u32) -> Self::W;
    fn xor(&mut self, a: &mut Self::W, b: &Self::W);
    fn sel(&mut self, a: &Self::W, s: &Sel) -> Self::W;
    fn gate(&mut self, a: &Self::W, b: &Self::W, c: &Self::W);
    /// x += y, with the carries out in wire word j
    fn add(&mut self, x: &mut Self::W, y: &Self::W, j: usize) {
        let o = self.wire(j);
        let u = self.sel(&o, &up());
        carry_gate(self, x, y, o, u);
    }
    fn xor_rot(&mut self, d: &mut Self::W, a: &Self::W, n: usize) {
        self.xor(d, a);
        *d = self.sel(d, &rot(n));
    }
}
fn carry_gate<C: Forms + ?Sized>(c: &mut C, x: &mut C::W, y: &C::W, mut o: C::W, u: C::W) {
    let mut b = y.clone();
    c.xor(x, &u);
    c.xor(&mut b, &u);
    c.xor(&mut o, &u);
    c.gate(x, &b, &o);
    c.xor(x, y);
}

/// The lane circuit: two swaps, one compression, a 64-bit addition and a 64-bit AND.
pub fn lane<C: Forms>(c: &mut C) {
    let mut cell: Vec<C::W> = (0..24).map(|j| c.wire(j)).collect();
    let select = c.wire(2 * SELECT);
    for s in 0..2 {
        let e = c.sel(&select, &[s as u8; 32]);
        for i in 8 * s..8 * s + 8 {
            let (p, mut d) = (c.wire(SWAP + i), cell[i].clone());
            c.xor(&mut d, &cell[i + 8]);
            c.gate(&e, &d, &p);
            c.xor(&mut cell[i], &p);
            c.xor(&mut cell[i + 8], &p);
        }
    }
    let msg = cell.split_off(8);
    let mut v = cell;
    for w in &IV[..4] {
        v.push(c.konst(*w));
    }
    v.push(c.wire(2 * COUNTER));
    v.push(c.wire(2 * COUNTER + 1));
    v.push(c.konst(64));
    v.push(c.konst(27));
    let mut j = CARRY;
    for r in 0..7 {
        for g in 0..8 {
            let [a, b, cc, d] = v.get_disjoint_mut(GI[g]).unwrap();
            for (h, (n1, n2)) in [(16, 12), (8, 7)].into_iter().enumerate() {
                c.add(a, b, j);
                c.add(a, &msg[SCHED[r][2 * g + h]], j + 1);
                c.xor_rot(d, a, n1);
                c.add(cc, d, j + 2);
                c.xor_rot(b, cc, n2);
                j += 3;
            }
        }
    }
    let ones = c.konst(!0);
    for i in 0..8 {
        let (l, h) = v.split_at_mut(8);
        c.xor(&mut l[i], &h[i]);
        let o = c.wire(2 * OUT + i);
        c.gate(&ones, &l[i], &o);
    }
    let mut carry = c.konst(0);
    for i in 0..2 {
        let (mut x, y, o) = (c.wire(2 * X + i), c.wire(2 * Y + i), c.wire(ALU_CARRY + i));
        let n = c.wire(2 * AND + i);
        c.gate(&x, &y, &n);
        let mut u = c.sel(&o, &up());
        c.xor(&mut u, &carry);
        carry = c.sel(&o, &top());
        carry_gate(c, &mut x, &y, o, u);
        let s = c.wire(2 * SUM + i);
        c.gate(&ones, &x, &s);
    }
    let f = c.wire(2 * OVERFLOW);
    c.gate(&ones, &carry, &f);
}

/// The real wires of one lane.
pub type Lane = [u32; REAL / 32];
pub fn port(l: &Lane, i: usize) -> u64 {
    l[2 * i] as u64 | (l[2 * i + 1] as u64) << 32
}
pub fn set_port(l: &mut Lane, i: usize, v: u64) {
    l[2 * i] = v as u32;
    l[2 * i + 1] = (v >> 32) as u32;
}
struct Bits<'a>(&'a Lane, u32);
impl Forms for Bits<'_> {
    type W = u32;
    fn wire(&mut self, j: usize) -> u32 {
        self.0[j]
    }
    fn konst(&mut self, c: u32) -> u32 {
        c
    }
    fn xor(&mut self, a: &mut u32, b: &u32) {
        *a ^= b
    }
    fn sel(&mut self, a: &u32, s: &Sel) -> u32 {
        (0..32).fold(0, |o, j| o | ((*a as u64 >> s[j] & 1) as u32) << j)
    }
    fn gate(&mut self, a: &u32, b: &u32, c: &u32) {
        self.1 |= a & b ^ c
    }
    fn add(&mut self, x: &mut u32, y: &u32, j: usize) {
        let o = self.0[j];
        carry_gate(self, x, y, o, o << 1)
    }
    fn xor_rot(&mut self, d: &mut u32, a: &u32, n: usize) {
        *d = (*d ^ a).rotate_right(n as u32)
    }
}
pub fn gates_hold(l: &Lane) -> bool {
    let mut c = Bits(l, 0);
    lane(&mut c);
    c.1 == 0
}
/// Completes a lane from its input ports.
pub fn fill(l: &mut Lane) {
    let carries = |x: u32, y: u32, c: u32| {
        let s = x.wrapping_add(y).wrapping_add(c);
        (s, x & y | (x ^ y) & !s)
    };
    let mut cell: [u32; 24] = l[..24].try_into().unwrap();
    for i in 0..16 {
        let p = (cell[i] ^ cell[i + 8]) & (l[2 * SELECT] >> (i / 8) & 1).wrapping_neg();
        l[SWAP + i] = p;
        cell[i] ^= p;
        cell[i + 8] ^= p;
    }
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(&cell[..8]);
    v[8..12].copy_from_slice(&IV[..4]);
    v[12..].copy_from_slice(&[l[2 * COUNTER], l[2 * COUNTER + 1], 64, 27]);
    let mut j = CARRY;
    for r in 0..7 {
        for g in 0..8 {
            let [a, b, c, d] = GI[g];
            for (h, (n1, n2)) in [(16, 12), (8, 7)].into_iter().enumerate() {
                (v[a], l[j]) = carries(v[a], v[b], 0);
                (v[a], l[j + 1]) = carries(v[a], cell[8 + SCHED[r][2 * g + h]], 0);
                v[d] = (v[d] ^ v[a]).rotate_right(n1);
                (v[c], l[j + 2]) = carries(v[c], v[d], 0);
                v[b] = (v[b] ^ v[c]).rotate_right(n2);
                j += 3;
            }
        }
    }
    for i in 0..8 {
        l[2 * OUT + i] = v[i] ^ v[i + 8];
    }
    let mut c = 0;
    for i in 0..2 {
        let (x, y) = (l[2 * X + i], l[2 * Y + i]);
        (l[2 * SUM + i], l[ALU_CARRY + i]) = carries(x, y, c);
        l[2 * AND + i] = x & y;
        c = l[ALU_CARRY + i] >> 31;
    }
    l[2 * OVERFLOW] = c;
}

/// The forms at one vector of wires over F, gate by gate: out[0..3][u + 16 p] are a, b and c.
struct Values<'a>(&'a [F], [Vec<F>; 3], usize);
impl Forms for Values<'_> {
    type W = [F; 32];
    fn wire(&mut self, j: usize) -> Self::W {
        self.0[32 * j..32 * j + 32].try_into().unwrap()
    }
    fn konst(&mut self, c: u32) -> Self::W {
        std::array::from_fn(|j| F::k((c >> j & 1) as u64))
    }
    fn xor(&mut self, a: &mut Self::W, b: &Self::W) {
        for j in 0..32 {
            a[j] += b[j]
        }
    }
    fn sel(&mut self, a: &Self::W, s: &Sel) -> Self::W {
        s.map(|i| a.get(i as usize).copied().unwrap_or(F::ZERO))
    }
    fn gate(&mut self, a: &Self::W, b: &Self::W, c: &Self::W) {
        for (o, w) in self.1.iter_mut().zip([a, b, c]) {
            for j in 0..32 {
                o[gate_number(self.2, j)] = w[j];
            }
        }
        self.2 += 1;
    }
}
pub fn gate_number(k: usize, j: usize) -> usize {
    k % 16 + 16 * (32 * (k / 16) + j)
}
pub fn forms_at(z: &[F]) -> [Vec<F>; 3] {
    let mut c = Values(z, std::array::from_fn(|_| vec![F::ZERO; 1 << 14]), 0);
    lane(&mut c);
    c.1
}
/// psi[u + 16 p] = eq(tau, p) beta_u
pub fn psi(tau: &[F]) -> Vec<F> {
    let mut o: Vec<F> = eq_table(tau, F::ONE)[..768].iter().flat_map(|e| tables().beta.map(|b| e.mulk(b))).collect();
    o.resize(1 << 14, F::ZERO);
    o
}

/// The circuit as a list of operations, for running it backward.
#[derive(Debug)]
enum Op {
    Wire(usize),
    Konst(u32),
    Xor(usize, usize),
    Sel(usize, Sel),
}
#[derive(Default, Debug)]
struct Tape(Vec<Op>, Vec<[usize; 3]>);
impl Tape {
    fn push(&mut self, o: Op) -> usize {
        self.0.push(o);
        self.0.len() - 1
    }
}
impl Forms for Tape {
    type W = usize;
    fn wire(&mut self, j: usize) -> usize {
        self.push(Op::Wire(j))
    }
    fn konst(&mut self, c: u32) -> usize {
        self.push(Op::Konst(c))
    }
    fn xor(&mut self, a: &mut usize, b: &usize) {
        *a = self.push(Op::Xor(*a, *b))
    }
    fn sel(&mut self, a: &usize, s: &Sel) -> usize {
        self.push(Op::Sel(*a, *s))
    }
    fn gate(&mut self, a: &usize, b: &usize, c: &usize) {
        self.1.push([*a, *b, *c])
    }
}
/// (M0, M) such that the sum over gates g of w[0][g] a_g + w[1][g] b_g + w[2][g] c_g is M0 + <M, z>
pub fn combine_forms(w: [&[F]; 3]) -> (F, Vec<F>) {
    let mut t = Tape::default();
    lane(&mut t);
    let mut adj = vec![[F::ZERO; 32]; t.0.len()];
    let (mut m0, mut m) = (F::ZERO, vec![F::ZERO; WIRES]);
    for (k, g) in t.1.iter().enumerate() {
        for i in 0..3 {
            for j in 0..32 {
                adj[g[i]][j] += w[i][gate_number(k, j)];
            }
        }
    }
    for (n, op) in t.0.iter().enumerate().rev() {
        let a = adj[n];
        for j in 0..32 {
            match op {
                Op::Wire(i) => m[32 * i + j] += a[j],
                Op::Konst(c) => {
                    if c >> j & 1 == 1 {
                        m0 += a[j]
                    }
                }
                Op::Xor(x, y) => {
                    adj[*x][j] += a[j];
                    adj[*y][j] += a[j]
                }
                Op::Sel(x, s) => {
                    if s[j] < 32 {
                        adj[*x][s[j] as usize] += a[j]
                    }
                }
            }
        }
    }
    (m0, m)
}
/// The weights of c P + c' P' on the 384 pad wires.
pub fn pad_weights(c: F, c2: F) -> Vec<F> {
    (0..384)
        .map(|a| {
            let mut e = F::ZERO;
            e.0[a % 192 / 64] = 1 << (a % 64);
            e * if a < 192 { c } else { c2 }
        })
        .collect()
}
/// The weights of the sum of th[i] U_i on the port wires.
pub fn port_weights(th: &[F]) -> Vec<F> {
    th.iter().flat_map(|t| (0..64).map(|i| t.mulk(1 << i))).collect()
}

#[derive(Clone, Debug)]
pub enum Side {
    Const(u64),
    Word(usize),
}
/// The sum of coefficient times port over (lane, port, coefficient) equals a constant or a 64-bit word of the
/// statement.
#[derive(Clone, Debug)]
pub struct Glue(pub Vec<(usize, usize, F)>, pub Side);
#[derive(Clone)]
pub struct Class {
    pub number: u8,
    pub m: usize,
    pub b: usize,
    pub k: usize,
    pub one_trip: bool,
    pub statement: usize,
    pub glue: Vec<Glue>,
    pub description: Vec<u8>,
}
impl Class {
    pub fn new(
        number: u8,
        m: usize,
        slots: usize,
        k: usize,
        one_trip: bool,
        statement: usize,
        glue: Vec<Glue>,
    ) -> Class {
        assert!(
            m.is_power_of_two()
                && (64..=1024).contains(&m)
                && slots.is_power_of_two()
                && (32..=1024).contains(&slots)
                && (1..=8).contains(&k)
                && statement % 32 == 0
                && glue.len() >= 10
        );
        let mut t = Tape::default();
        lane(&mut t);
        let description = format!("deal-and-leave 1; X keyed BLAKE3 XOF; ML-KEM-768; ML-DSA-65; helper unscaled; class {number} m {m} B {slots} k {k} one-trip {one_trip} statement {statement} levels {LEVELS:?} circuit {}",
            blake3::hash(format!("{t:?} {glue:?} {:?}", tables().beta).as_bytes())).into_bytes();
        Class { number, m, b: slots.trailing_zeros() as usize, k, one_trip, statement, glue, description }
    }
    /// The demonstration relation: chains of 32 calls. Each chain has 256 glue constraints and 32 bytes of statement.
    pub fn demo_glue(m: usize) -> Vec<Glue> {
        let mut g = vec![];
        let t = |l, p| (l, p, F::ONE);
        for l in 0..m {
            let last = l % 32 == 31;
            g.push(Glue(vec![t(l, COUNTER)], Side::Const(LANE_COUNTER | l as u64)));
            g.push(Glue(vec![t(l, SELECT)], Side::Const([0, 1, 3][l % 3])));
            g.push(Glue(vec![t(l, Y), t(l, OUT)], Side::Const(0)));
            g.push(if l % 32 == 0 {
                Glue(vec![t(l, X)], Side::Const(1))
            } else {
                Glue(vec![t(l, X), t(l - 1, SUM)], Side::Const(0))
            });
            for i in 0..4 {
                g.push(if !last {
                    Glue(vec![t(l, OUT + i), t(l + 1, VALUE + i)], Side::Const(0))
                } else if i > 0 {
                    Glue(vec![t(l, OUT + i)], Side::Word(l / 32 * 4 + i))
                } else {
                    Glue(vec![t(l, OUT), t(l, SUM)], Side::Word(l / 32 * 4))
                });
            }
        }
        g
    }
    pub fn demo(number: u8, m: usize, slots: usize, k: usize, one_trip: bool) -> Class {
        Class::new(number, m, slots, k, one_trip, m, Class::demo_glue(m))
    }
    pub fn slots(&self) -> usize {
        1 << self.b
    }
    pub fn kappa(&self) -> usize {
        self.b - 5
    }
    pub fn lg(&self) -> usize {
        self.m.trailing_zeros() as usize
    }
    /// A table is stored as rows of bytes: byte v of row q holds wire v on the planes 8q to 8q + 7.
    pub fn rows(&self) -> usize {
        (self.m + 192) / 8
    }
    pub fn table_len(&self) -> usize {
        self.rows() * WIRES
    }
    pub fn core_len(&self) -> usize {
        self.m / 8 * REAL
    }
    /// A helper is stored as 1560 rows of m + 32 bytes: two rows for each p, then 24 for the mask.
    pub fn helper_len(&self) -> usize {
        if self.one_trip { 0 } else { 1560 * (self.m + 32) }
    }
    pub fn e_len(&self) -> usize {
        24 * (self.m + 32)
    }
    /// (Theta_i(omega_l) at index m i + l, the constant in y(x), the weights of the statement's words in y(x))
    pub fn compress_glue(&self, theta: F) -> (Vec<F>, F, Vec<F>) {
        let (mut th, mut c, mut w, mut p) =
            (vec![F::ZERO; PORTS * self.m], F::ZERO, vec![F::ZERO; self.statement / 8], F::ONE);
        for g in &self.glue {
            p = p * theta;
            for (l, i, e) in &g.0 {
                th[self.m * i + l] += p * *e;
            }
            match g.1 {
                Side::Const(v) => c += p.mulk(v),
                Side::Word(i) => w[i] += p,
            }
        }
        (th, c, w)
    }
    pub fn valid(&self, x: &[u8], w: &[Lane]) -> bool {
        x.len() == self.statement
            && w.len() == self.m
            && w.iter().all(gates_hold)
            && self.glue.iter().all(|g| {
                g.0.iter().fold(F::ZERO, |s, (l, i, e)| s + e.mulk(port(&w[*l], *i)))
                    == F::k(match g.1 {
                        Side::Const(v) => v,
                        Side::Word(i) => word(x, i),
                    })
            })
    }
}
pub fn word(x: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap())
}
pub fn right_side(c: F, w: &[F], x: &[u8]) -> F {
    w.iter().enumerate().fold(c, |s, (i, e)| s + e.mulk(word(x, i)))
}
/// A statement and witness of the demonstration relation, from a seed.
pub fn demo_instance(m: usize, seed: u64) -> (Vec<u8>, Vec<Lane>) {
    let mut r = blake3::Hasher::new().update(&seed.to_le_bytes()).finalize_xof();
    let (mut w, mut x): (Vec<Lane>, Vec<u8>) = (vec![], vec![]);
    for l in 0..m {
        let mut a = [0u32; 400];
        r.fill(bytes_mut(&mut a[..24]));
        set_port(&mut a, X, 1);
        if l % 32 > 0 {
            a[..8].copy_from_slice(&w[l - 1][2 * OUT..2 * OUT + 8]);
            set_port(&mut a, X, port(&w[l - 1], SUM));
        }
        set_port(&mut a, SELECT, [0, 1, 3][l % 3]);
        set_port(&mut a, COUNTER, LANE_COUNTER | l as u64);
        fill(&mut a);
        let y = port(&a, OUT);
        set_port(&mut a, Y, y);
        fill(&mut a);
        if l % 32 == 31 {
            for i in 0..4 {
                x.extend((port(&a, OUT + i) ^ if i == 0 { port(&a, SUM) } else { 0 }).to_le_bytes());
            }
        }
        w.push(a);
    }
    (x, w)
}
