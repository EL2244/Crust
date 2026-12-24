//! Poseidon2 of width 24, Merkle trees with plain or coset leaves, the transcript, and the seed map of Appendix S7.
use crate::field::*;
use crate::ntt::Code;
use std::sync::OnceLock;

pub const T: usize = 24;
pub const DIGEST: usize = 9; // elements in a digest
pub const COSET: usize = 10; // elements in a value of h_0
pub const SALT: usize = 20; // elements in a salt
pub const KEY: usize = 35; // a 2 x 4 Hankel matrix over E, then the offset o in E^2
pub type Digest = [F; DIGEST];

/// Round constants from the Grain register of Poseidon; round numbers and matrices as in Plonky3.
fn constants() -> &'static Vec<Vec<F>> {
    static C: OnceLock<Vec<Vec<F>>> = OnceLock::new();
    C.get_or_init(|| {
        let init = [(1, 2), (0, 4), (31, 12), (T, 12), (8, 10), (23, 10), ((1 << 30) - 1, 30)];
        let mut s: Vec<u8> = init.iter().flat_map(|&(v, n)| (0..n).rev().map(move |i| (v >> i & 1) as u8)).collect();
        let mut step = || {
            let b = s[62] ^ s[51] ^ s[38] ^ s[23] ^ s[13] ^ s[0];
            s.remove(0);
            s.push(b);
            b
        };
        for _ in 0..160 {
            step();
        }
        let mut bit = || loop {
            let (a, b) = (step(), step());
            if a == 1 {
                break b as u32;
            }
        };
        let mut el = || loop {
            let x = (0..31).fold(0, |a, _| a << 1 | bit());
            if x < P {
                break F::new(x);
            }
        };
        (0..31).map(|r| (0..if (4..27).contains(&r) { 1 } else { T }).map(|_| el()).collect()).collect()
    })
}
#[inline(always)]
fn external<R: Ring>(x: &mut [R; T]) {
    for c in x.chunks_exact_mut(4) {
        let (a, b, d, e) = (c[0], c[1], c[2], c[3]);
        let s = a + b + d + e;
        c[0] = s + a + b + b;
        c[1] = s + b + d + d;
        c[2] = s + d + e + e;
        c[3] = s + e + a + a;
    }
    let s: [R; 4] = std::array::from_fn(|i| (x[i] + x[i + 4]) + (x[i + 8] + x[i + 12]) + (x[i + 16] + x[i + 20]));
    for i in 0..T {
        x[i] = x[i] + s[i % 4]
    }
}
/// All ones plus the diagonal (-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4), followed by signed powers of 1/2.
#[inline(always)]
fn internal<R: Ring>(x: &mut [R; T]) {
    let q: [R; 6] =
        std::array::from_fn(|i| (x[4 * i + 1] + x[4 * i + 2]) + if i == 0 { x[3] } else { x[4 * i] + x[4 * i + 3] });
    let rest = (q[0] + q[1]) + (q[2] + q[3]) + (q[4] + q[5]);
    let s = rest + x[0];
    let double = |a: R| a + a;
    x[0] = rest - x[0];
    x[1] = s + x[1];
    x[2] = s + double(x[2]);
    x[3] = s + x[3].halve(1);
    x[4] = s + double(x[4]) + x[4];
    x[5] = s + double(double(x[5]));
    x[6] = s - x[6].halve(1);
    x[7] = s - (double(x[7]) + x[7]);
    x[8] = s - double(double(x[8]));
    for (i, k) in [8, 2, 3, 4, 5, 6, 24].into_iter().enumerate() {
        x[9 + i] = s + x[9 + i].halve(k)
    }
    for (i, k) in [8, 3, 4, 5, 6, 7, 9, 24].into_iter().enumerate() {
        x[16 + i] = s - x[16 + i].halve(k)
    }
}
/// The permutation, with the S-box supplied by the caller, so that circuits and traces can share it.
#[inline(always)]
pub fn rounds<R: Ring>(x: &mut [R; T], mut sbox: impl FnMut(R) -> R) {
    external(x);
    for rc in constants() {
        if rc.len() > 1 {
            for i in 0..T {
                x[i] = sbox(x[i] + R::lift(rc[i]))
            }
            external(x)
        } else {
            x[0] = sbox(x[0] + R::lift(rc[0]));
            internal(x)
        }
    }
}
pub fn permute<R: Ring>(x: &mut [R; T]) {
    rounds(x, |a| a * a * a)
}
/// A sponge with OUT elements of capacity and output. The last element of the state starts as the length.
pub fn sponge<R: Ring, const OUT: usize>(input: &[R]) -> [R; OUT] {
    let mut x = [R::zero(); T];
    x[T - 1] = R::lift(F::new(input.len() as u32 * 16 + OUT as u32));
    for c in input.chunks(T - OUT) {
        for (a, &b) in x.iter_mut().zip(c) {
            *a = *a + b
        }
        permute(&mut x)
    }
    std::array::from_fn(|i| x[i])
}
pub fn compress<R: Ring>(l: &[R], r: &[R]) -> [R; DIGEST] {
    let mut x = [R::zero(); T];
    x[..DIGEST].copy_from_slice(l);
    x[DIGEST..2 * DIGEST].copy_from_slice(r);
    permute(&mut x);
    std::array::from_fn(|i| x[i])
}
fn compress_all(pairs: &[(Digest, Digest)]) -> Vec<Digest> {
    let mut out = Vec::with_capacity(pairs.len());
    for c in pairs.chunks(16) {
        let at = |k: usize| &c[k.min(c.len() - 1)];
        let d = compress::<V>(
            &std::array::from_fn::<V, DIGEST, _>(|i| V::from(|k| at(k).0[i])),
            &std::array::from_fn::<V, DIGEST, _>(|i| V::from(|k| at(k).1[i])),
        );
        out.extend((0..c.len()).map(|k| d.map(|v| v.0[k])))
    }
    out
}
/// The digests of sixteen leaves. With a key and salts, this is h(y, s) for y = h_0(leaf) + o + T s.
fn leaf_digests(leaf: &[V], keyed: Option<(&[F], &[V])>) -> [V; DIGEST] {
    let Some((key, salt)) = keyed else { return sponge(leaf) };
    let (h0, k) = (sponge::<V, COSET>(leaf), words(key));
    let word = |v: &[V], i: usize| Ext::<V>(std::array::from_fn(|j| v[D * i + j]));
    let mut pair = vec![];
    for i in 0..2 {
        pair.extend((0..4).fold(word(&h0, i) + k[5 + i].wide(), |y, j| y + k[i + j].wide() * word(salt, j)).0)
    }
    pair.extend(salt);
    sponge(&pair)
}

pub struct Tree {
    pub code: Code,
    salts: Option<Vec<V>>,
    levels: Vec<Vec<Digest>>,
}
impl Tree {
    /// Commits to the rows of a code. With randomness, it draws a key and salts and sends the key before the root.
    pub fn commit(code: Code, rng: Option<&mut Rng>, ch: Option<&mut Prover>) -> Tree {
        let keyed = rng.map(|r| (r.elements(KEY), r.lanes(code.n / 16 * SALT)));
        let mut level = Vec::with_capacity(code.n);
        for i in 0..code.n / 16 {
            let d = leaf_digests(code.block(i), keyed.as_ref().map(|(k, s)| (&k[..], &s[i * SALT..(i + 1) * SALT])));
            level.extend((0..16).map(|k| d.map(|v| v.0[k])))
        }
        let mut levels = vec![level];
        while levels.last().unwrap().len() > 1 {
            let pairs: Vec<_> = levels.last().unwrap().chunks(2).map(|c| (c[0], c[1])).collect();
            levels.push(compress_all(&pairs))
        }
        if let Some(ch) = ch {
            if let Some((k, _)) = &keyed {
                ch.send(Kind::Key, k)
            }
            ch.send(if keyed.is_some() { Kind::KeyedNode } else { Kind::Node }, &levels.last().unwrap()[0]);
        }
        Tree { code, salts: keyed.map(|k| k.1), levels }
    }
    pub fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }
    /// Opens the leaves at sorted, distinct positions: leaves and salts, then side nodes.
    pub fn open(&self, at: &[usize], ch: &mut Prover) {
        for &x in at {
            ch.hint(Kind::Leaf, &self.code.row(x));
            if let Some(s) = &self.salts {
                ch.hint(Kind::Salt, &(0..SALT).map(|j| s[x / 16 * SALT + j].0[x % 16]).collect::<Vec<_>>())
            }
        }
        let mut at = at.to_vec();
        for level in &self.levels[..self.levels.len() - 1] {
            for &x in &at {
                if at.binary_search(&(x ^ 1)).is_err() {
                    ch.hint(if self.salts.is_some() { Kind::KeyedNode } else { Kind::Node }, &level[x ^ 1])
                }
            }
            at = at.iter().map(|x| x / 2).collect();
            at.dedup();
        }
    }
}
pub struct Commitment {
    pub key: Option<Vec<F>>,
    pub root: Digest,
    pub w: usize,
    pub n: usize,
}
impl Commitment {
    pub fn receive(keyed: bool, w: usize, n: usize, ch: &mut Verifier) -> Check<Commitment> {
        let key = if keyed { Some(ch.recv(KEY)?) } else { None };
        Ok(Commitment { key, root: ch.recv(DIGEST)?.try_into().unwrap(), w, n })
    }
    /// Reads and checks an opening.
    pub fn open(&self, at: &[usize], ch: &mut Verifier) -> Check<Vec<Vec<F>>> {
        let (mut rows, mut salts) = (vec![], vec![]);
        for _ in at {
            rows.push(ch.hint(self.w)?);
            if self.key.is_some() {
                salts.push(ch.hint(SALT)?)
            }
        }
        let mut level: Vec<(usize, Digest)> = vec![];
        for i in (0..at.len()).step_by(16) {
            let lanes = |v: &[Vec<F>], n: usize| {
                (0..n).map(|c| V::from(|k| v[(i + k).min(at.len() - 1)][c])).collect::<Vec<V>>()
            };
            let salt = self.key.as_ref().map(|_| lanes(&salts, SALT));
            let d =
                leaf_digests(&lanes(&rows, self.w), self.key.as_ref().map(|k| (&k[..], &salt.as_ref().unwrap()[..])));
            level.extend((i..at.len().min(i + 16)).map(|j| (at[j], d.map(|v| v.0[j - i]))))
        }
        for _ in 0..self.n.trailing_zeros() {
            let (mut pairs, mut next, mut i) = (vec![], vec![], 0);
            while i < level.len() {
                let (x, d) = level[i];
                if x % 2 == 0 && level.get(i + 1).is_some_and(|y| y.0 == x + 1) {
                    pairs.push((d, level[i + 1].1));
                    i += 1
                } else {
                    let s: Digest = ch.hint(DIGEST)?.try_into().unwrap();
                    pairs.push(if x % 2 == 0 { (d, s) } else { (s, d) })
                }
                next.push(x / 2);
                i += 1
            }
            level = next.into_iter().zip(compress_all(&pairs)).collect()
        }
        ensure(level[0].1 == self.root, "Merkle root")?;
        Ok(rows)
    }
}

pub type Check<X> = Result<X, String>;
pub fn ensure(ok: bool, what: &str) -> Check<()> {
    if ok { Ok(()) } else { Err(what.to_string()) }
}

/// A duplex sponge of rate 15.
#[derive(Clone)]
pub struct Duplex {
    x: [F; T],
    fill: usize,
    left: usize,
}
impl Duplex {
    const RATE: usize = T - DIGEST;
    pub fn new() -> Duplex {
        Duplex { x: [F::ZERO; T], fill: 0, left: 0 }
    }
    fn turn(&mut self) {
        self.x[T - 1] = self.x[T - 1] + F::new(self.fill as u32 + 1);
        permute(&mut self.x);
        self.fill = 0;
        self.left = Self::RATE
    }
    pub fn absorb(&mut self, v: &[F]) {
        for &a in v {
            if self.fill == Self::RATE {
                self.turn()
            }
            self.x[self.fill] = self.x[self.fill] + a;
            self.fill += 1
        }
        self.left = 0
    }
    fn squeeze(&mut self) -> F {
        if self.left == 0 {
            self.turn()
        }
        self.left -= 1;
        self.x[self.left]
    }
    fn accepts(&mut self, nonce: F, bits: usize) -> bool {
        self.turn();
        self.absorb(&[nonce]);
        self.squeeze().value() & ((1 << bits) - 1) == 0
    }
    /// The least nonce that is accepted.
    fn search(&self, bits: usize) -> F {
        let mut d = self.clone();
        d.turn();
        d.x[T - 1] = d.x[T - 1] + F::new(2);
        (0..)
            .step_by(16)
            .find_map(|n| {
                let mut x = d.x.map(V::lift);
                x[0] = x[0] + V::from(|k| F::new(n + k as u32));
                permute(&mut x);
                (0..16).find(|&k| x[Self::RATE - 1].0[k].value() & ((1 << bits) - 1) == 0).map(|k| F::new(n + k as u32))
            })
            .unwrap()
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Kind {
    Clear,
    Leaf,
    Salt,
    Key,
    KeyedNode,
    Node,
    Nonce,
}
/// The prover's end of the transcript. With a script, it receives those challenges whatever it sends. For tests, lie
/// names one message, counted by sent, that is changed before it is absorbed: its last element rises by 1, or its nonce
/// does no work.
pub struct Prover {
    sponge: Duplex,
    pub proof: Vec<F>,
    pub kinds: Vec<Kind>,
    pub drawn: Vec<F>,
    pub grinding: f64,
    script: Option<Vec<F>>,
    pub lie: Option<usize>,
    pub sent: usize,
}
/// The verifier's end. Both ends must start from the key's name and the instance.
pub struct Verifier<'a> {
    sponge: Duplex,
    proof: &'a [F],
    script: Option<&'a [F]>,
}
pub trait Coins {
    fn coin(&mut self) -> F;
    fn challenge(&mut self) -> E {
        Ext(std::array::from_fn(|_| self.coin()))
    }
    fn challenges(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.challenge()).collect()
    }
    /// t positions below n, sorted and without repeats.
    fn queries(&mut self, t: usize, n: usize) -> Vec<usize> {
        let mut q: Vec<usize> = (0..t).map(|_| self.coin().value() as usize % n).collect();
        q.sort();
        q.dedup();
        q
    }
}
impl Prover {
    pub fn new(start: &[F], script: Option<Vec<F>>) -> Prover {
        let mut sponge = Duplex::new();
        sponge.absorb(start);
        Prover { sponge, proof: vec![], kinds: vec![], drawn: vec![], grinding: 0.0, script, lie: None, sent: 0 }
    }
    pub fn hint(&mut self, k: Kind, v: &[F]) {
        self.proof.extend(v);
        self.kinds.resize(self.proof.len(), k)
    }
    fn lies(&mut self) -> bool {
        self.sent += 1;
        self.lie == Some(self.sent - 1)
    }
    pub fn send(&mut self, k: Kind, v: &[F]) {
        self.hint(k, v);
        let end = self.proof.len();
        if self.lies() {
            self.proof[end - 1] = self.proof[end - 1] + F::ONE
        }
        self.sponge.absorb(&self.proof[end - v.len()..])
    }
    pub fn send_ext(&mut self, v: &[E]) {
        self.send(Kind::Clear, &flat(v))
    }
    pub fn grind(&mut self, bits: usize) {
        if bits == 0 {
            return;
        }
        let clock = std::time::Instant::now();
        let lie = self.lies();
        let n = if lie {
            (0..).map(F::new).find(|&n| !self.sponge.clone().accepts(n, bits)).unwrap()
        } else if self.script.is_some() {
            F::ZERO
        } else {
            self.sponge.search(bits)
        };
        self.grinding += clock.elapsed().as_secs_f64();
        self.hint(Kind::Nonce, &[n]);
        assert!(self.sponge.accepts(n, bits) || self.script.is_some() || lie)
    }
}
impl Coins for Prover {
    fn coin(&mut self) -> F {
        let x = match &self.script {
            Some(s) => s[self.drawn.len()],
            None => self.sponge.squeeze(),
        };
        self.drawn.push(x);
        x
    }
}
impl<'a> Verifier<'a> {
    pub fn new(start: &[F], proof: &'a [F], script: Option<&'a [F]>) -> Self {
        let mut sponge = Duplex::new();
        sponge.absorb(start);
        Verifier { sponge, proof, script }
    }
    /// A word of p or more could add as one element and multiply as another, and so open a leaf in two ways.
    pub fn hint(&mut self, n: usize) -> Check<Vec<F>> {
        ensure(self.proof.len() >= n, "short proof")?;
        let (a, b) = self.proof.split_at(n);
        self.proof = b;
        ensure(a.iter().all(|x| x.0 < P), "not an element")?;
        Ok(a.to_vec())
    }
    pub fn recv(&mut self, n: usize) -> Check<Vec<F>> {
        let v = self.hint(n)?;
        self.sponge.absorb(&v);
        Ok(v)
    }
    pub fn recv_ext(&mut self, n: usize) -> Check<Vec<E>> {
        Ok(words(&self.recv(n * D)?))
    }
    pub fn grind(&mut self, bits: usize) -> Check<()> {
        if bits == 0 {
            return Ok(());
        }
        let n = self.hint(1)?[0];
        ensure(self.sponge.accepts(n, bits) || self.script.is_some(), "proof of work")
    }
    pub fn finish(&self) -> Check<()> {
        ensure(self.proof.is_empty(), "long proof")
    }
}
impl Coins for Verifier<'_> {
    fn coin(&mut self) -> F {
        match &mut self.script {
            Some(s) => {
                let x = s[0];
                *s = &s[1..];
                x
            }
            None => self.sponge.squeeze(),
        }
    }
}

/// Keyed BLAKE3 as a generator of uniform elements of F, by rejection.
pub struct Rng {
    out: blake3::OutputReader,
    buf: Vec<u8>,
    at: usize,
    pub count: usize,
}
impl Rng {
    pub fn new(seed: &[u8; 32]) -> Rng {
        Rng { out: blake3::Hasher::new_keyed(seed).finalize_xof(), buf: vec![0; 4096], at: 4096, count: 0 }
    }
    pub fn test(n: u8) -> Rng {
        Rng::new(&[n; 32])
    }
    #[inline]
    pub fn element(&mut self) -> F {
        self.count += 1;
        loop {
            if self.at == self.buf.len() {
                self.out.fill(&mut self.buf);
                self.at = 0
            }
            let x = u32::from_le_bytes(self.buf[self.at..self.at + 4].try_into().unwrap()) >> 1;
            self.at += 4;
            if x < P {
                return F(x);
            }
        }
    }
    pub fn elements(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.element()).collect()
    }
    pub fn lanes(&mut self, n: usize) -> Vec<V> {
        (0..n).map(|_| V::from(|_| self.element())).collect()
    }
    pub fn below(&mut self, n: usize) -> usize {
        self.element().0 as usize % n
    }
}
impl Coins for Rng {
    fn coin(&mut self) -> F {
        self.element()
    }
}

/// Multiplication in GF(2)[X] modulo X^128 + X^7 + X^2 + X + 1, without branches on the operands.
fn mul128(mut a: u128, b: u128) -> u128 {
    let mut r = 0;
    for i in 0..128 {
        r ^= a & (b >> i & 1).wrapping_neg();
        a = a << 1 ^ (0x87 & (a >> 127).wrapping_neg())
    }
    r
}
/// The seeds of Appendix S7, from three strings and the digest of everything that an attempt reads.
pub struct Seeds {
    keys: [[u8; 32]; 3],
    x: [u8; 32],
}
impl Seeds {
    pub fn new(strings: &[[u8; 32]; 3], input: &[u8; 32]) -> Seeds {
        let (mut keys, mut x) = ([[0; 32]; 3], blake3::Hasher::new());
        for (j, string) in strings.iter().enumerate() {
            let mut b = [0u8; 304];
            blake3::Hasher::new_keyed(string).update(&[0, j as u8 + 1]).finalize_xof().fill(&mut b);
            let w = |i: usize| u128::from_le_bytes(b[16 * i..16 * i + 16].try_into().unwrap());
            keys[j].copy_from_slice(&b[..32]); // then a salt of 128 bytes and a matrix of 144
            x.update(&b[160..]).update(blake3::hash(&b[32..160]).as_bytes());
            for i in 0..2 {
                x.update(&(0..8).fold(w(i), |y, l| y ^ mul128(w(10 + i + l), w(2 + l))).to_le_bytes());
            }
        }
        Seeds { keys, x: *x.update(input).finalize().as_bytes() }
    }
    pub fn attempt(&self, i: u32) -> Rng {
        let mut seed = [0; 32];
        for (j, k) in self.keys.iter().enumerate() {
            let h =
                blake3::Hasher::new_keyed(k).update(&[j as u8 + 1]).update(&self.x).update(&i.to_le_bytes()).finalize();
            for (a, b) in seed.iter_mut().zip(h.as_bytes()) {
                *a ^= b
            }
        }
        Rng::new(&seed)
    }
}
pub fn bytes(v: &[F]) -> Vec<u8> {
    v.iter().flat_map(|x| x.value().to_le_bytes()).collect()
}
