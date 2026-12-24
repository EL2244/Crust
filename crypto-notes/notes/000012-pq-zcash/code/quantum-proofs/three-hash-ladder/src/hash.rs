//! H_g on SHAKE256, natively and in a table of Keccak blocks, with the nullifier's mask and the 4-ary note tree.
//! Inside base::with_hash(&SHAKE, ..), the base's relations call these in place of keyed BLAKE3.
use crate::block::*;
use base::{bit, bytes, chk, val, words, Dg, Named, Path, Z};
use prover::circuit::*;
use std::cell::RefCell;
use tiny_keccak::{Hasher, Shake};
use values::NET;

/// Words absorbed by one permutation.
const RATE: usize = 17;
/// The byte after the tag: SHAKE's suffix 1111 and both bits of the padding.
const PAD: u64 = 0x9f << 56;
/// Levels of the note tree.
pub const LEVELS: usize = 24;

pub static SHAKE: Named = Named { hash: named, hash_in: named_in, mask, mask_in, climb_in };

/// The 7-byte tag: the network, four bytes for g, and the length in bytes. A name of at most three letters
/// leaves the fourth byte for an index.
pub fn tag(g: &str, index: u8, n: usize) -> u64 {
    assert!(g.len() <= 3 + (index == 0) as usize && 8 * n < 1 << 16);
    let mut t = [0u8; 8];
    t[0] = NET;
    t[4] = index;
    t[1..1 + g.len()].copy_from_slice(g.as_bytes());
    t[5..7].copy_from_slice(&(8 * n as u16).to_le_bytes());
    u64::from_le_bytes(t)
}
/// Permutations on n words.
pub fn permutations(n: usize) -> usize {
    n / RATE + 1
}
/// out words of SHAKE256 on x, zeros up to eight bytes before the end of a block, and the tag.
pub fn shake(tag: u64, x: &[u64], out: usize) -> Vec<u64> {
    let mut m = bytes(x);
    m.resize(8 * (RATE * permutations(x.len()) - 1), 0);
    let (mut h, mut o) = (Shake::v256(), vec![0; 8 * out]);
    h.update(&m);
    h.update(&tag.to_le_bytes()[..7]);
    h.finalize(&mut o);
    words(&o)
}
pub fn h(g: &str, x: &[u64]) -> Dg {
    shake(tag(g, 0, x.len()), x, 4).try_into().unwrap()
}
/// f_j(ka; lam)
pub fn f(j: usize, ka: &Dg, lam: &Dg) -> Vec<u64> {
    shake(tag("kn", j as u8, 8), &[*ka, *lam].concat(), 12)
}
/// The base writes a cell's public values as 34 words under st, the first being 2 + 2^8 first + 2^9 last.
/// Here d hashes the other 33, and the two bits go into the index byte of its tag.
fn is_fact(g: &str, n: usize) -> bool {
    g == "st" && n == 34
}
const KIND_SHIFT: u32 = 24;
fn named(g: &'static str, x: &[u64]) -> Dg {
    if is_fact(g, x.len()) {
        assert!((x[0] ^ 2) & !0x300 == 0);
        return shake(tag("d", 0, 33) ^ (x[0] ^ 2) << KIND_SHIFT, &x[1..], 4).try_into().unwrap();
    }
    h(g, x)
}
fn mask(keys: [&Dg; 3], lam: &Dg) -> Vec<u64> {
    let y = [0, 1, 2].map(|j| f(j, keys[j], lam));
    (0..12).map(|i| y[0][i] ^ y[1][i] ^ y[2][i]).collect()
}
pub fn node(children: &[Dg; 4]) -> Dg {
    h("nt", &children.concat())
}
/// A level of a path is three entries: the position, below 4, with each sibling in turn.
fn children(cur: &Dg, level: &[(u8, Dg)]) -> [Dg; 4] {
    let p = level[0].0 as usize & 3;
    std::array::from_fn(|i| if i == p { *cur } else { level[i - (i > p) as usize].1 })
}
pub fn climb(x: &Dg, path: &Path) -> Dg {
    path.chunks(3).fold(*x, |x, l| node(&children(&x, l)))
}

/// A planted fault: the word that the named tie fixes, counted from the start of the circuit, is shifted by delta,
/// and the computation goes on from the shifted value.
#[derive(Clone, Copy)]
pub struct Fault {
    pub name: &'static str,
    pub at: usize,
    pub delta: u64,
}
thread_local!(static FAULTS: RefCell<Vec<Fault>> = const { RefCell::new(vec![]) });
pub fn with_faults<T>(f: &[Fault], run: impl FnOnce() -> T) -> T {
    FAULTS.set(f.to_vec());
    let r = run();
    FAULTS.set(vec![]);
    r
}
pub fn with_fault<T>(f: Fault, run: impl FnOnce() -> T) -> T {
    with_faults(&[f], run)
}
fn shift(name: &str) -> u64 {
    FAULTS.with_borrow_mut(|v| {
        v.iter_mut().filter(|f| f.name == name).fold(0, |s, f| {
            f.at = f.at.wrapping_sub(1);
            if f.at == usize::MAX { s ^ f.delta } else { s }
        })
    })
}
/// Word j of a block, tied to a wire.
fn tied(c: &mut Cx, blk: usize, j: usize, name: &'static str, wire: &Kv) -> Kv {
    let w = c.put(blk, j, &In::New(wire.v() ^ shift(name)));
    chk(c, name, |c| c.eqk(&w, wire));
    w
}
/// What fixes a word of the input state: nothing, or a tie to a wire.
pub enum Word {
    Free(u64),
    Tied(&'static str, Kv),
}

/// One permutation in four blocks. Returns the input and output states.
pub fn permutation(c: &mut Cx, input: Vec<Word>) -> (Vec<Kv>, Vec<Kv>) {
    let (mut first, mut out) = (vec![], Vec::<Kv>::new());
    for q in 0..4 {
        let blk = c.take(&KECCAK);
        let a: Vec<Kv> = match q {
            0 => input.iter().enumerate().map(|(i, w)| match w {
                Word::Free(v) => c.put(blk, IN + i, &In::New(*v)),
                Word::Tied(name, k) => tied(c, blk, IN + i, name, k),
            }).collect(),
            // Two links use rows 0 * 0 = x, since the linear rows alone would not fit in 2^(nb + 2).
            2 | 3 => {
                let a: Vec<Kv> =
                    (0..25).map(|i| c.put(blk, IN + i, &In::New(out[i].v() ^ shift("keccak.link")))).collect();
                let mut d: Vec<Kv> = a.iter().zip(&out).map(|(x, y)| x.xor(y)).collect();
                d.resize(27, Kv::default());
                let z = Fv::default();
                chk(c, "keccak.link", |c| d.chunks(3).for_each(|t| c.enforce(&z, &z, &Fv::pack(t))));
                a
            }
            _ => (0..25).map(|i| tied(c, blk, IN + i, "keccak.link", &out[i])).collect(),
        };
        let k = c.ck(control(q));
        let k = tied(c, blk, CONTROL, "keccak.control", &k);
        let s = rounds(&std::array::from_fn(|i| a[i].v()), k.v());
        out = (0..25).map(|i| c.put(blk, OUT + i, &In::New(s[i]))).collect();
        if q == 0 {
            first = a;
        }
    }
    (first, out)
}

/// The sponge on x with a wired tag. Returns the message wires and the first 17 words of output.
pub fn shake_in(c: &mut Cx, tag: &Kv, x: Vec<In>) -> (Vec<Kv>, Vec<Kv>) {
    let (n, last) = (x.len(), RATE * permutations(x.len()) - 1);
    let end = tag.xor(&c.ck(PAD));
    let (mut s, mut message, mut x) = (vec![Kv::default(); 25], vec![], x.into_iter());
    for b in 0..permutations(n) {
        let input = (0..25).map(|i| match (i < RATE).then(|| x.next()) {
            None => Word::Tied("hash.capacity", s[i].clone()),
            Some(Some(In::New(v))) => Word::Free(s[i].v() ^ v),
            Some(Some(In::Wire(w))) => Word::Tied("hash.input", s[i].xor(w)),
            _ if RATE * b + i == last => Word::Tied("hash.tag", s[i].xor(&end)),
            _ => Word::Tied("hash.zero", s[i].clone()),
        }).collect();
        let (a, o) = permutation(c, input);
        message.extend((0..RATE).map(|i| a[i].xor(&s[i])));
        s = o;
    }
    message.truncate(n);
    s.truncate(RATE);
    (message, s)
}
fn digest(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn h_in(c: &mut Cx, g: &str, x: Vec<In>) -> (Vec<Kv>, Dv) {
    let t = c.ck(tag(g, 0, x.len()));
    let (m, o) = shake_in(c, &t, x);
    (m, digest(&o))
}
fn named_in(c: &mut Cx, g: &'static str, mut x: Vec<In>) -> (Vec<Kv>, Dv) {
    if !is_fact(g, x.len()) {
        return h_in(c, g, x);
    }
    let kind = match x.remove(0) {
        In::New(v) => c.word(v),
        In::Wire(w) => w.clone(),
        In::Zero => Kv::default(),
    };
    let t = kind.xor(&c.ck(2)).scale(1 << KIND_SHIFT).xor(&c.ck(tag("d", 0, 33)));
    let (m, o) = shake_in(c, &t, x);
    ([vec![kind], m].concat(), digest(&o))
}
fn mask_in(c: &mut Cx, keys: &[Dv], lam: &Dv) -> Vec<Kv> {
    let mut s = vec![Kv::default(); 12];
    for (j, k) in keys.iter().enumerate() {
        let t = c.ck(tag("kn", j as u8, 8));
        let y = shake_in(c, &t, k.iter().chain(lam).map(In::Wire).collect()).1;
        (0..12).for_each(|i| s[i].acc(&y[i]));
    }
    s
}
/// Each level hashes four free children, and two bits name the one that equals the current value.
/// The argument counts the base's binary levels, two to a level here.
fn climb_in(c: &mut Cx, x: &Dv, path: &Path, binary: usize) -> Dv {
    let (mut cur, z) = (x.clone(), Kv::default());
    for l in 0..binary / 2 {
        let level = path.get(3 * l..3 * l + 3).unwrap_or(&[(0, Z); 3]);
        let mut m = children(&val(&cur), level).concat();
        m[4 * (level[0].0 as usize & 3)] ^= shift("path.select.low");
        m[4 * (level[0].0 as usize & 3) + 3] ^= shift("path.select.high");
        let [b0, b1] = [0, 1].map(|i| bit(c, "path.bit", (level[0].0 >> i & 1) as u64 ^ shift("path.bit")));
        let p = c.word(prover::field::kmul(b0.v(), b1.v()) ^ shift("path.product"));
        chk(c, "path.product", |c| c.enforce(b0.f(), b1.f(), p.f()));
        let weight = [c.ck(1).xor(&b0).xor(&b1).xor(&p), b0.xor(&p), b1.xor(&p), p];
        let (w, out) = h_in(c, "nt", m.into_iter().map(In::New).collect());
        let low = |d: &[Kv]| Fv::pack(&d[..3]);
        let high = |d: &[Kv]| Fv::pack(&[d[3].clone(), z.clone(), z.clone()]);
        let parts: [(&'static str, &dyn Fn(&[Kv]) -> Fv); 2] = [("path.select.low", &low), ("path.select.high", &high)];
        for (name, part) in parts {
            let child: Vec<Fv> = w.chunks(4).map(part).collect();
            let terms: Vec<(&Fv, &Fv)> = weight.iter().map(Kv::f).zip(&child).collect();
            chk(c, name, |c| c.dot_is(&terms, &part(&cur)));
        }
        cur = out;
    }
    cur
}
