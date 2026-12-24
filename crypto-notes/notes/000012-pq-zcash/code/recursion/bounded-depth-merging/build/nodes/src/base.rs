//! Hash domains, native hashing, named (deletable) checks and small gadgets.
use prover::circuit::*;
pub use prover::hash::Dg;
use std::cell::RefCell;
pub const Z: Dg = [0; 4];
thread_local!(static OFF: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; static BAD: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) });
pub fn words(b: &[u8]) -> Vec<u64> {
    b.chunks(8)
        .map(|c| {
            let mut x = [0; 8];
            x[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(x)
        })
        .collect()
}
pub fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}
/// Run f with the named checks deleted on this thread.
pub fn without<T>(names: &[&str], f: impl FnOnce() -> T) -> T {
    assert!(prover::HOOKS || names.concat().is_empty(), "hooks are off");
    let old = OFF.replace(names.iter().map(|s| s.to_string()).collect());
    let r = f();
    OFF.set(old);
    r
}
pub fn on(name: &'static str) -> bool {
    OFF.with_borrow(|o| !o.iter().any(|x| x == name))
}
/// Names of the checks that failed since the last call (exact in native mode).
pub fn failed() -> Vec<&'static str> {
    BAD.take()
}
/// Native named check: true if it holds or is deleted.
pub fn need(name: &'static str, ok: bool) -> bool {
    let r = ok || !on(name);
    if !r {
        BAD.with_borrow_mut(|b| {
            if b.len() < 256 {
                b.push(name)
            }
        });
    }
    r
}
/// Named group of circuit constraints.
pub fn chk(c: &mut Cx, name: &'static str, f: impl FnOnce(&mut Cx)) {
    if on(name) {
        let was = c.ok;
        c.ok = true;
        f(c);
        if !c.ok {
            BAD.with_borrow_mut(|b| b.push(name));
        }
        c.ok &= was;
    }
}
pub fn bit(c: &mut Cx, name: &'static str, v: u64) -> Kv {
    let b = c.word(v);
    chk(c, name, |c| c.enforce(b.f(), b.f(), b.f()));
    b
}
pub fn not(c: &Cx, b: &Kv) -> Kv {
    b.xor(&c.ck(1))
}
fn pk3(w: &[Kv]) -> Fv {
    let mut v = w.to_vec();
    v.resize(3, Kv::default());
    Fv::pack(&v)
}
/// g * (x - y) = 0 word by word
pub fn eq_if(c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) {
    let d: Vec<Kv> = x.iter().zip(y).map(|(a, b)| a.xor(b)).collect();
    for ch in d.chunks(3) {
        c.enforce(g.f(), &pk3(ch), &Fv::default());
    }
}
/// if b { y } else { x }
pub fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
    let mut o = vec![];
    for (x, y) in x.chunks(3).zip(y.chunks(3)) {
        let d: Vec<Kv> = x.iter().zip(y).map(|(p, q)| p.xor(q)).collect();
        let m: Vec<Kv> = d.iter().map(|e| c.word(prover::field::kmul(b.v(), e.v()))).collect();
        c.enforce(b.f(), &pk3(&d), &pk3(&m));
        o.extend(m.iter().zip(x).map(|(p, q)| p.xor(q)));
    }
    o
}
pub fn seld(c: &mut Cx, b: &Kv, x: &Dv, y: &Dv) -> Dv {
    let v = sel(c, b, x, y);
    std::array::from_fn(|i| v[i].clone())
}
/// bit [x <= y], one word
pub fn leq(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    let l = c.less(&[y.clone()], &[x.clone()]);
    not(c, &l)
}
pub fn val(d: &Dv) -> Dg {
    std::array::from_fn(|i| d[i].v())
}
/// H_dom: standard keyed BLAKE3 on whole words, key derived from the domain name.
pub fn kdom(dom: &'static str) -> Dg {
    thread_local!(static M: RefCell<std::collections::HashMap<&'static str, Dg>> = RefCell::new(Default::default()));
    M.with_borrow_mut(|m| {
        *m.entry(dom).or_insert_with(|| words(&blake3::derive_key(&format!("pq shielded test{dom}"), b"")).try_into().unwrap())
    })
}
fn lf(i: usize, n: usize) -> u64 {
    let last = (n.max(1) - 1) / 8;
    (if i == last { 8 * (n - 8 * last) } else { 64 }) as u64 | (16 | (i == 0) as u64 | 10 * (i == last) as u64) << 32
}
pub fn keyed(k: &Dg, w: &[u64]) -> Dg {
    if w.len() > 128 {
        return words(blake3::keyed_hash(bytes(k)[..].try_into().unwrap(), &bytes(w)).as_bytes()).try_into().unwrap();
    }
    let mut s = *k;
    for i in 0..(w.len().max(1) + 7) / 8 {
        s = prover::hash::compress(&s, &std::array::from_fn(|j| *w.get(8 * i + j).unwrap_or(&0)), 0, lf(i, w.len()));
    }
    s
}
pub fn prf(k: &Dg, a: u64, b: u64) -> Dg {
    keyed(k, &[a, b])
}
/// fresh or wired message words
pub enum A<'a> {
    N(&'a [u64]),
    W(&'a [Kv]),
}
pub fn ins<'a>(a: &[A<'a>]) -> Vec<In<'a>> {
    let mut v = vec![];
    for x in a {
        match x {
            A::N(w) => v.extend(w.iter().map(|y| In::New(*y))),
            A::W(w) => v.extend(w.iter().map(In::Wire)),
        }
    }
    v
}
/// keyed hash in circuit; returns the message wires and the digest
pub fn keyed_in(c: &mut Cx, k: &Dv, a: &[A]) -> (Vec<Kv>, Dv) {
    let v = ins(a);
    let n = v.len();
    let mut it = v.into_iter();
    let (mut o, mut cv, nc) = (vec![], vec![], n.max(1).div_ceil(128));
    for q in 0..nc {
        let (m, mut s, t) = ((n - 128 * q).min(128), k.clone(), c.ck(q as u64));
        for i in 0..(m.max(1) + 7) / 8 {
            let l = c.ck(lf(i, m) & !(((nc > 1) as u64) << 35));
            let k = s.clone();
            let r = c.compress(
                &t,
                &l,
                &std::array::from_fn(|j| {
                    if j < 4 {
                        In::Wire(&k[j])
                    } else {
                        match it.next() {
                            Some(In::New(x)) => In::New(x),
                            Some(In::Wire(x)) => In::Wire(x),
                            _ => In::Zero,
                        }
                    }
                }),
                None,
            );
            o.extend_from_slice(&r.0[4..]);
            s = r.1;
        }
        cv.push(s);
    }
    o.truncate(n);
    (o, parents_in(c, k, &cv, true))
}
/// BLAKE3's tree over chunk values
pub fn parents_in(c: &mut Cx, k: &Dv, cv: &[Dv], root: bool) -> Dv {
    if cv.len() == 1 {
        return cv[0].clone();
    }
    let h = cv.len().next_power_of_two() / 2;
    let (l, r) = (parents_in(c, k, &cv[..h], false), parents_in(c, k, &cv[h..], false));
    let f = c.ck(64 | (20 | 8 * root as u64) << 32);
    c.compress(&Kv::default(), &f, &std::array::from_fn(|j| In::Wire(&[k, &l, &r][j / 4][j % 4])), None).1
}
pub fn hk_in(c: &mut Cx, dom: &'static str, a: &[A]) -> (Vec<Kv>, Dv) {
    let k = c.cd(&kdom(dom));
    keyed_in(c, &k, a)
}
/// SHAKE256, native only
pub fn shake(tag: &str, x: &[u8], n: usize) -> Vec<u8> {
    use tiny_keccak::{Hasher, Shake};
    let mut h = Shake::v256();
    h.update(&[tag.len() as u8]);
    h.update(tag.as_bytes());
    h.update(x);
    let mut o = vec![0; n];
    h.finalize(&mut o);
    o
}
/// personalised BLAKE2b-256, native only
pub fn b2(pers: &str, x: &[u8]) -> Dg {
    words(blake2b_simd::Params::new().hash_length(32).personal(pers.as_bytes()).hash(x).as_bytes()).try_into().unwrap()
}
/// n bytes: block i = BLAKE2b-512(key, salt = i || n, person = kind || tag) on the joined parts
pub fn bx(kind: u8, tag: &str, key: &[u8], parts: &[&[u8]], n: usize) -> Vec<u8> {
    let mut p = [0u8; 16];
    p[0] = kind;
    p[1..1 + tag.len()].copy_from_slice(tag.as_bytes());
    let mut o: Vec<u8> = (0..n.div_ceil(64) as u64)
        .flat_map(|i| {
            let mut s = blake2b_simd::Params::new().key(key).salt(&bytes(&[i, n as u64])).personal(&p).to_state();
            for x in parts {
                s.update(x);
            }
            *s.finalize().as_array()
        })
        .collect();
    o.truncate(n);
    o
}
#[test]
fn standard() {
    for n in [0usize, 2, 4, 5, 6, 8, 9, 13, 14, 16, 17, 20, 40, 128, 129, 172, 256, 257, 385, 700, 1024] {
        let w: Vec<u64> = (0..n as u64).collect();
        let k = kdom("x");
        assert_eq!(bytes(&keyed(&k, &w)), blake3::keyed_hash(bytes(&k)[..].try_into().unwrap(), &bytes(&w)).as_bytes());
        let mut c = Cx::native();
        assert_eq!(val(&hk_in(&mut c, "x", &[A::N(&w)]).1), keyed(&k, &w));
    }
}
pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
