//! Spend authorization with a signed note commitment list: firmware rules, circuit, proof. Usage: spend SHAPE. Times go
//! to stderr.
use prover::{circuit::*, prove::*, verify::verify};
use std::time::Instant;
use walk::{hash::*, host::*, walk::*};
const IMAX: u64 = 16;
const AMAX: u64 = 1 << 20;
const UW0: Dg = Z;
const T_PK: u64 = tw(T_POL, 3, 0);
const T_CM: u64 = tw(T_POL, 4, 0);
const T_ST: u64 = tw(T_POL, 6, 0);
fn t_ac(i: usize, si: usize, so: usize) -> u64 {
    tw(T_POL, 5, (si << 20 | so << 10 | i) as u64)
}
#[derive(Clone)]
struct Note {
    pk: Dg,
    o: [Dg; 2],
}
impl Note {
    fn cm(&self) -> Dg {
        h3(T_CM, &self.o[0], &self.pk, &self.o[1])
    }
}
#[derive(Clone)]
struct List {
    inp: Vec<Note>,
    out: Vec<Note>,
    fee: Dg,
}
fn ac(th: &Dg, l: &List) -> Dg {
    let mut v: Vec<Dg> = l.inp.iter().chain(&l.out).map(|n| n.cm()).collect();
    v.push(l.fee);
    let mut c = *th;
    for (i, p) in v.chunks(2).enumerate() {
        c = h3(t_ac(i, l.inp.len(), l.out.len()), &c, &p[0], p.get(1).unwrap_or(&Z));
    }
    c
}
#[derive(Clone)]
struct Tx {
    ac: Dg,
    rest: Dg,
}
fn sighash(t: &Tx) -> Dg {
    h3(tw(T_TR, 0, 0), &Z, &t.ac, &t.rest)
}
fn stmt(t: &Tx) -> Dg {
    h3(T_ST, &Z, &sighash(t), &t.ac)
}
/// Firmware: a seed and one parameter set; every call refuses another set.
struct Fw {
    sk: Dg,
    set: Params,
}
#[derive(Clone)]
struct Key {
    i: u64,
    p: Params,
    ak: Desc,
    tok: Dg,
}
impl Fw {
    fn dev(&self, i: u64, p: &Params) -> Option<Device> {
        (i < IMAX && *p == self.set).then(|| Device::new(&self.sk, i, p))
    }
    /// (aux value of address e, upgrade word); the upgrade word is set to a public constant
    fn ext(&self, k: &Key, e: u64) -> (Dg, Dg) {
        let c = [k.i, k.p.word(), k.p.l as u64, 0];
        (kdf(&self.sk, 5, &c, &[e, 0, 0, 0]), UW0)
    }
    fn show(&self, k: &Key, e: u64) -> Option<Dg> {
        let d = self.dev(k.i, &k.p)?;
        if e >= AMAX || !d.owns(&k.ak, &k.tok) {
            return None;
        }
        let (a, f) = self.ext(k, e);
        Some(h3(T_PK, &a, &k.ak, &f))
    }
    /// own: (position among outputs, or out.len() for the fee owner; key; aux index) for everything presented as change
    fn sign(&self, k: &Key, tx: &Tx, th: &Dg, l: &List, own: &[(usize, Key, u64)]) -> Option<(Dg, Vec<Row>)> {
        let d = self.dev(k.i, &k.p)?;
        if ac(th, l) != tx.ac {
            return None;
        }
        for (j, c, e) in own {
            let pk = l.out.get(*j).map_or(l.fee, |n| n.pk);
            if (c.i != k.i && c.i != k.i + 1) || self.show(c, *e)? != pk {
                return None;
            }
        }
        let (mut rows, mut ram) = (vec![Row::default(); k.p.l], vec![[0; 2]; k.p.width()]);
        let r = d.sign(&k.ak, &k.tok, &sighash(tx), &mut ram, |j, w| rows[j] = w)?;
        Some((r, rows))
    }
}
fn walk(c: &mut Cx, l: usize, ty: u64, ak: &Dv, m: &Dv, s: &Sig) {
    let t = c.ck(tw(T_MSG, 0, 0));
    let z = c.ck(0);
    let d = c
        .h(
            &t,
            &std::array::from_fn(|i| {
                if i < 4 {
                    In::New(s.r[i])
                } else if i < 8 {
                    In::Wire(&ak[i - 4])
                } else {
                    In::Wire(&m[i - 8])
                }
            }),
        )
        .1;
    let hi = c.ck(!AMASK);
    let top = c.alu(&ak[3], &hi, &z).2;
    let gm = top.xor(&c.ck(ty << 44));
    let f = c.ck(15 << 44);
    let e = c.alu(&gm, &f, &z).2;
    c.eqk(&e, &z);
    let e = c.alu(&gm, &d[3], &z).2;
    c.eqk(&e, &z);
    assert!(l <= 97);
    let mut b = vec![];
    let n = 2 * (l - 1);
    for w in 0..(n + 63) / 64 {
        let k = (n - 64 * w).min(64) as u32;
        let x = if k == 64 {
            d[w].clone()
        } else {
            let mk = c.ck((1 << k) - 1);
            c.alu(&d[w], &mk, &z).2
        };
        b.extend(c.bits(&x, 0, k));
    }
    let mut cur: Option<Dv> = None;
    for j in (0..l).rev() {
        let mut raw = Kv::default();
        for k in 0..2 * j.min(HMAX) {
            raw.acc_bit(&b[k], 1 << (20 + k));
        }
        for k in 0..j.min(WMAX) {
            for o in 0..2 {
                raw.acc_bit(&b[2 * (j - k - 1) + o], 1 << (2 * k + o));
            }
        }
        let t = c.alu(&raw, &ak[3], &z).2.xor(&c.ck(tw(T_NODE, j as u64, 0)));
        let r = &s.rows[j];
        cur = Some(match &cur {
            None => {
                c.h(
                    &t,
                    &std::array::from_fn(|i| {
                        if i < 3 {
                            In::New(r.x[i])
                        } else if i == 3 {
                            In::Wire(&ak[2])
                        } else {
                            In::New(r.b[i - 4])
                        }
                    }),
                )
                .1
            }
            Some(y) => {
                c.node4(
                    &t,
                    [In::New(r.x[0]), In::New(r.x[1]), In::New(r.x[2]), In::Wire(&ak[2])],
                    &[y[0].clone(), y[1].clone()],
                    &b[2 * j],
                    &b[2 * j + 1],
                    &r.b,
                )
                .1
            }
        });
    }
    let y = cur.unwrap();
    c.eqk(&y[0], &ak[0]);
    c.eqk(&y[1], &ak[1]);
}
#[derive(Clone)]
struct Wit {
    ak: Desc,
    sig: Sig,
    m: Dg,
    th: Dg,
    l: List,
    aux: Vec<Dg>,
    uw: Dg,
}
fn rel(c: &mut Cx, w: &Wit) {
    let (ak, m, uw, z) = (c.digest(&w.ak), c.digest(&w.m), c.digest(&w.uw), c.cd(&Z));
    walk(c, 96, TY_DIRECT, &ak, &m, &w.sig);
    let mut v = vec![];
    for (i, n) in w.l.inp.iter().chain(&w.l.out).enumerate() {
        let pk = if i < w.l.inp.len() {
            let a = c.digest(&w.aux[i]);
            c.hw(T_PK, &[&a[..], &ak[..], &uw[..]].concat())
        } else {
            c.digest(&n.pk)
        };
        let (a, b) = (c.digest(&n.o[0]), c.digest(&n.o[1]));
        v.push(c.hw(T_CM, &[&a[..], &pk[..], &b[..]].concat()));
    }
    v.push(c.digest(&w.l.fee));
    let mut x = c.digest(&w.th);
    for (i, p) in v.chunks(2).enumerate() {
        x = c.hw(t_ac(i, w.l.inp.len(), w.l.out.len()), &[&x[..], &p[0][..], &p.get(1).unwrap_or(&z)[..]].concat());
    }
    let st = c.hw(T_ST, &[&z[..], &m[..], &x[..]].concat());
    c.publish(&st);
}
fn par(h: usize, w: usize, g: usize) -> Params {
    Params { l: 96, h, w, g, ty: TY_DIRECT }
}
fn key(f: &Fw, i: u64, p: &Params) -> (Key, Cache) {
    let w = Wallet::new(&f.sk, i, p, false);
    (Key { i, p: *p, ak: w.ak, tok: w.token }, w.cache)
}
fn spend(f: &Fw, k: &Key, ca: &Cache, r: &mut Rng) -> (Tx, Wit, u64) {
    let mut n = |pk| Note { pk, o: [r.dg(), r.dg()] };
    let s = |e| f.show(k, e).unwrap();
    let l = List { inp: vec![n(s(0)), n(s(1))], out: vec![n([9; 4]), n(s(2))], fee: s(3) };
    let th = r.dg();
    let tx = Tx { ac: ac(&th, &l), rest: r.dg() };
    let (o, cnt) = count(|| f.sign(k, &tx, &th, &l, &[(1, k.clone(), 2), (2, k.clone(), 3)]));
    let (rr, mut rows) = o.unwrap();
    let m = sighash(&tx);
    ca.fill_top(&digest(&rr, &k.ak, &m), &mut rows);
    (
        tx,
        Wit {
            ak: k.ak,
            sig: Sig { r: rr, rows },
            m,
            th,
            l,
            aux: vec![f.ext(k, 0).0, f.ext(k, 1).0],
            uw: f.ext(k, 0).1,
        },
        cnt,
    )
}
fn main() {
    let a = std::env::args().nth(1).unwrap();
    let sh = Shape::parse(&a);
    println!("shape {a} bits {:.2} calls {}", sh.bits(), sh.cap() - sh.zb() - 1);
    let mut r = Rng::new(1);
    let f = Fw { sk: r.dg(), set: par(4, 4, 12) };
    let t = Instant::now();
    let ((k, ca), n) = count(|| key(&f, 0, &f.set));
    let tk = t.elapsed().as_secs_f64();
    println!("keygen with host's selector pass {n}");
    let (t, mut tot) = (Instant::now(), 0);
    for _ in 0..400 {
        tot += spend(&f, &k, &ca, &mut r).2;
    }
    let ts = t.elapsed().as_secs_f64() / 0.4;
    println!("device compressions per 2-in 2-out signing call, mean of 400: {}", tot / 400);
    let (tx, w0, _) = spend(&f, &k, &ca, &mut r);
    let t = Instant::now();
    assert!((0..10000).all(|_| w0.sig.check(96, TY_DIRECT, std::hint::black_box(&w0.ak), &w0.m)));
    eprintln!("keygen {tk:.2} s, signing call {ts:.2} ms, native verify {:.1} us", t.elapsed().as_secs_f64() * 100.);
    let mut c = Cx::new(Mode::Setup, &sh);
    let (ak, m) = (c.digest(&w0.ak), c.digest(&w0.m));
    walk(&mut c, 96, TY_DIRECT, &ak, &m, &w0.sig);
    println!("verifier only {:?} ok {}", c.n, c.ok);
    let mut c = Cx::new(Mode::Setup, &sh);
    rel(&mut c, &w0);
    println!("relation {:?} ok {}", c.n, c.ok);
    let ci = c.finish().1.unwrap();
    let run = |tx: &Tx, w: &Wit, s: u64| {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, &sh);
        rel(&mut c, w);
        let x = c.finish().0;
        let p = prove(&ci, &ci.vk, x, &[s, 2, 3, 4], false)?;
        let tp = t.elapsed().as_secs_f64();
        let s = stmt(tx);
        let t = Instant::now();
        let (ok, n) = verify(&ci, &[1, s[0], s[1], s[2], s[3], 0, 0, 0], &p);
        Some((ok, tp * 1e3, t.elapsed().as_secs_f64() * 1e3, p.len() * 8, n.hash))
    };
    let (mut sum, mut mn, mut mv, mut mx, mut vh) = (0., 1e9f64, 1e9f64, 0, 0);
    for i in 0..21 {
        let (tx, w, _) = spend(&f, &k, &ca, &mut r);
        let o = run(&tx, &w, i).unwrap();
        assert!(o.0);
        if i > 0 {
            sum += o.1 / 20.;
        }
        mn = mn.min(o.1);
        mv = mv.min(o.2);
        mx = mx.max(o.3);
        vh = o.4;
    }
    eprintln!("prove mean {sum:.0} min {mn:.0} ms, verify min {mv:.1} ms");
    println!("(4,4,12): verifier calls {vh}, longest of 21 proofs {mx} bytes");
    for (h, w, g) in [(0, 1, 0), (2, 3, 4), (1, 6, 16)] {
        let f = Fw { sk: r.dg(), set: par(h, w, g) };
        let (k, ca) = key(&f, 1, &f.set);
        let (tx, x, _) = spend(&f, &k, &ca, &mut r);
        println!("same circuit ({h},{w},{g}) ok {}", run(&tx, &x, 50).unwrap().0);
    }
    let mut bad = 0;
    for i in 0..12 {
        let mut x = w0.clone();
        match i {
            0 => x.l.inp[0].o[0][0] ^= 1,
            1 => x.aux[1] = f.ext(&k, 7).0,
            2 => x.l.out[0].pk[0] ^= 1,
            3 => x.l.out[1].o[1][0] ^= 1,
            4 => x.l.fee[0] ^= 1,
            5 => x.l.out.swap(0, 1),
            6 => x.uw[0] ^= 1,
            7 => x.m[0] ^= 1,
            8 => x.sig.r[3] ^= 1,
            9 => x.sig.rows[40].x[2] ^= 1,
            10 => x.sig.rows[95].b[7] ^= 1,
            _ => x.ak[3] ^= 1 << 45,
        }
        bad += !run(&tx, &x, 60).map_or(false, |o| o.0) as usize;
    }
    println!("altered witnesses rejected {bad}/12");
    let mut x = w0.clone();
    x.l.inp[0].o[0][0] ^= 1;
    let t2 = Tx { ac: ac(&x.th, &x.l), rest: tx.rest };
    let a = run(&t2, &x, 61).map_or(false, |o| o.0);
    x.m = sighash(&t2);
    let b = run(&t2, &x, 62).map_or(false, |o| o.0);
    println!("other note with a recomputed commitment accepted: {a} {b}");
    let mut agree = 0;
    for _ in 0..3000 {
        let (mut s, mut ak) = (w0.sig.clone(), w0.ak);
        let (j, w, b) = (r.below(96) as usize, r.below(16) as usize, 1 << r.below(64));
        if w < 3 {
            s.rows[j].x[w] ^= b
        } else if w < 11 {
            s.rows[j].b[w - 3] ^= b
        } else if w < 15 {
            ak[w - 11] ^= b
        }
        let mut c = Cx::native();
        let (a, m) = (c.digest(&ak), c.digest(&w0.m));
        walk(&mut c, 96, TY_DIRECT, &a, &m, &s);
        agree += (c.ok == s.check(96, TY_DIRECT, &ak, &w0.m)) as usize;
    }
    println!("gadget agrees with native verifier {agree}/3000");
    let f = Fw { sk: r.dg(), set: par(1, 2, 2) };
    let kk = |i| key(&f, i, &f.set).0;
    let (k0, k1, k2, other, far) = (kk(0), kk(1), kk(2), key(&f, 0, &par(0, 2, 2)).0, kk(IMAX));
    let t = |s: &Key, c: &Key, e: u64| {
        let (a, g) = f.ext(c, e);
        let l = List { inp: vec![], out: vec![], fee: h3(T_PK, &a, &c.ak, &g) };
        f.sign(s, &Tx { ac: ac(&Z, &l), rest: Z }, &Z, &l, &[(0, c.clone(), e)]).is_some()
    };
    let yes = [t(&k0, &k0, 0), t(&k0, &k1, 5)];
    let no = [
        t(&k0, &k2, 0),
        t(&k0, &other, 0),
        t(&other, &k0, 0),
        t(&k0, &far, 0),
        t(&far, &far, 0),
        t(&k0, &k0, AMAX),
        f.show(&far, 0).is_some(),
        f.show(&other, 0).is_some(),
        f.sign(&k0, &Tx { ac: Z, rest: Z }, &Z, &w0.l, &[]).is_some(),
    ];
    println!("firmware rules: allowed {yes:?} refused {no:?}");
    assert!(yes.iter().all(|x| *x) && no.iter().all(|x| !*x));
}
