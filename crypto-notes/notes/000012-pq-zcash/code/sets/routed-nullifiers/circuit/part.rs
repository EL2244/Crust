//! The relation of a part (section 2.6) as a circuit. Authorization is left out; filler calls can stand in for it.
use crate::ledger::*;
use prover::{circuit::*, field::kinv};
#[derive(Clone, Default)]
pub struct Look {
    pub on: bool,
    pub second: bool,
    pub gap: Gap,
}
/// src: 0 birth, 1 tree, 2 previous slot, 3 port; 4 to 6 are cheats, as is a digit or gap of 3
#[derive(Clone, Default)]
pub struct Slot {
    pub real: bool,
    pub spend: bool,
    pub n: Note,
    pub src: usize,
    pub s: u64,
    pub ctr: u64,
    pub ckpos: u64,
    pub cketa: Dg,
    pub inc: Path,
    pub recs: Vec<Rec>,
    pub list: Path,
    pub eras: [u64; 2],
    pub look: Vec<Look>,
    pub s2: u64,
    pub ctr2: u64,
    pub rho: Dg,
}
#[derive(Clone, Default)]
pub struct Out {
    pub is_ck: bool,
    pub rcm: Dg,
    pub pk: Dg,
    pub val: u64,
}
/// x: note root, cover root, e, target, sd, entry tweaks, fee, imported port, input digest (30 words), 10 words a slot,
/// 5 an output
#[derive(Clone, Default)]
pub struct Part {
    pub x: Vec<u64>,
    pub slots: Vec<Slot>,
    pub outs: Vec<Out>,
    pub zeta: Dg,
}
#[derive(Clone, Copy)]
pub struct Dims {
    pub note: usize,
    pub tile: usize,
    pub fill: usize,
}
thread_local!(/** for the tests: the number of a check to leave out */ pub static SKIP: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });
macro_rules! must {
    ($n:expr, $e:expr) => {
        if SKIP.get() != $n {
            $e
        }
    };
}
fn pk3(w: &[Kv]) -> Fv {
    let mut v = w.to_vec();
    v.resize(3, Kv::default());
    Fv::pack(&v)
}
fn never(c: &mut Cx, g: &Kv, x: &Kv) {
    c.enforce(g.f(), x.f(), &Fv::default())
}
fn eq_if(c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) {
    let d: Vec<Kv> = x.iter().zip(y).map(|(a, b)| a.xor(b)).collect();
    for p in d.chunks(3) {
        c.enforce(g.f(), &pk3(p), &Fv::default())
    }
}
/// sum of e[i] x[i] for bits e, word by word
fn pick(c: &mut Cx, e: &[Kv], x: &[&[Kv]]) -> Vec<Kv> {
    let o: Vec<Kv> =
        (0..x[0].len()).map(|j| c.word(e.iter().zip(x).fold(0, |s, (e, x)| s ^ e.v() * x[j].v()))).collect();
    for j in (0..o.len()).step_by(3) {
        let r = j..o.len().min(j + 3);
        let p: Vec<Fv> = x.iter().map(|x| pk3(&x[r.clone()])).collect();
        c.dot_eq(&e.iter().map(|e| e.f()).zip(&p).collect::<Vec<_>>(), &pk3(&o[r]))
    }
    o
}
fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
    let e = [b.xor(&c.ck(1)), b.clone()];
    pick(c, &e, &[x, y])
}
fn and(c: &mut Cx, x: &Kv, m: &Kv) -> Kv {
    c.alu(x, m, &Kv::default()).2
}
fn andc(c: &mut Cx, x: &Kv, m: u64) -> Kv {
    let m = c.ck(m);
    and(c, x, &m)
}
fn below(c: &mut Cx, x: &Kv, bits: u32) {
    let y = andc(c, x, !0 << bits);
    c.eqk(&y, &Kv::default())
}
fn le_if(c: &mut Cx, g: &Kv, a: &Kv, b: &Kv) {
    let l = c.less(&[b.clone()], &[a.clone()]);
    never(c, g, &l)
}
fn add(c: &mut Cx, a: &Kv, b: &Kv) -> Kv {
    c.alu(a, b, &Kv::default()).0
}
fn sub(c: &mut Cx, a: &Kv, b: &Kv) -> Kv {
    let (f, o) = (c.ck(!0), c.ck(1));
    c.alu(a, &b.xor(&f), &o).0
}
fn hv(c: &mut Cx, t: &Kv, w: &[Kv]) -> Dv {
    c.h(t, &std::array::from_fn(|i| w.get(i).map_or(In::Zero, In::Wire))).1
}
/// a call on wired words followed by fresh ones; returns all 12 input words
fn hn(c: &mut Cx, t: u64, w: &[Kv], n: &[u64]) -> ([Kv; 12], Dv) {
    let t = c.ck(t);
    c.h(
        &t,
        &std::array::from_fn(|i| {
            if i < w.len() { In::Wire(&w[i]) } else { n.get(i - w.len()).map_or(In::Zero, |&v| In::New(v)) }
        }),
    )
}
/// the values of a path at levels 0 to d
fn climb(c: &mut Cx, dom: u64, x: &[Kv], p: &Path, d: usize) -> Vec<Dv> {
    let mut o: Vec<Dv> = vec![std::array::from_fn(|i| x[i].clone())];
    for l in 0..d {
        let (i, s) = p.get(l).cloned().unwrap_or_default();
        let (a, b, t) = (c.bit(i & 1 == 1), c.bit(i & 2 == 2), c.ck(tw(dom, l as u64 + 1)));
        must!(1, never(c, &a, &b));
        let y = if i < 3 {
            c.node(&t, &o[l], &a, &b, [&s[0], &s[1]])
        } else {
            let (lf, e) = (c.ck(prover::hash::LF), c.ck(3).xor(&a.scale(15)).xor(&b.scale(51)));
            c.compress(&t, &lf, &std::array::from_fn(|j| In::New(o[l][j % 4].v())), Some((&o[l], e))).1
        };
        o.push(y)
    }
    o
}
/// rule 3 at one position; returns the new pointer
fn lookup(c: &mut Cx, d: usize, mk: &Dv, ids: &[Vec<Kv>; 2], r: &[Kv], w: &Look, z: &Kv) -> Kv {
    let (on, second, one) = (c.bit(w.on), c.bit(w.second), c.ck(1));
    let (j, hi) = (andc(c, &r[7], (1 << 20) - 1), andc(c, &r[7], !0 << 48));
    let lev = c.bits(&r[7].xor(&j).xor(&hi), 20, 21 + d as u32);
    let slot = c.bits(&hi, 48, 53);
    let lin = |f: &dyn Fn(u32) -> u64| slot.iter().zip(ELL).fold(Kv::default(), |s, (b, l)| s.xor(&b.scale(f(l)))); // a constant chosen by the label length
    let (m, up, down) =
        (lin(&|l| (1 << l) - 1), lin(&|l| if l == 0 { 0 } else { 1 << (64 - l) }), lin(&|l| kinv(1 << l)));
    let o = hv(c, &r[4], mk);
    let id = sel(c, &second, &ids[0], &ids[1]);
    let inner = c.mulk(&on, &slot[4].xor(&one));
    let t = j.xor(&c.ck(tw(ID, 0)));
    must!(2, never(c, &inner, &id[3].xor(&t)));
    let p = sel(c, &slot[4], &id[..3], &o[..3]);
    let mut carry = and(c, &o[0], &m);
    let mut k = vec![];
    for x in &p {
        let lo = and(c, x, &m);
        let (a, b) = (c.mulk(&carry, &up), c.mulk(&x.xor(&lo), &down));
        k.push(a.xor(&b));
        carry = lo
    }
    k[2] = andc(c, &k[2], !255);
    let (u, lf) = hn(c, tw(TL, 0), &[], &w.gap.keys);
    let (a, b) = (c.bit(w.gap.g & 1 == 1), c.bit(w.gap.g & 2 == 2));
    must!(3, never(c, &a, &b));
    let e = [a.xor(&b).xor(&one), a, b];
    let g = pick(c, &e, &[&u[..6], &u[3..9], &u[6..]]);
    let le = |v: &[Kv]| v.iter().rev().cloned().collect::<Vec<_>>();
    let (l1, l2) = (c.less(&le(&g[..3]), &le(&k)), c.less(&le(&k), &le(&g[3..])));
    must!(4, never(c, &on, &l1.xor(&one)));
    must!(5, never(c, &on, &l2.xor(&one)));
    let lv = climb(c, TILE, &lf, &w.gap.path, d); // the value at the record's depth is the root
    for q in [0..3, 3..4] {
        let v: Vec<Fv> = lv.iter().map(|y| pk3(&y[q.clone()])).collect();
        let s = c.dot(lev.iter().map(|b| b.f()).zip(&v), &pk3(&r[q]));
        must!(6, c.enforce(on.f(), &s, &Fv::default()))
    }
    let al = andc(c, &r[5], 0xffff_ffff);
    let be = r[5].xor(&al).scale(kinv(1 << 32));
    must!(7, le_if(c, &on, &al, z));
    let l = c.less(&[z.clone()], &[be.clone()]);
    let g = c.mulk(&on, &l);
    c.selk(&g, z, &be)
}
struct Done {
    ckpt: Kv,
    ck: Dv,
    val: Kv,
    om: Vec<Kv>,
}
fn slot(c: &mut Cx, d: Dims, x: &[Kv], en: &[Kv], w: &Slot, prev: Option<&Done>) -> Done {
    let (one, n) = (c.ck(1), &w.n);
    let (real, spend) = (c.bit(w.real), c.bit(w.spend));
    must!(8, never(c, &spend, &real.xor(&one)));
    let ckpt = real.xor(&spend);
    // rule 1
    let (k, pk) = hn(c, tw(PK, 0), &[], &[n.nk, n.ak].concat());
    let (rcm, val) = (c.digest(&n.rcm), c.word(n.val));
    let cm = c.hw(tw(CM, 0), &[&rcm[..], &pk, &[val.clone()]].concat());
    let (f, lam) = hn(c, tw(LEAF, 0), &cm, &[&[n.mu, n.amt, n.pos][..], &n.eta].concat());
    let mk = c.hw(tw(MK, 0), &[&k[..4], &rcm, &lam].concat());
    // rule 2: exactly one source in a real slot
    let b: Vec<Kv> =
        (0..3).map(|i| c.bit((w.real || w.src == 6) && [0, 1, 2, 4, 3, 5, 1][w.src] >> i & 1 == 1)).collect();
    must!(9, never(c, &b[0], &b[1]));
    must!(10, never(c, &b[0].xor(&b[1]), &b[2]));
    let any = b[0].xor(&b[1]).xor(&b[2]);
    must!(11, never(c, &any, &real.xor(&one)));
    let (s, ctr) = (c.word(w.s), c.word(w.ctr));
    must!(12, below(c, &s, 32));
    let t = s.xor(&c.ck(tw(CK, 0)));
    let cin = hv(c, &t, &[&mk[..], &[ctr]].concat());
    let cl =
        hn(c, tw(LEAF, 0), &[&cin[..], &[Kv::default(), Kv::default()]].concat(), &[&[w.ckpos][..], &w.cketa].concat())
            .1;
    let lf = sel(c, &b[0], &lam, &cl);
    let top = climb(c, NOTE, &lf, &w.inc, d.note).pop().unwrap();
    must!(13, eq_if(c, &real.xor(&b[1]).xor(&b[2]), &top, &x[..4]));
    match prev {
        Some(p) => {
            must!(14, never(c, &b[1], &p.ckpt.xor(&one)));
            must!(15, eq_if(c, &b[1], &cin, &p.ck))
        }
        None => must!(16, c.eqk(&b[1], &Kv::default())),
    }
    must!(17, eq_if(c, &b[2], &cin, &x[22..26]));
    let s0 = andc(c, &f[6], !0 << (32 + LOG_L)).scale(kinv(1 << (32 + LOG_L)));
    let mut z = c.selk(&any, &s0, &s);
    // rule 3
    let (mut y, mut recs) = (c.cd(&Z), vec![]);
    for i in 0..K {
        let (r, o) = hn(c, tw(COV, i as u64 + 1), &y, w.recs.get(i).unwrap_or(&NULL));
        recs.push(r);
        y = o
    }
    let top = climb(c, LIST, &y, &w.list, DLIST).pop().unwrap();
    must!(18, eq_if(c, &real, &top, &x[4..8]));
    let ids = w.eras.map(|j| {
        let t = c.word(tw(ID, j));
        let o = hv(c, &t, &mk);
        vec![o[0].clone(), o[1].clone(), o[2].clone(), t]
    });
    for i in 0..K {
        z = lookup(c, d.tile, &mk, &ids, &recs[i][4..], w.look.get(i).unwrap_or(&Look::default()), &z)
    }
    // rule 4
    must!(19, le_if(c, &spend, &x[9], &z));
    let (s2, ctr2) = (c.word(w.s2), c.word(w.ctr2));
    must!(20, below(c, &s2, 32));
    must!(21, le_if(c, &ckpt, &s2, &z));
    let t = s2.xor(&c.ck(tw(CK, 0)));
    let ck = hv(c, &t, &[&mk[..], &[ctr2]].concat());
    let dk = hn(c, tw(DUM, 0), &[], &w.rho).1;
    let pm = sel(c, &spend, &dk, &mk);
    let id = hv(c, &x[14], &pm);
    for i in 0..4 {
        must!(22, c.eqk(&id[i], &en[i]))
    }
    let r: Vec<Kv> = (0..4)
        .map(|i| {
            let o = hv(c, &x[15 + i], &pm);
            andc(c, &o[0], (1 << ELL[i]) - 1)
        })
        .collect();
    must!(23, c.eqk(&r[3].xor(&r[0].scale(1 << 35)), &en[4]));
    must!(24, c.eqk(&r[2].xor(&r[1].scale(1 << 33)), &en[5]));
    let br = hv(c, &x[19], &pm);
    for q in [0..3, 3..4] {
        must!(25, c.enforce(x[20].f(), &pk3(&br[q.clone()]), &pk3(&en[6..][q])))
    }
    must!(26, c.enforce(f[4].f(), f[4].f(), f[4].f()));
    must!(27, below(c, &val, 51));
    must!(28, below(c, &f[5], 51));
    let proved = c.mulk(&spend, &f[4].xor(&one));
    must!(29, le_if(c, &proved, &f[5], &val));
    let net = sub(c, &val, &f[5]);
    let v = c.selk(&f[4], &net, &f[5]);
    let e = c.cd(&empty());
    Done { val: c.mulk(&spend, &v), om: sel(c, &spend, &e, &lam), ckpt, ck }
}
/// A last part: it imports a port and exports none. Output i may carry the checkpoint of slot i.
pub fn part(c: &mut Cx, d: Dims, w: &Part) {
    let (m, one) = (w.slots.len(), c.ck(1));
    let (mut st, mut x) = (c.cd(&[w.x.len() as u64, 0, 0, 0]), vec![]);
    for (i, p) in w.x.chunks(8).enumerate() {
        let (a, o) = hn(c, tw(STMT, i as u64), &st, p);
        x.extend_from_slice(&a[4..4 + p.len()]);
        st = o
    }
    let mut done: Vec<Done> = vec![];
    for (i, s) in w.slots.iter().enumerate() {
        let o = slot(c, d, &x, &x[30 + 10 * i..], s, done.last());
        done.push(o)
    }
    let (mut vin, mut vout) = (Kv::default(), x[21].clone());
    must!(30, below(c, &vout, 51));
    for o in &done {
        vin = add(c, &vin, &o.val)
    }
    for (i, o) in w.outs.iter().enumerate() {
        let y = &x[30 + 10 * m + 5 * i..];
        let (a, mut s) = hn(c, tw(CM, 0), &[], &[&o.rcm[..], &o.pk, &[o.val]].concat());
        must!(31, below(c, &a[8], 51));
        must!(32, le_if(c, &one, &y[4], &a[8]));
        if let Some(p) = done.get(i) {
            let b = c.bit(o.is_ck);
            must!(33, never(c, &b, &p.ckpt.xor(&one)));
            must!(34, never(c, &b, &a[8]));
            let v = sel(c, &b, &s, &p.ck);
            s = std::array::from_fn(|j| v[j].clone())
        }
        for j in 0..4 {
            must!(35, c.eqk(&s[j], &y[j]))
        }
        vout = add(c, &vout, &a[8])
    }
    must!(36, c.eqk(&vin, &vout));
    let e = c.cd(&empty()).to_vec();
    let om = |j: usize| done.get(j - 1).map_or(&e, |o| &o.om);
    let mp = m.div_ceil(2).max(1);
    let mut y = om(1).clone();
    for i in 1..mp {
        y = c.hw(tw(CH, i as u64), &[&y[..], om(2 * i), om(2 * i + 1)].concat()).to_vec()
    }
    let zeta = c.digest(&w.zeta);
    let pin = c.hw(tw(PIN, m as u64), &[&zeta[..], &y, om(2 * mp)].concat());
    for j in 0..4 {
        must!(37, c.eqk(&pin[j], &x[26 + j]))
    }
    // filler: a chain from sd, half of it path steps
    let mut t: Vec<Kv> = x[10..14].to_vec();
    for i in 0..d.fill {
        t = if i % 2 == 0 {
            c.hw(tw(FILL, 0), &t).to_vec()
        } else {
            climb(c, FILL, &t, &vec![(i % 3, [Z; 2])], 1).pop().unwrap().to_vec()
        }
    }
    c.publish_or_preimage(&chain(&w.x), &st, [0; 12], &[0; 4])
}
