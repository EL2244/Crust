// Ledger objects (sparse forest, tiles, archive tree X) and the slot circuit.
const fn tw(a: u64, l: u64) -> u64 {
    tweak(1, a, l, 0)
}
const CK: u64 = 1;
const DUM: u64 = 2;
const TAG: u64 = 3 | 1 << 8;
const XD: usize = 13; // TAG carries the schedule id
// For the tests: the number of a cheat to play, and of a check to leave out.
thread_local!(static CHEAT:std::cell::Cell<(u32,u32)>=const{std::cell::Cell::new((0,0))});
fn cheat(n: u32) -> bool {
    CHEAT.get().0 == n
}
macro_rules! must {
    ($n:expr,$e:expr) => {
        if CHEAT.get().1 != $n {
            $e
        }
    };
}
#[derive(Clone)]
struct Tr {
    a: u64,
    lv: Vec<Vec<Dg>>,
    pad: Vec<Dg>,
}
impl Tr {
    fn new(a: u64, d: usize, l: Vec<Dg>, p: Dg) -> Tr {
        let mut t = Tr { a, lv: vec![l], pad: vec![p] };
        for i in 0..d {
            let n = (t.lv[i].len() + 2) / 3;
            let v = (0..n)
                .map(|j| h3(tw(a, i as u64 + 1), &t.g(i, 3 * j), &t.g(i, 3 * j + 1), &t.g(i, 3 * j + 2)))
                .collect();
            let p = t.pad[i];
            t.lv.push(v);
            t.pad.push(h3(tw(a, i as u64 + 1), &p, &p, &p))
        }
        t
    }
    fn g(&self, l: usize, i: usize) -> Dg {
        *self.lv[l].get(i).unwrap_or(&self.pad[l])
    }
    fn root(&self) -> Dg {
        self.g(self.lv.len() - 1, 0)
    }
    fn path(&self, c: &mut Cx, from: usize, mut i: usize, mut cur: Dv) -> Dv {
        for l in from..self.lv.len() - 1 {
            let t = c.ck(tw(self.a, l as u64 + 1));
            let p = i % 3;
            let s: Vec<Dg> = (0..3).filter(|&x| x != p).map(|x| self.g(l, i - p + x)).collect();
            let x = cheat(1) && self.a == 1;
            let (a, b) = (c.bit(p == 1 || x), c.bit(p == 2 || x));
            must!(1, c.enforce(a.f(), b.f(), &Fv::default()));
            cur = if x { c.hw(t.v(), &[&cur[..]; 3].concat()) } else { c.node(&t, &cur, &a, &b, [&s[0], &s[1]]) };
            i /= 3
        }
        cur
    }
}
struct Tile {
    k: Vec<Dg>,
    t: Tr,
}
fn ord(k: &Dg) -> Dg {
    [k[3], k[2], k[1], k[0]]
}
fn tile(y: u64, d: usize, mut k: Vec<Dg>) -> Tile {
    k.push([0; 4]);
    k.sort_by_key(ord);
    k.extend([[!0; 4]; 2]);
    let l = (0..(k.len() - 1) / 2).map(|i| h3(tw(4, 0) | y, &k[2 * i], &k[2 * i + 1], &k[2 * i + 2])).collect();
    let m = [!0; 4];
    Tile { t: Tr::new(5, d, l, h3(tw(4, 0) | y, &m, &m, &m)), k }
}
fn hn(a: u64, w: &[u64]) -> Dg {
    let mut cur = [a, 7, 7, 7];
    for (i, x) in w.chunks(8).enumerate() {
        cur = h(tw(a, i as u64), &cur, &std::array::from_fn(|j| *x.get(j).unwrap_or(&0)))
    }
    cur
}
fn xo(k: &Dg, a: u64, b: u64) -> [u64; 8] {
    block(k, &[a, b, 0, 0, 0, 0, 0, 0], 0)
}
fn tau(mk: &Dg, y: u64) -> Dg {
    if !WIDE {
        return h(0, mk, &[TAG, y, 0, 0, 0, 0, 0, 0]);
    }
    let p = 4 * (y & 1) as usize;
    xo(mk, TAG, y & !1)[p..p + 4].try_into().unwrap()
}
fn ckn(mk: &Dg, c: u64, ctr: u64) -> Dg {
    h(0, mk, &[CK, c, ctr, 0, 0, 0, 0, 0])
}
fn psi(mk: &Dg, salt: u64, s: u64, c: u64) -> Dg {
    h(tw(6, 0), mk, &[salt, salt, salt, salt, s, c, 0, 0])
}
// lw: the leaf words beside the string (kind, public amount, first epoch, and the position as two words)
#[derive(Clone, Copy)]
struct Note {
    id: u64,
    s0: u64,
}
const AK: Dg = [9; 4];
const RHO: Dg = [8; 4]; // RHO: the witness key of dummy entries
fn value() -> u64 {
    if cheat(6) { 1 << 51 } else { 77 }
}
impl Note {
    fn lw(&self) -> [u64; 5] {
        [0, if cheat(7) { 78 } else { 5 }, self.s0, self.id, 9]
    }
    fn keys(&self) -> (Dg, Dg) {
        let (nk, rcm) = ([self.id, 1, 2, 3], [self.id, 4, 5, 6]);
        let q = hn(8, &[nk, AK].concat());
        let cm = hn(9, &[&[value()][..], &rcm, &q].concat());
        let lam = hn(10, &[&cm[..], &self.lw()].concat());
        (lam, hn(11, &[nk, rcm, lam].concat()))
    }
}
fn gate(c: &mut Cx, on: &Kv, a: &[Kv], b: &[Kv]) {
    let z = Fv::default();
    let d: Vec<Kv> = a.iter().zip(b).map(|(x, y)| x.xor(y)).collect();
    if d.len() == 4 {
        c.enforce(on.f(), &Fv::pack(&d), &z)
    }
    c.enforce(on.f(), d[d.len() - 1].f(), &z)
}
fn hc(c: &mut Cx, a: u64, w: &[Kv]) -> Dv {
    let mut cur = c.cd(&[a, 7, 7, 7]);
    for (i, x) in w.chunks(8).enumerate() {
        cur = c.hw(tw(a, i as u64), &[&cur[..], x].concat())
    }
    cur
}
fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Dv {
    let e = [b.xor(&c.ck(1)), b.clone()];
    let p = c.pick(&e, &[&x[..3], &y[..3]]);
    [p[0].clone(), p[1].clone(), p[2].clone(), c.selk(b, &x[3], &y[3])]
}
fn val(d: &[Kv]) -> Dg {
    std::array::from_fn(|i| d[i].v())
}
fn le(c: &mut Cx, on: &Kv, a: &Kv, b: &Kv) {
    let y = c.less(&[b.clone()], &[a.clone()]);
    c.enforce(on.f(), y.f(), &Fv::default())
}
fn add(c: &mut Cx, a: &Kv, n: u64) -> Kv {
    let k = c.ck(n);
    c.alu(a, &k, &Kv::default()).0
}
fn low(c: &mut Cx, a: &Kv, n: u32) {
    let m = c.ck(!0 << n);
    let z = Kv::default();
    let y = c.alu(a, &m, &z).2;
    c.eqk(&y, &z)
}
// gap for key in tile y; returns the path top. lie: forged leaf
fn read(c: &mut Cx, on: &Kv, y: &Kv, key: &Dv, t: &Tile, lie: bool) -> Dv {
    let i = t.k.partition_point(|k| ord(k) < ord(&val(key))).max(1) - 1;
    let i = i + (cheat(2) && t.k[i + 1] == val(key)) as usize;
    let tt = y.xor(&c.ck(tw(4, 0)));
    let (k, lf) = c.h(
        &tt,
        &std::array::from_fn(|x| if lie { if x / 4 > i % 2 { !0 } else { 1 } } else { t.k[i / 2 * 2 + x / 4][x % 4] }),
    );
    let b = c.bit(i % 2 == 1);
    let (p, q) = (sel(c, &b, &k[..4], &k[4..8]), sel(c, &b, &k[4..8], &k[8..]));
    let (u, v) = (c.less(&p, key), c.less(key, &q));
    let one = c.ck(1);
    must!(2, gate(c, on, &[u], &[one.clone()]));
    gate(c, on, &[v], &[one]);
    t.t.path(c, 0, i / 2, lf)
}
// n consecutive tags from y0 (ceil((n+1)/2) XOF calls, or n calls of 32 bytes)
fn tags(c: &mut Cx, mk: &Dv, y0: &Kv, n: usize) -> Vec<Dv> {
    if !WIDE {
        let mut y = y0.clone();
        return (0..n)
            .map(|_| {
                let t = c.ck(TAG);
                let o = c.hw(0, &[&mk[..], &[t, y.clone()]].concat());
                y = add(c, &y, 1);
                o
            })
            .collect();
    }
    let one = c.ck(1);
    let p = c.alu(y0, &one, &Kv::default()).2;
    let mut w = y0.xor(&p);
    let mut o = vec![];
    for _ in 0..n / 2 + 1 {
        let t = c.ck(TAG);
        o.extend(c.xof(0, &[&mk[..], &[t, w.clone()]].concat()));
        w = add(c, &w, 2)
    }
    (0..n).map(|j| sel(c, &p, &o[4 * j..], &o[4 * j + 4..])).collect()
}
struct L {
    u: u64,
    fo: Tr,
    ti: Vec<Tile>,
    x: Tr,
}
impl L {
    fn filed(&self) -> u64 {
        self.u - 3 * cheat(3) as u64
    }
    fn ctx(&self) -> Vec<u64> {
        let mut v = vec![self.u * 4096 + 1024, self.u];
        v.extend(self.fo.root());
        v.extend(self.x.root().map(|x| x ^ cheat(11) as u64));
        for y in self.u - 3..self.u {
            v.extend(self.ti[(y as usize).min(self.ti.len() - 1)].t.root())
        }
        v
    }
}
#[derive(Clone, Copy)]
struct W {
    n: Note,
    real: bool,
    spend: bool,
    pos: usize,
    ck: Option<u64>,
    mint: u64,
    port: Option<(u64, u64)>,
    usep: bool,
    rd: [bool; 3],
    src: [u64; 3],
    lie: bool,
    emit: u64,
}
fn part(c: &mut Cx, l: &L, fill: usize, w: &[W; 2], pubs: &dyn Fn(&Dg) -> Vec<u64>) {
    let (z, one, zf) = (Kv::default(), c.ck(1), Fv::default());
    let r = &mut R(1);
    // filler: `fill` hash calls stand in for the rest of a wallet proof, chiefly its two signature checks. They are not
    // part of a slot's count.
    let ft = Tr::new(1, 1, vec![], r.d());
    let mut th = c.digest(&r.d());
    for i in 0..fill {
        th = if i % 2 == 0 { c.hw(tw(12, 0), &th) } else { ft.path(c, 0, i, th) }
    }
    let cx: Vec<Kv> = l.ctx().iter().map(|&v| c.word(v)).collect();
    let mut st = [&th[..], &cx].concat();
    let mut y = vec![c.word(l.filed() - 3)];
    for i in 0..3 {
        let n = add(c, &y[i], 1);
        y.push(n)
    }
    must!(3, c.eqk(&y[3], &cx[1]));
    let signer = c.digest(&if cheat(5) { RHO } else { AK });
    for (s, w) in w.iter().enumerate() {
        let (real, sp, ckb, po, up) =
            (c.bit(w.real), c.bit(w.spend), c.bit(w.ck.is_some()), c.bit(w.port.is_some()), c.bit(w.usep));
        let nr = real.xor(&one);
        must!(4, c.enforce(sp.f(), nr.f(), &zf));
        c.enforce(po.f(), nr.f(), &zf);
        c.enforce(up.f(), po.xor(&one).f(), &zf);
        let (nk, rcm, ak) = (c.digest(&[w.n.id, 1, 2, 3]), c.digest(&[w.n.id, 4, 5, 6]), c.digest(&AK));
        must!(5, gate(c, &sp, &ak, &signer));
        let v = [c.word(value())];
        let lw: Vec<Kv> = w.n.lw().iter().map(|&x| c.word(x)).collect();
        must!(6, low(c, &v[0], 51));
        low(c, &lw[1], 51);
        must!(7, le(c, &real, &lw[1], &v[0]));
        let q = hc(c, 8, &[&nk[..], &ak].concat());
        let cm = hc(c, 9, &[&v[..], &rcm, &q].concat());
        let lam = hc(c, 10, &[&cm[..], &lw].concat());
        let mk = hc(c, 11, &[&nk[..], &rcm, &lam].concat());
        let (cw, ctr, tc) = (c.word(w.ck.unwrap_or(0)), c.word(1), c.ck(CK));
        must!(8, low(c, &cw, 32));
        let ck = c.hw(0, &[&mk[..], &[tc.clone(), cw.clone(), ctr]].concat());
        let md = c.word(w.mint);
        c.eqk(&md, &z);
        let fr: Vec<Kv> = (0..3).map(|i| c.word(i)).collect();
        let cl = hc(c, 10, &[&ck[..], &[md, z.clone()], &fr].concat());
        let lf = sel(c, &ckb, &lam, &cl);
        let top = l.fo.path(c, 0, w.pos, lf);
        gate(c, &real, &top, &cx[2..6]);
        let z0 = c.selk(&ckb, &lw[2], &cw);
        let (a, b) = w.port.unwrap_or((0, 0));
        let (ps, pc, salt) = (c.word(a), c.word(b), c.digest(&[2; 4]));
        let pv = c.hw(tw(6, 0), &[&mk[..], &salt, &[ps.clone(), pc.clone()]].concat());
        le(c, &po, &ps, &z0);
        let z4 = c.cd(&[0; 4]);
        st.push(po.clone());
        st.extend(sel(c, &po, &z4, &pv));
        let mut zp = c.selk(&up, &z0, &pc);
        let tg = tags(c, &mk, &y[0], 5);
        for i in 0..3 {
            let on = c.bit(w.rd[i]);
            le(c, &on, &y[i], &zp);
            let t = read(c, &on, &y[i], &tg[i], &l.ti[w.src[i] as usize], w.lie);
            gate(c, &on, &t, &cx[10 + 4 * i..14 + 4 * i]);
            zp = c.selk(&on, &zp, &y[i + 1])
        }
        le(c, &sp, &y[3], &zp);
        let t = c.ck(DUM | (s as u64) << 8);
        let rho = c.digest(&RHO);
        let du = c.xof(0, &[&rho[..], &[t, y[3].clone()]].concat());
        for i in 0..2 {
            st.extend(sel(c, &sp, &du[4 * i..], &tg[3 + i]))
        }
        let (cm_, ew, e2) = (real.xor(&sp), c.word(w.emit), c.word(2));
        must!(9, low(c, &ew, 32));
        le(c, &cm_, &ew, &zp);
        let co = c.hw(0, &[&mk[..], &[tc, ew, e2]].concat());
        st.extend(sel(c, &cm_, &z4, &co));
        st.push(c.mulk(&sp, &v[0]))
    }
    let d = hc(c, 2, &st);
    c.publish_or_preimage(&hn(2, &pubs(&val(&th))), &d, [0; 12], &[0; 4])
}
