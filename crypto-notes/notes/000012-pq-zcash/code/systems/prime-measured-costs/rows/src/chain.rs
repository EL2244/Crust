//! A toy chain driven through the step relations. env QUICK=1 runs NEG without comparing matrices; PROVE=1 proves every step and times it (MATRICES=dir reads the circuit files);
//! NEG=1 false statements and edited witnesses, on relations and matrices (FORGE=1: only those of forge.rs); SHAPES=1 payments of 4, 8, 12 actions in any split;
//! BIG=n a bundle of n outputs (SPEND, OUT, GRP below; CELL=1 by cells, ALLGA=1 large sums from 33 words, SMALL=1 small steps only, LONG=1 long walks, ONLY=1 stop after it);
//! PAY=1 step counts of payments by age (UNFOLD=1 wallets keep w = feemax; SERVE=1 service flows); WT=n wide steps over n payments (LONGL=1 lists to 8,190 words); WAL=1 a wallet of 4,095 actions;
//! SIZES=1 hash calls, products, dot rows and adders of each relation; COLD=n notes n epochs old; SEAM=0 skips the seams; SEED, WORDS
use crate::registry::{encode, Object as Obj};
use crate::{
    auth::*,
    circuits::*,
    gadgets::*,
    history::*,
    large::{Bw, Kw},
    matrix::Mat,
    small::*,
    step::{Cfg, Wit},
    wide::*,
};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    time::Instant,
};
/** root, header, depth */
#[derive(Clone)]
struct O {
    root: Dg,
    h: Hd,
    d: usize,
    p: Option<Arc<Obj>>,
}
/** steps since the last report, with their times if a prover runs */
#[derive(Default)]
struct Steps(Cell<usize>, RefCell<Vec<(String, f64)>>);
/** the most memory that the process has held, in GiB */
fn peak() -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .map_or(0., |l| l.trim().trim_end_matches(" kB").parse::<f64>().unwrap() / 1048576.)
}
impl Steps {
    fn get(&self) -> usize {
        self.0.get()
    }
    fn take(&self) -> usize {
        let t = self.1.take();
        if !t.is_empty() {
            println!(
                "# {:.2} s, peak {:.2} GiB: {}",
                t.iter().map(|x| x.1).sum::<f64>(),
                peak(),
                t.iter().map(|x| format!("{} {:.3}", x.0, x.1)).collect::<Vec<_>>().join(", ")
            )
        }
        self.0.take()
    }
}
fn rows(g: &Cfg, n: &str, k: &[Dg], w: &Wit) -> Option<Dg> {
    let mut c = Cx::native();
    let k: Vec<Dv> = k.iter().map(|x| c.cd(x)).collect();
    let (d, t) = watch(None, || (g.get(n).app)(&mut c, &k, w));
    if c.ok {
        CAUGHT.with_borrow_mut(|s| s.extend(t.alone()))
    }
    (c.ok && t.failed.is_empty()).then(|| val(&d))
}
thread_local!(/** the places that alone refuse some witness */ static CAUGHT: RefCell<BTreeSet<Place>> = Default::default());
/// A prover that lies at one place, and mends the list that the step puts out. It flips a bit of a value in an honest step and so reaches another root,
/// or it keeps the honest values after an edit that the step refuses. A place counts if it alone refuses such a run.
fn lies(g: &Cfg, id: &str, k: &[Dg], w: &Wit, root: Dg) {
    thread_local!(static TRIED: RefCell<BTreeMap<String, usize>> = Default::default());
    let any: &dyn std::any::Any = w;
    let form = match (any.downcast_ref::<Wt>(), any.downcast_ref::<Rl>(), any.downcast_ref::<Bw>()) {
        (Some(w), ..) => format!("{}", w.k),
        (_, Some(w), _) => format!("{:?}", (w.md, w.lift, w.inp)),
        (.., Some(w)) => format!("{:?}", (w.m, w.b)),
        _ => format!("{}", k.first() == Some(&Z)),
    };
    if TRIED.with_borrow_mut(|t| {
        let n = t.entry(format!("{id} {form}")).or_default();
        *n += 1;
        *n > 2
    }) {
        return;
    }
    fn go<W: Ed>(g: &Cfg, id: &str, k: &[Dg], w: &Wit, root: Dg) {
        let Some(w) = (w as &dyn std::any::Any).downcast_ref::<W>() else { return };
        let once = |k: &[Dg], w: &W, lie| {
            let mut c = Cx::native();
            let k: Vec<Dv> = k.iter().map(|x| c.cd(x)).collect();
            let (d, t) = watch(lie, || (g.get(id).app)(&mut c, &k, w));
            (c.ok.then(|| val(&d)), t)
        };
        let run = |k: &[Dg], w: &W, p: Place, lie: Lie| {
            let (mut v, y) = (w.clone(), once(k, w, Some((p, lie.clone()))).1.net);
            v.relist(y);
            once(k, &v, Some((p, lie)))
        };
        let (open, honest) = (|p: Place| CAUGHT.with_borrow(|s| !s.contains(p)), once(k, w, None).1.values);
        let note = |t: Watch| CAUGHT.with_borrow_mut(|s| s.extend(t.alone()));
        for (p, v) in &honest {
            for j in some(v.len()).filter(|_| open(p)) {
                let (d, t) = run(k, w, p, Lie::Flip(j));
                if d.is_some_and(|d| d != root) {
                    note(t)
                }
            }
        }
        let heads = w.clone().heads().len();
        for i in 0..24 * heads + w.clone().ws().len().min(200) {
            let (mut v, mut r) = (w.clone(), k.to_vec());
            if i < 24 * heads {
                v.heads()[i / 24][i % 24] ^= 1;
                r[i / 24] = if k[i / 24] == Z { Z } else { hx("hd", &[v.heads()[i / 24]]) }
            } else {
                *v.ws()[i - 24 * heads] ^= 1
            }
            let (d, t) = once(&r, &v, None);
            if d.is_none() || !t.failed.is_empty() {
                for (p, x) in honest.iter().filter(|(p, x)| open(p) && t.values.get(*p) != Some(x)) {
                    let (d, t) = run(&r, &v, p, Lie::Write(x.clone()));
                    if d.is_some() {
                        note(t)
                    }
                }
            }
        }
    }
    go::<Wt>(g, id, k, w, root);
    go::<Rl>(g, id, k, w, root);
    go::<Gw>(g, id, k, w, root);
    go::<Sw>(g, id, k, w, root);
    go::<Kw>(g, id, k, w, root);
    go::<Bw>(g, id, k, w, root);
    go::<Ww>(g, id, k, w, root);
}
fn some(n: usize) -> impl Iterator<Item = usize> {
    (0..n.min(4)).chain((4..n).step_by(n.div_ceil(16)))
}
/// Flips one value at a time in a step that is refused.
fn flips(g: &Cfg, id: &str, k: &[Dg], w: &Wit) {
    let once = |lie| {
        let mut c = Cx::native();
        let k: Vec<Dv> = k.iter().map(|x| c.cd(x)).collect();
        let t = watch(lie, || (g.get(id).app)(&mut c, &k, w)).1;
        (c.ok, t)
    };
    for (p, v) in once(None).1.values {
        for j in some(v.len()) {
            let (ok, t) = once(Some((p, Lie::Flip(j))));
            assert!(!ok || !t.failed.is_empty(), "taken after a flip at {}", show(p));
            CAUGHT.with_borrow_mut(|s| s.extend(t.alone().into_iter().filter(|_| ok)))
        }
    }
}
fn less(mut y: Vec<Dg>, d: &[Dg]) -> Vec<Dg> {
    for x in d {
        y.iter().position(|z| z == x).map(|i| y.remove(i));
    }
    y
}
#[derive(Clone, Default)]
struct Note {
    ak: Dg,
    nk: Dg,
    rcm: Dg,
    psi: Dg,
    v: u64,
    e: u64,
    be: Dg,
    void: bool,
}
impl Note {
    fn pk(&self) -> Dg {
        if self.void {
            Z
        } else {
            hx("pk", &[&self.ak, &self.nk])
        }
    }
    fn h(&self, t: S) -> Dg {
        hx(t, &[&self.rcm, &self.pk(), &nw(self.v), &self.psi])
    }
    fn cm(&self) -> Dg {
        self.h("cm")
    }
    fn pad(&self, rk: &Dg) -> Dg {
        Note { psi: *rk, ..self.clone() }.h("pad")
    }
    fn nf(&self, e: u64) -> Dg {
        hx("nf", &[&hx("mk", &[&self.rcm, &self.nk, &self.cm()]), &nw(e)])
    }
    fn d4(&self) -> [Dg; 4] {
        [self.ak, self.nk, self.rcm, self.psi]
    }
}
fn dw(d: Vec<Dg>, n: Vec<u64>) -> Wt {
    Wt { d, n, ..Default::default() }
}
fn lists(y: &[Dg], l: &[Dg], r: &[Dg], w: Wt) -> Wt {
    Wt { y: [y.to_vec(), vec![]], x: [l.to_vec(), r.to_vec()], ..w }
}
fn u() -> Wt {
    Wt::default()
}
fn gm(g: &Gap) -> Mem {
    Mem { ch: vec![g.z[0], g.z[1], g.fin], up: g.up.clone(), ..Default::default() }
}
/** what the chain shows of a bundle */
#[derive(Clone)]
struct Body {
    rk: Vec<Dg>,
    fcw: Dg,
    tg: Vec<[Dg; 2]>,
    chg: Dg,
    vb: u64,
    m: Dg,
    t: Dg,
    /** a transparent input's id, 0 if none */
    id: Dg,
}
thread_local!(static TX: Cell<Dg> = Default::default());
/** toy txid; it becomes the t of the next small steps */
fn txid(rk: &[Dg], fcw: &Dg, vb: u64, id: &Dg) -> Dg {
    TX.set(crate::hash::plain(&[&id[..], &rk.concat(), fcw, &[vb]].concat()));
    TX.get()
}
fn sigh(t: &Dg) -> Dg {
    crate::hash::plain(&[&t[..], &[1, 2]].concat())
}
/** a deposit takes an input */
fn idf(vb: u64, r: Dg) -> Dg {
    if vb as i64 + 20 < 0 {
        r
    } else {
        Z
    }
}
fn cgr(r: &Dg, e: u64) -> Dg {
    hx("cg", &[r, &nw(e)])
}
impl Body {
    /** t and m as a validator computes them */
    fn seen(&self) -> Body {
        let t = txid(&self.rk, &self.fcw, self.vb, &self.id);
        Body { t, m: sigh(&t), ..self.clone() }
    }
    fn d(&self, e: u64) -> Vec<Dg> {
        self.rk
            .iter()
            .zip(&self.tg)
            .map(|(r, t)| hx("dg", &[r, &self.t, &sorted(t.to_vec()).concat()]))
            .chain([hx("fee", &[&self.fcw, &nw(20), &self.chg, &nw(self.vb), &nw(e), &self.t])])
            .collect()
    }
    fn a(&self) -> Vec<Dg> {
        self.rk.iter().map(|r| hx("au", &[r, &self.m])).chain([hx("af", &[&self.fcw, &self.m])]).collect()
    }
    fn all(&self, e: u64) -> Vec<Dg> {
        sorted([self.d(e), self.a()].concat())
    }
    fn word(&self, e: u64) -> Dg {
        hx("wd", &[&name(ACT, &self.all(e))])
    }
    fn tgs(&self) -> Vec<Dg> {
        [self.tg.concat(), vec![self.chg]].concat()
    }
}
/** body; d, n as PayNew; c and links; outputs and change */
struct Plan {
    b: Body,
    d: Vec<Dg>,
    n: Vec<u64>,
    c: Dg,
    lk: Vec<Link>,
    o: [Note; 3],
    e: u64,
}
/** the release's d, n from a plan: slots 0, 1 its inputs, 2, 3 its outputs */
fn sl(y: &Plan) -> (Vec<Dg>, Vec<u64>) {
    let (d, n) = (&y.d, &y.n);
    (
        (0..2)
            .flat_map(|i| {
                let d = &d[6 * i..];
                [d[0], d[1], d[2], hx("pk", &[&d[0], &d[1]]), d[3], d[4], d[5]]
            })
            .chain((0..2).flat_map(|i| {
                let d = &d[12 + 4 * i..];
                [d[3], Z, d[0], d[1], y.o[i].psi, Z, d[2]]
            }))
            .chain(d[20..].iter().copied())
            .collect(),
        [&n[..5], &[0, n[5], 0], &n[6..]].concat(),
    )
}
/** the outputs first (no input) */
fn so(y: &Plan) -> (Vec<Dg>, Vec<u64>) {
    let (mut d, mut n) = sl(y);
    d[..28].rotate_left(14);
    n[..8].rotate_left(4);
    (d, n)
}
fn a4<T: Default>(x: [T; 2]) -> [T; 4] {
    let [a, b] = x;
    [a, b, T::default(), T::default()]
}
trait Ed: Clone + Send + Sync + 'static {
    /// the words to edit
    fn ws(&mut self) -> Vec<&mut u64>;
    /// the copies of the children's headers
    fn heads(&mut self) -> Vec<&mut [u64]>;
    /// puts out the words y, less those that are dropped
    fn relist(&mut self, _y: Vec<Dg>) {}
}
fn lw(l: &mut [Link]) -> impl Iterator<Item = &mut u64> {
    l.iter_mut().flat_map(|l| [&mut l.kind, &mut l.x[0], &mut l.beta[1], &mut l.below[2]])
}
impl Ed for Sw {
    fn ws(&mut self) -> Vec<&mut u64> {
        [&mut self.on, &mut self.t, &mut self.p1, &mut self.left]
            .into_iter()
            .chain([&mut self.hv, &mut self.m, &mut self.c, &mut self.key, &mut self.uw].map(|x| &mut x[1]))
            .chain(self.up.iter_mut().flat_map(|x| [&mut x.0, &mut x.1[1]]))
            .chain(lw(&mut self.links))
            .chain(self.sig.iter_mut().step_by(61))
            .collect()
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.h]
    }
}
impl Ed for Kw {
    fn ws(&mut self) -> Vec<&mut u64> {
        [&mut self.p1, &mut self.from, &mut self.done]
            .into_iter()
            .chain(self.q.iter_mut().chain(&mut self.old).map(|x| &mut x[1]))
            .chain(lw(&mut self.links).take(64))
            .collect()
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.h]
    }
}
impl Ed for Bw {
    fn relist(&mut self, y: Vec<Dg>) {
        self.o[0] = less(y, &self.o[1])
    }
    fn ws(&mut self) -> Vec<&mut u64> {
        [&mut self.b, &mut self.m]
            .into_iter()
            .chain(&mut self.d)
            .chain(self.cells.iter_mut().flatten().flatten())
            .chain(self.i.iter_mut().chain(&mut self.o).flat_map(|l| l.iter_mut().take(4).map(|x| &mut x[3])))
            .collect()
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.l, &mut self.r]
    }
}
impl Ed for Ww {
    fn relist(&mut self, y: Vec<Dg>) {
        self.y = y
    }
    fn ws(&mut self) -> Vec<&mut u64> {
        let kids = self.kids.iter_mut().take(3).flat_map(|k| k.l.iter_mut().map(|x| &mut x[0]).chain(mw(&mut k.m)));
        kids.chain(self.y.iter_mut().map(|x| &mut x[1])).collect()
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        self.kids.iter_mut().take(3).map(|k| &mut k.h[..]).collect()
    }
}
/// Edits each word of each child's header, with and without its root, and the words of witnesses that vary does not reach.
fn vary_kids(g: &Cfg, id: &str, k: &[Dg], w: &Wit, h: &Hd, ct: &RefCell<[usize; 4]>) {
    fn go<W: Ed>(g: &Cfg, id: &str, k: &[Dg], w: &Wit, h: &Hd, ct: &RefCell<[usize; 4]>, words: bool) {
        let Some(w) = (w as &dyn std::any::Any).downcast_ref::<W>() else { return };
        let mut s = String::new();
        let mut note = |y: Option<Dg>| {
            let k = y.map_or(0, |d| 1 + (d == hroot(h)) as usize);
            ct.borrow_mut()[k] += 1;
            s.push(['.', 'o', 'S'][k])
        };
        for i in 0..w.clone().heads().len() {
            let mut r = k.to_vec();
            r[i][0] ^= 1;
            note(rows(g, id, &r, w));
            for j in 0..24 {
                let mut v = w.clone();
                v.heads()[i][j] ^= 1;
                r[i] = if k[i] == Z { Z } else { hx("hd", &[v.heads()[i]]) };
                note(rows(g, id, &r, &v));
            }
        }
        for i in 0..if words { w.clone().ws().len() } else { 0 } {
            let mut v = w.clone();
            *v.ws()[i] ^= 1;
            note(rows(g, id, k, &v));
        }
        println!("edits below {id}: {s}")
    }
    go::<Wt>(g, id, k, w, h, ct, false);
    go::<Rl>(g, id, k, w, h, ct, false);
    go::<Gw>(g, id, k, w, h, ct, false);
    go::<Sw>(g, id, k, w, h, ct, true);
    go::<Kw>(g, id, k, w, h, ct, true);
    go::<Bw>(g, id, k, w, h, ct, true);
    go::<Ww>(g, id, k, w, h, ct, true);
}
fn mw(m: &mut Mem) -> Vec<&mut u64> {
    m.ch.iter_mut()
        .map(|x| &mut x[1])
        .chain([&mut m.kind])
        .chain(m.up.iter_mut().chain(&mut m.jn).flat_map(|x| [&mut x.0, &mut x.1[2]]))
        .collect()
}
fn gw(g: &mut Gap) -> Vec<&mut u64> {
    g.z.iter_mut()
        .chain([&mut g.lo, &mut g.x, &mut g.fin])
        .map(|x| &mut x[3])
        .chain([&mut g.e])
        .chain(g.up.iter_mut().flat_map(|x| [&mut x.0, &mut x.1[0]]))
        .collect()
}
impl Ed for Wt {
    fn relist(&mut self, y: Vec<Dg>) {
        self.y[0] = less(y, &self.y[1])
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.l, &mut self.r]
    }
    fn ws(&mut self) -> Vec<&mut u64> {
        self.d
            .iter_mut()
            .chain([&mut self.t])
            .chain(self.y.iter_mut().chain(&mut self.x).flatten())
            .map(|x| &mut x[0])
            .chain(&mut self.n)
            .chain(self.m.iter_mut().flat_map(mw))
            .chain(self.up.iter_mut().flat_map(|x| [&mut x.0, &mut x.1[1]]))
            .collect()
    }
}
impl Ed for Gw {
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.h]
    }
    fn ws(&mut self) -> Vec<&mut u64> {
        [&mut self.on, &mut self.own]
            .into_iter()
            .chain(self.d.iter_mut().map(|x| &mut x[0]))
            .chain([&mut self.v])
            .chain(self.g.iter_mut().chain([&mut self.b]).flat_map(gw))
            .collect()
    }
}
impl Ed for Rl {
    fn relist(&mut self, y: Vec<Dg>) {
        self.s.y = y
    }
    fn heads(&mut self) -> Vec<&mut [u64]> {
        vec![&mut self.s.h]
    }
    fn ws(&mut self) -> Vec<&mut u64> {
        let s = &mut self.s;
        [&mut s.t, &mut s.p1]
            .into_iter()
            .chain(
                [&mut s.hv, &mut s.m, &mut s.c, &mut s.key, &mut s.uw, &mut s.tx]
                    .into_iter()
                    .chain(&mut s.l)
                    .chain(&mut s.y)
                    .chain(&mut self.d)
                    .map(|x| &mut x[2]),
            )
            .chain(s.sig.iter_mut().skip(7).step_by(211))
            .chain(lw(&mut s.links))
            .chain(&mut self.n)
            .chain([&mut self.m, &mut self.a].into_iter().chain(&mut self.new).flat_map(mw))
            .chain(self.old.iter_mut().flat_map(|o| o.ws()))
            .collect()
    }
}
pub fn main() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(drive).unwrap().join().unwrap()
}
fn drive() {
    selftest();
    let (g, p, neg) = (cfg(), PAR, nv("NEG", 0) == 1);
    if nv("SIZES", 0) == 1 {
        for s in &g.specs {
            let mut c = Cx::native();
            let k = vec![c.cd(&Z); s.slots.len()];
            (s.app)(&mut c, &k, &());
            println!("{}: {} calls, {} products, {} dot rows, {} adders", s.name, c.n.hash, c.n.mul, c.n.dot, c.n.alu)
        }
        println!(
            "calls a row: {}",
            eval(p, &u()).1.iter().zip(KINDS).map(|(n, k)| format!("{} {n}", k.0)).collect::<Vec<_>>().join(", ")
        );
        return;
    }
    let (q, ph, ct, ran) = (
        RefCell::new(Rng::new(nv("SEED", 1) as u64)),
        Steps::default(),
        RefCell::new([0; 4]),
        RefCell::new(Vec::<String>::new()),
    );
    let dg = || q.borrow_mut().dg();
    let t0 = Instant::now();
    let reg = (nv("PROVE", 0) == 1).then(registry);
    if reg.is_some() {
        println!("# start {:.2} s", t0.elapsed().as_secs_f64())
    }
    let n = &O { root: Z, h: [0; 24], d: 0, p: reg.as_ref().map(|r| Arc::new(r.step("null", &[], &()).unwrap())) };
    let kids = |k: &[&O]| -> Option<Vec<Arc<Obj>>> { k.iter().map(|x| x.p.clone().filter(|p| p.out == x.root)).collect() };
    let mats: BTreeMap<S, Mat> = g.specs.iter().filter(|s| neg && !s.shape.wide()).map(|s| (s.name, Mat::new(s))).collect();
    let both = |id: &str, k: &[Dg], w: &Wit| {
        let y = rows(&g, id, k, w);
        if let Some(m) = mats.get(id).filter(|_| nv("QUICK", 0) == 0) {
            assert!(m.holds(k, w) == y.is_some(), "matrices and rows differ: {id}")
        }
        y
    };
    let rt = |k: &[&O]| k.iter().map(|x| x.root).collect::<Vec<_>>();
    let run = |id: &str, k: &[&O], w: &Wit, h: Hd| {
        ph.0.set(ph.get() + 1);
        assert!(both(id, &rt(k), w) == Some(hroot(&h)), "{id}");
        if neg {
            vary_kids(&g, id, &rt(k), w, &h, &ct);
            if TAMPER {
                lies(&g, id, &rt(k), w, hroot(&h))
            }
        }
        let p = reg.as_ref().map(|r| {
            let (k, t) = (kids(k).expect("children"), Instant::now());
            let a = r.step(id, &k.iter().map(|x| &**x).collect::<Vec<_>>(), w).expect(id);
            ph.1.borrow_mut().push((id.into(), t.elapsed().as_secs_f64()));
            // the receiver knows the root, and reads the rest from bytes
            if ["r", "wrap"].contains(&id) {
                let (b, t) = (encode(&a), Instant::now());
                assert!(r.decode(hroot(&h), &b).is_some_and(|a| r.check(&a)));
                println!("# check {id}: {} bytes, {:.1} ms", b.len(), 1e3 * t.elapsed().as_secs_f64());
                if neg {
                    // another root, or one bit changed in the id, the rank, the accumulator or the proof
                    assert!(!r.decode(Z, &b).is_some_and(|a| r.check(&a)));
                    for i in [0, 1].into_iter().chain((3..b.len()).step_by(997).skip(ph.get() % 7).step_by(7)) {
                        let mut v = b.clone();
                        v[i] ^= 1 << i % 8;
                        assert!(!r.decode(hroot(&h), &v).is_some_and(|a| r.check(&a)), "byte {i}")
                    }
                }
            }
            Arc::new(a)
        });
        O { root: hroot(&h), h, d: 1 + k.iter().map(|x| x.d).max().unwrap_or(0), p }
    };
    fn vary<W: Ed>(w: &W, h: &Hd, ct: &RefCell<[usize; 4]>, f: &dyn Fn(&W) -> Option<Dg>) {
        let mut s = String::new();
        for i in 0..w.clone().ws().len() {
            let mut v = w.clone();
            *v.ws()[i] ^= 1;
            let k = match f(&v) {
                None => 0,
                Some(d) if d != hroot(h) => 1,
                _ => 2,
            };
            ct.borrow_mut()[k] += 1;
            s.push(['.', 'o', 'S'][k])
        }
        println!("edits > type {}: {s}", h[0])
    }
    let bad = |why: &str, id: &str, k: &[&O], w: &Wit| {
        if neg {
            assert!(both(id, &rt(k), w).is_none(), "taken: {why}");
            ct.borrow_mut()[3] += 1;
            println!("refused {id}: {why}");
        }
    };
    if nv("FORGE", 0) == 1 {
        let bad = |why: &str, id: &str, k: &[Dg], w: &Wit| {
            assert!(both(id, k, w).is_none(), "taken: {why}");
            if TAMPER && why.ends_with("(flip)") {
                flips(&g, id, k, w)
            }
            println!("forged {id}: {why}")
        };
        crate::forge::run(&bad, &|id, k, w| {
            let d = both(id, k, w).expect(id);
            if TAMPER {
                lies(&g, id, k, w, d)
            }
        });
        return CAUGHT.take().into_iter().for_each(|p| println!("caught {}", show(p)));
    }
    let wt = |k: &str, a: &O, b: &O, w: Wt| Wt { k: kind(k), l: a.h, r: b.h, t: TX.get(), ..w };
    let go = |k: &str, a: &O, b: &O, w: Wt| {
        let w = wt(k, a, b, w);
        let h = eval(p, &w).0;
        ran.borrow_mut().push(k.into());
        if neg {
            vary(&w, &h, &ct, &|v| both("p", &rt(&[a, b]), v))
        }
        run("p", &[a, b], &w, h)
    };
    let no = |why: &str, k: &str, a: &O, b: &O, w: Wt| bad(why, "p", &[a, b], &wt(k, a, b, w));
    let st = |a: &Dg, l: &[Dg]| hd(STAMP, [0; 3], [Z, *a, name(WD, l), Z, Z]);
    let rel = |k: &O, w: &Rl, h: Hd| {
        if neg {
            vary(w, &h, &ct, &|v| both("r", &rt(&[k]), v));
            for md in 0..13 {
                if md != w.md && ![[1, 8], [8, 1], [2, 7]].contains(&[w.md, md]) {
                    bad("other mode", "r", &[k], &Rl { md, ..w.clone() })
                }
            }
            for i in 0..24 {
                let mut v = w.clone();
                v.inp[i / 6] = i % 6;
                if v.inp != w.inp && i % 6 < [6, 4, 3, 3][i / 6] {
                    bad("other input kind", "r", &[k], &v)
                }
            }
            for lift in 1..4 {
                if lift != w.lift && w.a.kind == 0 {
                    bad("other lift", "r", &[k], &Rl { lift, ..w.clone() })
                }
            }
        }
        run("r", &[k], w, h)
    };
    let phase = |s: &str, o: &O| println!("{s}: {} steps; depth {}", ph.take(), o.d);
    let sk: Vec<Key> = (0..4).map(|_| Key::new(&dg())).collect();
    let ac = [
        Acct::new(1, 1, vec![sk[0].ak], &mut q.borrow_mut()),
        Acct::new(1, 2, sk[1..].iter().map(|k| k.ak).collect(), &mut Rng::new(5)),
    ];
    let note = |v, a: usize| {
        let be = dg();
        Note { ak: hx("ak", &[&ac[a].avk, &be]), nk: dg(), rcm: dg(), v, be, ..Default::default() }
    };
    // account a pays v to account to; e = epoch of the anchor; pre = positions before the inputs' stamps
    let (em, fw) = (Cell::new(1u64), Cell::new([30u64, 25, 30])); /* emax = e + em; w, feemax, what the balance takes */
    let plan = |i: &[&Note], a: usize, v: [u64; 2], to: usize, e: u64, pre: [Dg; 2]| {
        let (mut o, th, m, k) = ([note(v[0], to), note(v[1], to), note(0, a)], [dg(), dg(), dg(), dg()], dg(), i.len());
        let al: Vec<Dg> = (0..k)
            .map(|j| hx("sp", &[&th[j], &i[j].cm()]))
            .chain((0..2).map(|j| hx("ou", &[&th[2 + j], &o[j].rcm, &o[j].pk(), &nw(o[j].v)])))
            .chain([hx("fm", &[&fmw(fw.get()[0], fw.get()[1], e.wrapping_add(em.get())), &hx("fb", &[&o[2].pk(), &o[2].rcm])])])
            .collect();
        let be: Vec<Dg> = i.iter().map(|x| x.be).chain([dg(), dg(), dg()]).collect();
        let au: Vec<Dg> = be.iter().map(|b| hx("ak", &[&ac[a].avk, b])).collect();
        let f = |j| (j == k + 2) as usize;
        let wd: Vec<Dg> = (0..k + 3).map(|j| hx(["rk", "fcw"][f(j)], &[&al[j], &au[j]])).collect();
        let mut c = vec![c0()];
        for j in 0..k + 3 {
            c.push(hx("c", &[&c[j], &nw(f(j) as u64), &wd[j]]))
        }
        let z = Note::default();
        let x = |j: usize| *i.get(j).unwrap_or(&&z);
        let (d, vb) = (
            [
                &x(0).d4()[..],
                &[pre[0], th[0]],
                &x(1).d4(),
                &[
                    pre[1],
                    th[1],
                    o[0].rcm,
                    o[0].pk(),
                    th[2],
                    au[k],
                    o[1].rcm,
                    o[1].pk(),
                    th[3],
                    au[k + 1],
                    o[2].pk(),
                    o[2].rcm,
                    au[k + 2],
                ],
            ]
            .concat(),
            (x(0).v + x(1).v).wrapping_sub(v[0] + v[1] + fw.get()[2]),
        );
        let id = idf(vb, m);
        let t = txid(&wd[..k + 2], &wd[k + 2], vb, &id);
        let m = sigh(&t);
        for j in 0..3 {
            o[j].psi = t
        }
        (o[2].v, o[2].rcm) = (fw.get()[0].wrapping_sub(20), cgr(&o[2].rcm, e));
        Plan {
            b: Body {
                rk: wd[..k + 2].to_vec(),
                fcw: wd[k + 2],
                tg: i.iter().map(|x| [x.nf(e), x.nf(e + 1)]).chain((0..2).map(|j| [o[j].cm(), o[j].pad(&wd[k + j])])).collect(),
                chg: o[2].cm(),
                vb,
                m,
                t,
                id,
            },
            d,
            n: vec![x(0).v, x(0).e, x(1).v, x(1).e, v[0], v[1], fw.get()[0], 20, vb, e, e.wrapping_add(em.get()), fw.get()[1]],
            c: c[k + 3],
            lk: (0..k + 3).rev().map(|j| Link { kind: f(j) as u64, below: c[j], x: al[j], beta: be[j] }).collect(),
            o,
            e,
        }
    };
    let sw = |y: &Plan, a: usize, i: usize| Sw {
        m: y.b.m,
        c: y.c,
        sig: sk[a + i].sign(&hx("msg", &[&y.b.m, &y.c, &ac[a].avk])),
        links: y.lk.clone(),
        tx: y.b.t,
        y: y.b.all(y.e),
        ..ac[a].wit(i)
    };
    let join = |bun: &O, y: &Plan| Rl { s: Sw { h: bun.h, l: y.b.d(y.e), ..sw(y, 0, 0) }, ..Default::default() };
    let keep = |s: &O, l: &[Dg], x: &Dg| Rl { md: 2, s: Sw { h: s.h, ..filler() }, m: find(WD, l, x), ..Default::default() };
    let pass = |o: &O| {
        rel(
            o,
            &Rl {
                md: 7 + [STAMP, BUN, ACTS, AUTHS, RANGE, SEG].iter().position(|t| *t == o.h[0]).unwrap(),
                s: Sw { h: o.h, ..filler() },
                ..Default::default()
            },
            o.h,
        )
    };
    // deposit: two outputs, vBal < 0, row by row, then the release
    let deposit = |a: &Dg, e| {
        let y = plan(&[], 0, [900, 700], 0, e, [Z; 2]);
        let (d, w) = (y.b.d(e), &y.d[12..]);
        let o: Vec<O> = (0..2)
            .map(|i| {
                go(
                    "OutputRoot",
                    &go("OutputAttach", n, n, dw(vec![Z, Z, w[4 * i], Z, w[4 * i + 1]], vec![y.n[4 + i]])),
                    n,
                    lists(&d[i..i + 1], &[], &[], dw(vec![w[4 * i + 2], w[4 * i + 3], Z, Z, *a], vec![])),
                )
            })
            .collect();
        let bun = go(
            "FeeJoin",
            &go("ActSum", &o[0], &o[1], lists(&d[..2], &d[..1], &d[1..2], u())),
            n,
            lists(&d, &d[..2], &[], dw(w[8..].to_vec(), y.n[6..].to_vec())),
        );
        let s = rel(&bun, &join(&bun, &y), st(a, &[y.b.word(e)]));
        phase("deposit, row by row + release", &s);
        (y, bun, s)
    };
    let fin = || {
        if neg {
            let c = ct.borrow();
            println!(
                "rows not run {:?}; edits refused {}, other header {}, same header {}; false statements {}",
                KINDS.iter().map(|k| k.0).filter(|k| !ran.borrow().iter().any(|x| x == k)).collect::<Vec<_>>(),
                c[0],
                c[1],
                c[2],
                c[3]
            );
            CAUGHT.take().into_iter().for_each(|p| println!("caught {}", show(p)))
        }
    };
    let ch = RefCell::new(Chain::new());
    let until = |h: usize| {
        let mut c = ch.borrow_mut();
        while c.h < h {
            let w = if c.h % 1024 == 3 { (0..nv("WORDS", 7900)).map(|_| dg()).collect() } else { vec![] };
            c.tick(w)
        }
    };
    // the validator: header from bodies and the anchor's epoch, wrap, window; then the notes get their epoch
    // c1: a single-use input id, else vBal + fee > 0 (txid hashes the id, m the txid); more.set(true) keeps the block open for another stamp
    let (pend, more, held, wait) = (RefCell::new(Vec::<Vec<Dg>>::new()), Cell::new(false), Cell::new(0i64), Cell::new(0));
    let ids = RefCell::new(std::collections::HashSet::new());
    let c1 = |b: &Body| if b.id != Z { ids.borrow_mut().insert(b.id) } else { b.vb as i64 + 20 >= 1 };
    let mine = |s: &O, y: &mut [&mut Plan]| {
        let (a, w) = (hw(&s.h, 1), y.iter().flat_map(|x| x.b.tgs()).collect::<Vec<_>>());
        let mut c = ch.borrow_mut();
        let e = c.admits(&a, &[pend.borrow().concat(), w.clone()].concat()).expect("block");
        let k: Vec<Dg> = y.iter().flat_map(|x| [&x.b.rk[..], &[x.b.fcw]].concat()).collect();
        assert!(
            w.len() <= 8191
                && k.iter().collect::<std::collections::HashSet<_>>().len() == k.len()
                && y.iter().all(|x| x.b.tg.len() == x.b.rk.len() && (x.b.vb as i64).unsigned_abs() <= MAXV && c1(&x.b))
        );
        run("wrap", &[s], &(), st(&a, &sorted(y.iter().map(|x| x.b.seen().word(e)).collect())));
        for x in y {
            held.set(held.get() - x.b.vb as i64 - 20);
            for o in &mut x.o {
                o.e = ep(c.h)
            }
        }
        pend.borrow_mut().push(w.clone());
        ph.take();
        if !more.get() {
            assert!(held.get() >= 0);
            c.block(pend.take());
            assert!(c.admits(&a, &w[..1]).is_none())
        }
    };
    let now = || {
        let c = ch.borrow();
        (c.a, c.x)
    };
    let open = |a: &Dg| ch.borrow().open(a);
    let born = |x: &Note| ch.borrow().born(&x.cm());
    let lw = |a: &Dg| {
        let m = open(a);
        Wt { up: m.up.clone(), m: vec![m], ..u() }
    };
    let yw = |x: &Note, a: u64, b: u64| {
        let c = ch.borrow();
        Gw {
            own: 1,
            d: x.d4(),
            v: x.v,
            b: c.file(x.e).gap(&x.cm()),
            g: (a..b).map(|e| c.file(e).gap(&x.nf(e))).collect(),
            ..Default::default()
        }
    };
    let pw = |y: &Plan, k: [Option<&O>; 2], i: [&Note; 2]| {
        TX.set(y.b.t);
        let f = |j: usize| {
            k[j].map_or_else(
                || {
                    let m = born(i[j]).0;
                    Mem { up: m.jn, ..Default::default() }
                },
                |o| open(&hw(&o.h, 1)),
            )
        };
        Wt { m: vec![open(&Z), f(0), f(1), born(i[0]).0, born(i[1]).0], ..dw(y.d.clone(), y.n.clone()) }
    };
    if nv("WT", 0) + nv("WAL", 0) > 0 {
        until(10);
        let mut y = plan(&[], 0, [900, 700], 0, FIRST, [Z; 2]);
        for o in &mut y.o {
            o.e = FIRST
        }
        ch.borrow_mut().tick(y.b.tgs());
        let ((a, x), i) = (now(), [&y.o[0], &y.o[2]]);
        let y = plan(&i, 0, [500, 380], 0, x, i.map(|x| born(x).1));
        let (b, v) = (go("PayNew", n, n, pw(&y, [None; 2], i)), [y.b.word(x)]);
        let np = nv("WT", 0);
        if np > 0 {
            let ks: Vec<(O, Vec<Dg>)> = (0..np)
                .map(|_| {
                    if reg.is_none() {
                        let w = vec![dg()];
                        let h = st(&a, &w);
                        return (O { root: hroot(&h), h, d: 0, p: None }, w);
                    }
                    let y = plan(&[], 0, [900, 700], 0, x, [Z; 2]);
                    let w = vec![y.b.word(x)];
                    let o = rel(
                        n,
                        &Rl {
                            md: 3,
                            lift: 3,
                            inp: [2, 2, 0, 0],
                            s: sw(&y, 0, 0),
                            a: open(&Z),
                            d: so(&y).0,
                            n: so(&y).1,
                            ..Default::default()
                        },
                        st(&a, &w),
                    );
                    (O { d: 0, ..o }, w)
                })
                .collect();
            until(1030);
            ph.take();
            let to = now().0;
            let step = |id: &str, k: usize, c: &[&(O, Vec<Dg>)]| {
                let y = sorted(c.iter().flat_map(|x| x.1.clone()).collect());
                let f = |i: usize| c[i.min(c.len() - 1)];
                (
                    run(
                        id,
                        &(0..k).map(|i| &f(i).0).collect::<Vec<_>>(),
                        &Ww {
                            kids: (0..k).map(|i| Kid { h: f(i).0.h, on: i < c.len(), l: f(i).1.clone(), m: open(&a) }).collect(),
                            y: y.clone(),
                        },
                        st(&to, &y),
                    ),
                    y,
                )
            };
            let mut l: Vec<_> = (0..np)
                .step_by(WR.k)
                .map(|i| step("wr", WR.k, &(i..np.min(i + WR.k)).map(|j| &ks[j]).collect::<Vec<_>>()))
                .collect();
            while l.len() > 1 {
                l = l.chunks(WC.k).map(|c| step("wc", WC.k, &c.iter().collect::<Vec<_>>())).collect()
            }
            let h = l[0].0.h;
            let s = pass(&run("imp", &[&run("dn", &[&l[0].0], &(), h)], &(), h));
            let t = run("wrap", &[&s], &(), h);
            phase(&format!("{np} payments, lifted, to a block"), &t);
            if nv("LONGL", 0) == 1 {
                let ga = |a: &(O, Vec<Dg>), b: Option<&(O, Vec<Dg>)>, y: Vec<Dg>, d: Vec<Dg>| {
                    let (h, r) = (st(&to, &y), b.map_or(n, |b| &b.0));
                    let o = run(
                        "im",
                        &[&run(
                            "ga",
                            &[&a.0, r],
                            &Bw {
                                l: a.0.h.to_vec(),
                                r: r.h.to_vec(),
                                b: b.is_some() as u64,
                                i: [a.1.clone(), b.map_or(vec![], |b| b.1.clone())],
                                o: [y.clone(), d],
                                ..Default::default()
                            },
                            h,
                        )],
                        &(),
                        h,
                    );
                    phase(&format!("ga + im to {} words (repeats of {} words)", y.len(), ks.len()), &o);
                    (o, y)
                };
                let s = (s, l[0].1.clone());
                let mut z = s.clone();
                for i in 0..4 {
                    let b = if i < 3 { &z } else { &s };
                    z = ga(&z, Some(b), sorted([&z.1[..], &b.1].concat()), vec![])
                }
                let (k, d) = z.1.iter().partition(|w| w[1] & 1 == 0);
                let c = ga(&z, None, k, d);
                let w = z.1[z.1.len() - 1];
                let t = rel(&z.0, &keep(&z.0, &z.1, &w), st(&to, &[w]));
                phase("keep one of them (depth 9)", &t);
                run("wrap", &[&pass(&c.0)], &(), c.0.h);
                ph.take();
            }
        }
        if nv("WAL", 0) > 0 {
            let by = |s: &str| println!("{s}: {} steps", ph.take());
            // the steps of a 4,095-action wallet on full lists: one output merged with itself (the constraints accept this; a validator refuses the repeated values), 4,095 links
            let (w, av, m, ws) = (&y.d[12..], ac[0].avk, dg(), WALK);
            let sum = |m, l: &O, r: &O, i: [&[Dg]; 2], o: &[Dg], w: Bw, h| {
                let t = run(
                    "ga",
                    &[l, r],
                    &Bw { l: l.h.to_vec(), r: r.h.to_vec(), m, i: i.map(|x| x.to_vec()), o: [o.to_vec(), vec![]], ..w },
                    h,
                );
                run("im", &[&t], &(), h)
            };
            run("r", &[&b], &join(&b, &y), st(&a, &v));
            by("small steps, one release");
            let mut d = vec![y.b.d(x)[2]];
            let mut o = go(
                "OutputRoot",
                &go("OutputAttach", n, n, dw(vec![Z, Z, w[0], Z, w[1]], vec![500])),
                n,
                lists(&d, &[], &[], dw(vec![w[2], w[3], Z, Z, a], vec![])),
            );
            while d.len() < 4096 {
                let e = [&d[..], &d].concat();
                o = if e.len() <= CH << p.d {
                    go("ActSum", &o, &o, lists(&e, &d, &d, u()))
                } else {
                    sum(
                        2,
                        &o,
                        &o,
                        [&d, &d],
                        &e,
                        Bw::default(),
                        hd(ACTS, [0u64.wrapping_sub(500 * e.len() as u64), 255, 0], [Z, a, name(ACT, &e), Z, Z]),
                    )
                };
                d = e
            }
            by("merges to 4,096 words");
            let vb = 0u64.wrapping_sub(500 * 4096 + 30);
            let e = [&d[..], &Body { vb, ..y.b.clone() }.d(x)[4..]].concat();
            let bun = sum(
                4,
                &o,
                n,
                [&d, &[]],
                &e,
                Bw { cells: vec![vec![w[8], w[9], w[10], [30, 20, vb, x], [x + 1, 25, 0, 0], y.b.t]], ..Default::default() },
                hd(BUN, [0; 3], [Z, a, name(ACT, &e), Z, Z]),
            );
            by("fee");
            let (mut c, mut lk, mut r, on) = (c0(), vec![], vec![], hx("on", &[&av, &m]));
            for _ in 0..4095 {
                let l = Link { kind: 0, below: c, x: dg(), beta: dg() };
                let k = hx("rk", &[&l.x, &hx("ak", &[&av, &l.beta])]);
                c = hx("c", &[&c, &Z, &k]);
                r.push(hx("au", &[&k, &m]));
                lk.push(l)
            }
            lk.reverse();
            r.reverse();
            let (mut au, mut old, mut dp, nl) = (
                run(
                    "sg",
                    &[n],
                    &Sw { m, c, sig: sk[0].sign(&hx("msg", &[&m, &c, &av])), ..ac[0].wit(0) },
                    hd(AUTHS, [0; 3], [Z, Z, name(ACT, &[]), hx("as", &[&av, &m, &c, &nw(1)]), on]),
                ),
                vec![],
                0,
                CH << ws,
            );
            for (i, z) in lk.chunks(nl).enumerate() {
                let end = z.last().unwrap().below;
                let w = Kw {
                    h: au.h,
                    q: [av, m, c],
                    p1: 1,
                    from: (i > 0) as u64,
                    done: (end == c0()) as u64,
                    links: z.to_vec(),
                    old,
                    at: i,
                    dp: [dp, lg(i + 1)],
                };
                dp = lg(i + 1);
                let lv = levels(&r[..i * nl + z.len()], ws + dp);
                au = run(
                    "wk",
                    &[&au],
                    &w,
                    hd(
                        AUTHS,
                        [0; 3],
                        [
                            Z,
                            Z,
                            hx("list", &[&[ACT, (ws + dp) as u64, 0, 0], &lv[ws + dp][0]]),
                            if end == c0() { Z } else { hx("aw", &[&av, &m, &end]) },
                            on,
                        ],
                    ),
                );
                (c, old) = (end, lv[ws].clone())
            }
            let t = sorted([&e[..], &r].concat());
            let j = sum(3, &bun, &au, [&e, &r], &t, Bw::default(), hd(BUN, [0; 3], [Z, a, name(ACT, &t), on, Z]));
            run(
                "r",
                &[&j],
                &Rl { md: 1, s: Sw { h: j.h, ..filler() }, ..Default::default() },
                st(&a, &[hx("wd", &[&name(ACT, &t)])]),
            );
            by("after approval: sign, 8 walks, join of 8,192 words, import, release")
        }
        return fin();
    }
    until(10);
    let (a, x) = now();
    let (mut ya, bun, sa) = deposit(&a, x);
    if neg {
        let mut w = join(&bun, &ya);
        w.s.y.pop();
        bad("root dropped", "r", &[&bun], &w);
        w = join(&bun, &ya);
        w.s.links.remove(0);
        bad("link skipped", "r", &[&bun], &w);
        bad("no child", "r", &[n], &join(&bun, &ya));
        let mut b = bun.clone();
        b.h[16..20].copy_from_slice(&hx("on", &[&ac[0].avk, &ya.b.m]));
        b.root = hroot(&b.h);
        bad("joined twice", "r", &[&b], &join(&b, &ya));
        bad("one of two signers", "r", &[&bun], &Rl { s: Sw { h: bun.h, l: ya.b.d(x), ..sw(&ya, 1, 0) }, ..Default::default() })
    }
    mine(&sa, &mut [&mut ya]);
    // words that are 0 / 1 in the honest witness w and flip in v, set to 2 or 3 one at a time on the matrices (nothing recomputed)
    let odd = |id: &str, k: &[Dg], w: &Wit, v: &Wit| {
        let m = &mats[id];
        let (mut a, b, mut t) = (m.words(k, w), m.words(k, v), 0);
        for i in m.cols() {
            if a.w[i] | b.w[i] == 1 && a.w[i] != b.w[i] && t < 400 {
                a.w[i] ^= 2;
                assert!(m.fails(&a) != [0; 4], "odd bit taken");
                a.w[i] ^= 2;
                t += 1
            }
        }
        println!("{id}: {t} selector words off the boolean refused")
    };
    // any split, n = 4c: ins = (note, its Live if synced, synced first); cells in p, the last four slots in the release; mined; outputs after the second are voids (pk = v = 0); gives the others
    let shape = |ins: &[(Note, Option<O>, Option<Gw>)], nq: usize, fold: bool, tag: &str| {
        let fo = nv("UNFOLD", 0) == 0;
        let (nq, fold) = (nq + (fold && !fo && tag != "" && nq == 1) as usize, fold && fo);
        let ((a, x), m, av, ni) = (now(), dg(), ac[0].avk, ins.len());
        let (nb, f, fb) = (ni + nq, note(30, 0), dg());
        let tot: u64 = ins.iter().map(|y| y.0.v).sum();
        let mut it: Vec<(Note, [Dg; 7], Link, Dg, Mem)> = (0..nb)
            .map(|i| {
                let th = dg();
                if let Some((y, k, r)) = ins.get(i) {
                    let en = ch.borrow().hist;
                    let (al, b) = (
                        hx("sp", &[&th, &y.cm()]),
                        if k.is_some() || r.is_some() { (Mem { jn: open(&en).up, ..Default::default() }, Z) } else { born(y) },
                    );
                    (
                        y.clone(),
                        [y.ak, y.nk, y.rcm, y.pk(), y.psi, b.1, th],
                        Link { kind: 0, below: Z, x: al, beta: y.be },
                        hx("rk", &[&al, &y.ak]),
                        b.0,
                    )
                } else {
                    let void = ni > 0 && i > ni + 1;
                    let (y, be) = (
                        Note {
                            void,
                            ..note(
                                if void {
                                    0
                                } else if ni == 0 {
                                    400
                                } else {
                                    tot / 3
                                },
                                0,
                            )
                        },
                        dg(),
                    );
                    let (al, au) = (hx("ou", &[&th, &y.rcm, &y.pk(), &nw(y.v)]), hx("ak", &[&av, &be]));
                    let rk = hx("rk", &[&al, &au]);
                    (
                        Note { psi: rk, ..y.clone() },
                        [au, Z, y.rcm, y.pk(), rk, Z, th],
                        Link { kind: 0, below: Z, x: al, beta: be },
                        rk,
                        Mem::default(),
                    )
                }
            })
            .collect();
        let rest = tot.wrapping_sub(it[ni..].iter().map(|y| y.0.v).sum());
        let (fv, fm) = if fold { (rest, 25) } else { (20, 20) };
        let (fx, fa) = (hx("fm", &[&fmw(fv, fm, x + 2), &hx("fb", &[&f.pk(), &f.rcm])]), hx("ak", &[&av, &fb]));
        let (fcw, mut c, mut lk) = (hx("fcw", &[&fx, &fa]), c0(), vec![]);
        for (l, w) in it.iter().map(|y| (y.2.clone(), y.3)).chain([(Link { kind: 1, below: Z, x: fx, beta: fb }, fcw)]) {
            let k = l.kind;
            lk.insert(0, Link { below: c, ..l });
            c = hx("c", &[&c, &nw(k), &w])
        }
        let id = idf(rest.wrapping_sub(fv), m);
        let t = txid(&it.iter().map(|y| y.3).collect::<Vec<_>>(), &fcw, rest.wrapping_sub(fv), &id);
        let m = sigh(&t);
        for y in &mut it[ni..] {
            y.0.psi = t;
            y.1[4] = y.0.psi
        }
        let (cg, rd): (_, Vec<usize>) =
            (Note { v: fv - 20, psi: t, rcm: cgr(&f.rcm, x), ..f.clone() }, (0..ni).filter(|i| ins[*i].2.is_some()).collect());
        let b = Body {
            rk: it.iter().map(|y| y.3).collect(),
            fcw,
            tg: it
                .iter()
                .enumerate()
                .map(|(i, y)| if i < ni { [y.0.nf(x), y.0.nf(x + 1)] } else { [y.0.cm(), y.0.pad(&y.3)] })
                .collect(),
            chg: cg.cm(),
            vb: rest.wrapping_sub(fv),
            m,
            t,
            id,
        };
        let (d, mut q, mut act, mut l): (_, Vec<usize>, Option<O>, Vec<Dg>) =
            (b.d(x), (0..nb).filter(|i| !rd.contains(i)).collect(), None, vec![]);
        let kid = |i: usize| ins.get(i).and_then(|y| y.1.as_ref());
        let dn = |s: &[usize]| {
            let (mut d, mut n): (Vec<Dg>, Vec<u64>) =
                (s.iter().flat_map(|i| it[*i].1).collect(), s.iter().flat_map(|i| [it[*i].0.v, it[*i].0.e]).collect());
            d.resize(28, Z);
            n.resize(8, 0);
            (d, n)
        };
        loop {
            let ks = q.iter().filter(|i| kid(**i).is_some()).count();
            if q.len() + rd.len() <= 4 && ks + act.is_some() as usize <= 1 && ks + rd.len() <= 2 {
                q.splice(ks..ks, rd.clone());
                break;
            }
            let k = ks.min(2 - act.is_some() as usize);
            let s: Vec<usize> = q[..k].iter().chain(q[ks..].iter().take(4 - k)).copied().collect();
            q.retain(|i| !s.contains(i));
            let (dd, nn) = dn(&s);
            let ch: Vec<&O> = act.iter().chain(s[..k].iter().map(|i| kid(*i).unwrap())).chain([n, n]).collect();
            let row = [["Cell", "CellS", "CellSS"], ["CellA", "CellAS", ""]][act.is_some() as usize][k];
            let w = Wt {
                m: [open(&Z)].into_iter().chain(s.iter().map(|i| it[*i].4.clone())).collect(),
                x: [l.clone(), vec![]],
                ..dw(dd, [nn, s.iter().map(|i| 1 + (*i >= ni) as u64).collect()].concat())
            };
            if neg {
                for j in 0..s.len() {
                    let mut v = w.clone();
                    v.n[8 + j] = 3 - v.n[8 + j];
                    no("other slot kind", row, ch[0], ch[1], v)
                }
                let mut v = w.clone();
                v.n[8..].fill(0);
                if nb == 8 {
                    odd("p", &rt(&ch[..2]), &wt(row, ch[0], ch[1], w.clone()), &wt(row, ch[0], ch[1], v))
                }
                let mut v = w.clone();
                v.n[8] = 0;
                no("first slot idle", row, ch[0], ch[1], v);
                if k == 2 {
                    no("children crossed", row, ch[1], ch[0], w.clone());
                    let mut v = w.clone();
                    v.n[9] = 0;
                    no("child unspent", row, ch[0], ch[1], v)
                }
                let mut v = w.clone();
                v.x[0].push(d[0]);
                no("word added", row, ch[0], ch[1], v)
            }
            let o = go(row, ch[0], ch[1], w);
            l = (0..4).map(|j| s.get(j).map_or(Z, |i| d[*i])).chain(l).collect();
            assert!(hw(&o.h, 2) == hx("list", &[&nw(ACT), &chunk(&l)]));
            act = Some(o)
        }
        let (pre, k, (dd, nn)) = (ph.get(), act.as_ref().or(q.first().and_then(|i| kid(*i))), dn(&q));
        let mut y = Plan { b, d: vec![], n: vec![], c, lk, o: Default::default(), e: x };
        let w = Rl {
            md: if act.is_some() {
                5
            } else if k.is_some() {
                6
            } else {
                3
            },
            lift: 3 - act.is_some() as usize,
            inp: std::array::from_fn(|j| {
                q.get(j).map_or(0, |i| {
                    if kid(*i).is_some() {
                        4
                    } else if rd.contains(i) {
                        3
                    } else {
                        1 + (*i >= ni) as usize
                    }
                })
            }),
            old: std::array::from_fn(|j| q.get(j).and_then(|i| ins.get(*i)?.2.clone()).unwrap_or_default()),
            s: Sw { h: k.map_or([0; 24], |k| k.h), l, ..sw(&y, 0, 0) },
            a: open(&Z),
            d: [dd, vec![f.pk(), f.rcm, fa]].concat(),
            n: [nn, vec![fv, 20, y.b.vb, x, x + 2, fm]].concat(),
            new: std::array::from_fn(|j| q.get(j).map_or(Mem::default(), |i| it[*i].4.clone())),
            ..Default::default()
        };
        if ni == 2 && ins[0].0.rcm == ins[1].0.rcm {
            assert!(both("r", &[Z], &w).is_some() && ch.borrow().admits(&a, &y.b.tgs()).is_none());
            println!("one note in two slots: provable, refused by the validator");
            return vec![];
        }
        if neg {
            let c = [k.unwrap_or(n)];
            {
                let mut v = w.clone();
                v.s.y = Body { chg: Note { psi: fcw, ..cg.clone() }.cm(), ..y.b.clone() }.all(x);
                bad("change off the txid", "r", &c, &v);
                let o = Body { t: dg(), ..y.b.clone() }.d(x);
                for j in q.iter().copied().chain([nb]) {
                    v.s.y = y.b.all(x).into_iter().map(|t| if t == d[j] { o[j] } else { t }).collect();
                    bad("one root on another t", "r", &c, &v)
                }
            }
            if nb == 4 && ni == 2 {
                let mut v = w.clone();
                v.inp = [2, 0, 1, 0];
                odd("r", &rt(&c), &w, &v)
            }
            for (j, i) in q.iter().enumerate() {
                if w.inp[j] == 1 {
                    for e in [x - 1, x + 1] {
                        let (mut v, mut b) = (w.clone(), y.b.clone());
                        b.tg[*i] = [it[*i].0.nf(e), it[*i].0.nf(e + 1)];
                        (v.n[2 * j + 1], v.s.y) = (e, b.all(x));
                        bad("born in another epoch", "r", &c, &v)
                    }
                }
                let drop = |v: &mut Rl| v.s.y.retain(|t| *t != d[*i]);
                let mut v = w.clone();
                drop(&mut v);
                bad("root left out, value kept", "r", &c, &v);
                v.inp[j] = 0;
                if it[*i].0.v > 0 {
                    bad("slot idle, value kept", "r", &c, &v)
                }
                v = w.clone();
                v.inp[j] = 0;
                bad("slot idle, root kept", "r", &c, &v);
                if w.inp[j] == 2 {
                    let (z, mut b) = (Note { psi: it[*i].3, ..it[*i].0.clone() }, y.b.clone());
                    b.tg[*i][0] = z.cm();
                    v = w.clone();
                    (v.d[7 * j + 4], v.s.y) = (z.psi, b.all(x));
                    bad("output off the txid", "r", &c, &v)
                }
                if w.inp[j] == 1 {
                    let z = Note { rcm: dg(), ..it[*i].0.clone() };
                    let al = hx("sp", &[&it[*i].1[6], &z.cm()]);
                    let mut t = Plan { b: y.b.clone(), d: vec![], n: vec![], c: c0(), lk: vec![], o: Default::default(), e: x };
                    (t.b.rk[*i], t.b.tg[*i]) = (hx("rk", &[&al, &z.ak]), [z.nf(x), z.nf(x + 1)]);
                    for (p, l) in y.lk.iter().rev().enumerate() {
                        t.lk.insert(0, Link { below: t.c, x: if p == *i { al } else { l.x }, ..l.clone() });
                        t.c = hx("c", &[&t.c, &nw(l.kind), t.b.rk.get(p).unwrap_or(&fcw)])
                    }
                    v = Rl { s: Sw { h: w.s.h, l: w.s.l.clone(), ..sw(&t, 0, 0) }, ..w.clone() };
                    v.d[7 * j + 2] = z.rcm;
                    bad("signed spend of an unmined note", "r", &c, &v);
                    v.new[j].ch[w.new[j].at] = z.cm();
                    bad("same, planted in the chunk", "r", &c, &v)
                }
            }
        }
        let s = rel(k.unwrap_or(n), &w, st(&a, &[y.b.word(x)]));
        if tag != "" {
            assert!(ch.borrow().admits(&a, &y.b.tgs()) == Some(x));
            let t = ph.take();
            println!("{tag} ({ni} in, {nq} out): {t} steps, {} after approval", t - pre);
            return vec![];
        }
        phase(
            &format!(
                "shape {ni} in ({} synced) + {nq} out, {} before approval, in all",
                ins.iter().filter(|y| y.1.is_some()).count(),
                pre
            ),
            &s,
        );
        until(wait.take());
        let e = ep(ch.borrow().h);
        mine(&s, &mut [&mut y]);
        it[ni..].iter().map(|y| &y.0).chain([&cg]).filter(|y| y.v > 9).rev().map(|y| Note { e, ..y.clone() }).collect::<Vec<_>>()
    };
    // payments on files of which only the paths exist (depth FD), 103 closed epochs; nothing is mined
    if nv("PAY", 0) > 0 {
        let (x, ag) = (FIRST + 103, [26, 2, 2, 103, 103, 0, 0]);
        let nt = ag.map(|a| Note { e: x - a, psi: dg(), ..note(500, 0) });
        let (mut w, mut lo, mut los) =
            (nt.clone().map(|y| Gw { own: 1, d: y.d4(), v: y.v, ..Default::default() }), ch.borrow().hist, vec![]);
        for e in FIRST..x {
            let fin = dg();
            let mut v: Vec<Gap> = (0..10)
                .map(|j| {
                    let t = if j < 5 { nt[j].nf(e) } else { nt[j - 5].cm() };
                    let mut z = [t; 2];
                    z[0][1] -= (j < 5) as u64;
                    z[1][1] += 1;
                    Gap {
                        z,
                        up: (4..FD)
                            .map(|_| {
                                let s = dg();
                                (s[0] & 1, s)
                            })
                            .collect(),
                        lo,
                        e,
                        x: t,
                        fin,
                    }
                })
                .collect();
            let t = Tr::of(
                "yf",
                4,
                v.iter()
                    .map(|y| {
                        y.up.iter().fold(hx("yl", &[&y.z.concat()]), |a, s| {
                            if s.0 == 1 {
                                hx("yf", &[&s.1, &a])
                            } else {
                                hx("yf", &[&a, &s.1])
                            }
                        })
                    })
                    .collect(),
            );
            for j in 0..10 {
                v[j].up.extend(t.path(j))
            }
            for j in 0..5 {
                if e == nt[j].e {
                    w[j].b = v[5 + j].clone()
                }
                if e >= nt[j].e {
                    w[j].g.push(v[j].clone())
                }
            }
            lo = shut(&lo, e, &t.root(), &fin);
            los.push(lo)
        }
        {
            let mut c = ch.borrow_mut();
            *c = Chain { h: (103 << LGE) + 20, x, a: lo, hist: lo, ..Chain::new() };
            for j in 5..7 {
                c.tick((0..6749).map(|_| dg()).chain([nt[j].cm()]).collect())
            }
        }
        ph.take();
        let sy = |j: usize| {
            let mut o = n.clone();
            for z in w[j].g.chunks(SYNC) {
                let e = z.last().unwrap().e + 1;
                o = run(
                    "sync",
                    &[&o],
                    &Gw { on: (o.d > 0) as u64, h: o.h, g: z.to_vec(), ..w[j].clone() },
                    hd(LIVE, [e, 0, 0], [Z, los[(e - FIRST - 1) as usize], nt[j].cm(), Z, Z]),
                )
            }
            (nt[j].clone(), Some(o), None)
        };
        let (rd, nw_) = (|j: usize| (nt[j].clone(), None, Some(w[j].clone())), |j: usize| (nt[j].clone(), None, None));
        if nv("SERVE", 0) > 0 {
            let (z, g, tag) = (&nt[3], &w[3].g, |s: &str| println!("{s}: {} steps", ph.take()));
            let seg = |s: usize, t: usize| {
                let (mut o, k) = (n.clone(), SYNC);
                for a in (s..t).step_by(k) {
                    let b = t.min(a + k);
                    o = run(
                        "sync",
                        &[&o],
                        &Gw { on: (a > s) as u64, h: o.h, g: g[a..b].to_vec(), ..Default::default() },
                        hd(
                            SEG,
                            [g[s].e, g[b - 1].e + 1, 0],
                            [
                                g[s].lo,
                                los[b - 1],
                                g[s..b].iter().fold(hx("s0", &[&nw(g[s].e)]), |c, y| hx("sq", &[&c, &y.x])),
                                Z,
                                Z,
                            ],
                        ),
                    )
                }
                o
            };
            let (a, b) = (seg(0, 1), seg(1, 102));
            tag("service, 102 epochs from birth");
            let sec = go("NoteStart", n, n, dw(z.d4().to_vec(), vec![z.v]));
            let bind = |s: &O, k| go("Bind", s, &sec, dw(vec![Z; k], vec![]));
            let k =
                go("LiveExtend", &go("OldLiveOpen", &bind(&a, 1), n, Wt { m: vec![gm(&w[3].b)], ..u() }), &bind(&b, 101), u());
            tag("wallet over it");
            let c = seg(102, 103);
            tag("service, one more epoch");
            go("LiveExtend", &k, &bind(&c, 1), u());
            tag("wallet over it, Secret kept");
            sy(3);
            tag("the wallet alone, 103 epochs");
            return fin();
        }
        shape(&[sy(0), rd(1)], 1, true, "ages 2, 26");
        shape(&[nw_(5), nw_(6)], 1, true, "new");
        let k = [sy(3), sy(4)];
        shape(&k, 1, true, "ages 103");
        shape(&k, 1, true, "ages 103, synced");
        shape(&[sy(0), rd(1), rd(2)], 2, false, "ages 2, 2, 26");
        shape(&[sy(0), rd(1)], 5, true, "ages 2, 26");
        shape(&[nw_(5), nw_(6)], 2, false, "new, no fold");
        return fin();
    }
    let mut pool = vec![];
    if nv("SHAPES", 0) == 1 {
        pool = [12, 12, 4]
            .map(|k| {
                more.set(k > 4);
                shape(&[], k, false, "")
            })
            .concat();
        println!("three stamps in one block");
        shape(&[(pool[0].clone(), None, None), (pool[0].clone(), None, None)], 2, true, "");
        for (i, o) in [(1, 1), (2, 1), (3, 1), (1, 3), (2, 2), (4, 0), (3, 5), (2, 10)] {
            let v: Vec<_> = pool.drain(..i).map(|y| (y, None, None)).collect();
            let mut z = shape(&v, o, true, "");
            if !z.is_empty() {
                pool.insert(0, z.remove(0))
            }
            pool.extend(z)
        }
        println!("each change was spent by the next payment")
    }
    // large bundles: BIG outputs, then SPEND of them spent beside OUT outputs; GRP accounts (1 of 1, 2 of 3, 16 of 16 in turn), one group each
    if nv("BIG", 0) > 0 {
        let (ng, ws, cap) = (nv("GRP", 1), WALK, CH << p.d);
        let acs: Vec<(Acct, Vec<Key>)> = (0..ng)
            .map(|j| {
                let k: Vec<_> = (0..[1, 3, 16][j % 3]).map(|_| Key::new(&dg())).collect();
                (Acct::new(1, [1, 2, 16][j % 3], k.iter().map(|k| k.ak).collect(), &mut Rng::new(1)), k)
            })
            .collect();
        let all = nv("ALLGA", 0) == 1;
        let sum = |m, l: &O, r: &O, i: [&[Dg]; 2], o: &[Dg], w: Bw, h| {
            let w = Bw { l: l.h.to_vec(), r: r.h.to_vec(), m, i: i.map(|x| x.to_vec()), o: [o.to_vec(), vec![]], ..w };
            let f = |s: &str, e: &dyn Fn(&mut Bw)| {
                let mut v = w.clone();
                e(&mut v);
                bad(s, "ga", &[l, r], &v)
            };
            f("dropped", &|v| {
                v.o[0].remove(1);
            });
            f("doubled", &|v| v.o[0][0] = v.o[0][1]);
            f("limb", &|v| v.o[0][1][3] ^= 1);
            f("D eats a root", &|v| {
                let t = v.o[0].remove(0);
                v.o[1].push(t)
            });
            f("input hidden", &|v| {
                let t = v.i[0].remove(0);
                v.o[0].retain(|x| *x != t)
            });
            for k in [0, 2, 3, 4] {
                if k != m {
                    f("other row", &|v| v.m = k)
                }
            }
            if m == 4 {
                f("other t", &|v| v.cells[0][5][0] ^= 3);
                f("mint", &|v| v.cells[0][3][2] += 1)
            }
            if m == 3 {
                let mut b = l.clone();
                b.h[16..20].copy_from_slice(&r.h[20..]);
                b.root = hroot(&b.h);
                bad("joined twice", "ga", &[&b, r], &Bw { l: b.h.to_vec(), ..w.clone() })
            }
            println!("ga row {}: {} words", ["", "", "ActSum", "AuthJoin", "FeeJoin"][m as usize], o.len());
            run("im", &[&run("ga", &[l, r], &w, h)], &(), h)
        };
        let fits = |l: usize, r: usize| !(all && l + r > 32) && l + r <= cap && l.div_ceil(CH) + r.div_ceil(CH) <= cap / CH + 1;
        let big = |ins: &[Note], no: usize| {
            let ((a, x), m, ni) = (now(), dg(), ins.len());
            let nb = ni + no;
            let own = |i: usize| if i < ni { i % ng } else { (i - ni) % no.max(1) % ng };
            let mut it: Vec<(Note, Dg, Link, Dg, Dg)> = (0..=nb)
                .map(|i| {
                    let (av, th, k, b0) = (acs[own(i)].0.avk, dg(), i / nb, dg());
                    let o =
                        ins.get(i).cloned().unwrap_or_else(|| Note { ak: hx("ak", &[&av, &b0]), be: b0, ..note([3, 30][k], 0) });
                    let be = if i < ni { o.be } else { dg() };
                    let al = if i < ni {
                        hx("sp", &[&th, &o.cm()])
                    } else if k == 0 {
                        hx("ou", &[&th, &o.rcm, &o.pk(), &nw(3)])
                    } else {
                        hx("fm", &[&fmw(30, 25, x), &hx("fb", &[&o.pk(), &o.rcm])])
                    };
                    let au = hx("ak", &[&av, &be]);
                    let w = hx(["rk", "fcw"][k], &[&al, &au]);
                    (
                        if i < ni { o } else { Note { psi: w, e: x, ..o } },
                        th,
                        Link { kind: k as u64, below: Z, x: al, beta: be },
                        au,
                        w,
                    )
                })
                .collect();
            let vb = (3 * (2 * ni as i64 - nb as i64) - 30) as u64;
            let id = idf(vb, m);
            let tx = txid(&it[..nb].iter().map(|y| y.4).collect::<Vec<_>>(), &it[nb].4, vb, &id);
            let m = sigh(&tx);
            for y in &mut it[ni..] {
                y.0.psi = tx
            }
            let (f, net) = (&it[nb], |s: usize, e: usize| 3 * (2 * e.min(ni).saturating_sub(s) as i64 - (e - s) as i64));
            let b = Body {
                rk: it[..nb].iter().map(|y| y.4).collect(),
                fcw: f.4,
                tg: it[..nb]
                    .iter()
                    .enumerate()
                    .map(|(i, y)| if i < ni { [y.0.nf(x), y.0.nf(x + 1)] } else { [y.0.cm(), y.0.pad(&y.4)] })
                    .collect(),
                chg: Note { v: 10, rcm: cgr(&f.0.rcm, x), ..f.0.clone() }.cm(),
                vb: (net(0, nb) - 30) as u64,
                m,
                t: tx,
                id,
            };
            let (d, o) = (b.d(x), it[ni..nb].iter().map(|y| y.0.clone()).collect::<Vec<_>>());
            let merge = |mut v: Vec<(O, usize, usize)>| {
                while v.len() > 1 {
                    v = v
                        .chunks(2)
                        .map(|q| {
                            if q.len() == 1 {
                                q[0].clone()
                            } else {
                                let (s, t, e) = (q[0].1, q[0].2, q[1].2);
                                (
                                    if fits(t - s, e - t) {
                                        go("ActSum", &q[0].0, &q[1].0, lists(&d[s..e], &d[s..t], &d[t..e], u()))
                                    } else {
                                        sum(
                                            2,
                                            &q[0].0,
                                            &q[1].0,
                                            [&d[s..t], &d[t..e]],
                                            &d[s..e],
                                            Bw::default(),
                                            hd(
                                                ACTS,
                                                [net(s, e) as u64, 255 * (net(s, e) < 0) as u64, 0],
                                                [Z, hw(&q[0].0.h, 1), name(ACT, &d[s..e]), Z, Z],
                                            ),
                                        )
                                    },
                                    s,
                                    e,
                                )
                            }
                        })
                        .collect()
                }
                v
            };
            let sp = |i: usize| {
                let (s, b) = (go("NoteStart", n, n, dw(ins[i].d4().to_vec(), vec![3])), born(&ins[i]));
                (go("LiveOpen", &s, n, Wt { m: vec![b.0], ..dw(vec![b.1], vec![x]) }), s)
            };
            let cells = nv("CELL", 0) == 1;
            let (ni0, ni, nb0) = (ni, ni * !cells as usize, nb * !cells as usize);
            let cl: Vec<_> = (0..nb - nb0)
                .step_by(16)
                .map(|s| {
                    let (e, mut o) = (nb.min(s + 16), n.clone());
                    for t in (s..e).step_by(4).rev() {
                        let z = t..e.min(t + 4);
                        let (mut dd, mut nn): (Vec<Dg>, Vec<u64>) = (
                            z.clone()
                                .flat_map(|i| {
                                    let y = &it[i];
                                    [y.3, y.0.nk, y.0.rcm, y.0.pk(), y.0.psi, if i < ni0 { born(&y.0).1 } else { Z }, y.1]
                                })
                                .collect(),
                            z.clone().flat_map(|_| [3, x]).collect(),
                        );
                        dd.resize(28, Z);
                        nn.resize(8, 0);
                        nn.extend(z.clone().map(|i| 1 + (i >= ni0) as u64));
                        o = go(
                            ["Cell", "CellA"][(o.d > 0) as usize],
                            &o,
                            n,
                            Wt {
                                m: [open(&Z)]
                                    .into_iter()
                                    .chain(z.clone().map(|i| if i < ni0 { born(&it[i].0).0 } else { Mem::default() }))
                                    .collect(),
                                x: [d[z.end..e].to_vec(), vec![]],
                                ..dw(dd, nn)
                            },
                        )
                    }
                    (o, s, e)
                })
                .collect();
            let v = merge(
                (0..ni)
                    .step_by(2)
                    .map(|i| {
                        if i + 1 < ni {
                            (
                                go(
                                    "SpendTwo",
                                    &sp(i).0,
                                    &sp(i + 1).0,
                                    dw(
                                        [&ins[i].d4()[..], &[Z, it[i].1], &ins[i + 1].d4(), &[Z, it[i + 1].1]].concat(),
                                        vec![3, x, 3, x],
                                    ),
                                ),
                                i,
                                i + 2,
                            )
                        } else {
                            let s = sp(i);
                            (
                                go(
                                    "SpendRoot",
                                    &go("SpendAttach", &s.0, &s.1, u()),
                                    n,
                                    lists(&d[i..i + 1], &[], &[], dw(vec![ins[i].ak, ins[i].nk, it[i].1], vec![])),
                                ),
                                i,
                                i + 1,
                            )
                        }
                    })
                    .collect(),
            );
            let w = merge(
                (ni..nb0)
                    .map(|i| {
                        (
                            go(
                                "OutputRoot",
                                &go("OutputAttach", n, n, dw(vec![Z, Z, it[i].0.rcm, Z, it[i].0.pk()], vec![3])),
                                n,
                                lists(&d[i..i + 1], &[], &[], dw(vec![it[i].1, it[i].3, Z, Z, a], vec![])),
                            ),
                            i,
                            i + 1,
                        )
                    })
                    .collect(),
            );
            let v =
                merge(v.into_iter().map(|y| (go("LiftAct", &y.0, n, lw(&hw(&y.0.h, 1))), y.1, y.2)).chain(w).chain(cl).collect());
            let ni = ni0;
            let mut bun = if nb < cap && !all {
                go(
                    "FeeJoin",
                    &v[0].0,
                    n,
                    lists(&d, &d[..nb], &[], dw(vec![f.0.pk(), f.0.rcm, f.3], vec![30, 20, b.vb, x, x, 25])),
                )
            } else {
                sum(
                    4,
                    &v[0].0,
                    n,
                    [&d[..nb], &[]],
                    &d,
                    Bw { cells: vec![vec![f.0.pk(), f.0.rcm, f.3, [30, 20, b.vb, x], [x, 25, 0, 0], tx]], ..Default::default() },
                    hd(BUN, [0; 3], [Z, a, name(ACT, &d), Z, Z]),
                )
            };
            phase(&format!("{ni} spends, {no} outputs, before approval"), &bun);
            for (t, [fv, fm, fb], ok) in [
                (x, [30, 30, 30], true),
                (x - 1, [30; 3], false),
                (ELAST, [90, 20, 90], true),
                (ELAST + 1, [30; 3], false),
                (x, [30, 31, 30], false),
                (x, [30, 19, 30], false),
                (x, [19; 3], false),
                (x, [90, 30, 30], false),
                (x, [MAXV + 1, 30, MAXV + 1], false),
            ] {
                let vb = b.vb.wrapping_add(30).wrapping_sub(fb);
                let fcw = hx("fcw", &[&hx("fm", &[&fmw(fv, fm, t), &hx("fb", &[&f.0.pk(), &f.0.rcm])]), &f.3]);
                let y = Body {
                    fcw,
                    vb,
                    chg: Note { v: fv.wrapping_sub(20), psi: tx, rcm: cgr(&f.0.rcm, x), ..f.0.clone() }.cm(),
                    ..b.clone()
                }
                .d(x);
                let w = Bw {
                    l: v[0].0.h.to_vec(),
                    m: 4,
                    i: [d[..nb].to_vec(), vec![]],
                    o: [y, vec![]],
                    cells: vec![vec![f.0.pk(), f.0.rcm, f.3, [fv, 20, vb, x], [t, fm, 0, 0], tx]],
                    ..Default::default()
                };
                if ok {
                    assert!(both("ga", &rt(&[&v[0].0, n]), &w).is_some())
                } else {
                    bad("emax or fold", "ga", &[&v[0].0, n], &w)
                }
            }
            let (mut gs, ra, mut l): (Vec<usize>, _, _) = ((0..ng).collect(), b.a(), d.clone());
            gs.sort_by_key(|j| le4(&hx("on", &[&acs[*j].0.avk, &m])));
            for j in gs {
                let ((y, k), mut c, mut lk, mut r) = (&acs[j], c0(), vec![], vec![]);
                for i in (0..=nb).filter(|i| own(*i) == j) {
                    lk.push(Link { below: c, ..it[i].2.clone() });
                    r.push(ra[i]);
                    c = hx("c", &[&c, &nw(it[i].2.kind), &it[i].4])
                }
                lk.reverse();
                r.reverse();
                let (av, o, nl, short, mut au) =
                    (y.avk, hx("on", &[&y.avk, &m]), CH << ws, lk.len() <= CH && nv("LONG", 0) == 0, n.clone());
                let small = nv("SMALL", 0) == 1;
                if small && short && ng == 1 {
                    let s = rel(
                        &bun,
                        &Rl {
                            s: Sw {
                                m,
                                c,
                                h: bun.h,
                                l: d.clone(),
                                y: b.all(x),
                                links: lk,
                                sig: k[0].sign(&hx("msg", &[&m, &c, &av])),
                                ..y.wit(0)
                            },
                            ..Default::default()
                        },
                        st(&a, &[b.word(x)]),
                    );
                    phase("1 group, after approval", &s);
                    mine(&s, &mut [&mut Plan { b, d, n: vec![], c: Z, lk: vec![], o: Default::default(), e: x }]);
                    return it[ni..nb].iter().map(|y| y.0.clone()).collect();
                }
                for i in 0..y.t {
                    let (e, w) = (short && i + 1 == y.t, y.wit(i as usize));
                    au = run(
                        "sg",
                        &[&au],
                        &Sw {
                            m,
                            c,
                            on: (i > 0) as u64,
                            h: if i > 0 { au.h } else { w.h },
                            p1: i,
                            left: y.t - i,
                            links: if e { lk.clone() } else { vec![] },
                            sig: k[i as usize].sign(&hx("msg", &[&m, &c, &av])),
                            ..w
                        },
                        hd(
                            AUTHS,
                            [0; 3],
                            [
                                Z,
                                Z,
                                name(ACT, &r[..e as usize * r.len()]),
                                if e { Z } else { hx("as", &[&av, &m, &c, &[i + 1, y.t - i - 1, 0, 0]]) },
                                o,
                            ],
                        ),
                    )
                }
                let (mut old, mut dp) = (vec![], 0);
                if small && !short {
                    for (i, z) in lk.chunks(5).enumerate() {
                        let end = z.last().unwrap().below;
                        au = go(
                            "AuthWalk",
                            &au,
                            n,
                            lists(
                                &r[..5 * i + z.len()],
                                &r[..5 * i],
                                &[],
                                dw(
                                    [vec![av, m, c], z.iter().flat_map(|l| [l.below, l.x, l.beta]).collect()].concat(),
                                    [
                                        vec![y.t, (i > 0) as u64, z.len() as u64, (end == c0()) as u64],
                                        z.iter().map(|l| l.kind).collect(),
                                    ]
                                    .concat(),
                                ),
                            ),
                        );
                        c = end
                    }
                }
                let short = short || small;
                if !short {
                    for (i, z) in lk.chunks(nl).enumerate() {
                        let end = z.last().unwrap().below;
                        let w = Kw {
                            h: au.h,
                            q: [av, m, c],
                            p1: y.t,
                            from: (i > 0) as u64,
                            done: (end == c0()) as u64,
                            links: z.to_vec(),
                            old,
                            at: i,
                            dp: [dp, lg(i + 1)],
                        };
                        let f = |s: &str, e: &dyn Fn(&mut Kw)| {
                            let mut v = w.clone();
                            e(&mut v);
                            bad(s, "wk", &[&au], &v)
                        };
                        f("end bit", &|v| v.done ^= 1);
                        f("start bit", &|v| v.from ^= 1);
                        f("link skipped", &|v| {
                            v.links.remove(0);
                        });
                        f("kind", &|v| v.links[0].kind ^= 1);
                        f("other owner", &|v| v.links[0].beta[0] ^= 1);
                        f("other m", &|v| v.q[1][0] ^= 1);
                        f("place", &|v| v.at ^= 1);
                        if i > 0 {
                            f("old roots dropped", &|v| v.old.clear())
                        }
                        dp = lg(i + 1);
                        let lv = levels(&r[..i * nl + z.len()], ws + dp);
                        au = run(
                            "wk",
                            &[&au],
                            &w,
                            hd(
                                AUTHS,
                                [0; 3],
                                [
                                    Z,
                                    Z,
                                    hx("list", &[&[ACT, (ws + dp) as u64, 0, 0], &lv[ws + dp][0]]),
                                    if end == c0() { Z } else { hx("aw", &[&av, &m, &end]) },
                                    o,
                                ],
                            ),
                        );
                        (c, old) = (end, lv[ws].clone())
                    }
                }
                let t = sorted([&l[..], &r].concat());
                if small {
                    println!("join fits a small step: {}", fits(l.len(), r.len()))
                }
                bun = if short && fits(l.len(), r.len()) {
                    go("AuthJoin", &bun, &au, lists(&t, &l, &r, u()))
                } else {
                    sum(
                        3,
                        &bun,
                        &au,
                        [&l, &r],
                        &t,
                        Bw { d: [0, !short as u64 * (ws + dp + 1) as u64, 0, 0], ..Default::default() },
                        hd(BUN, [0; 3], [Z, a, name(ACT, &t), o, Z]),
                    )
                };
                l = t
            }
            let s = rel(&bun, &Rl { md: 1, s: Sw { h: bun.h, ..filler() }, ..Default::default() }, st(&a, &[b.word(x)]));
            phase(&format!("{ng} groups, after approval"), &s);
            mine(&s, &mut [&mut Plan { b, d, n: vec![], c: Z, lk: vec![], o: Default::default(), e: x }]);
            o
        };
        let o = big(&[], nv("BIG", 0));
        if nv("SPEND", 0) > 0 {
            big(&o[..nv("SPEND", 0)], nv("OUT", 0));
        }
        if nv("ONLY", 0) == 1 {
            return fin();
        }
    }
    // same epoch: an output and the change are spent
    until(20);
    let (a, x) = now();
    let i = [&ya.o[0], &ya.o[2]];
    em.set(ELAST - x);
    let (mut yu, mut yb) = (plan(&[], 0, [70, 80], 0, x, [Z; 2]), plan(&i, 0, [500, 380], 0, x, i.map(|x| born(x).1)));
    em.set(1); /* both undated */
    let again = |y: &Plan, e: u64, tg: Vec<[Dg; 2]>| Body {
        tg,
        chg: Note { rcm: cgr(&y.d[21], e), ..y.o[2].clone() }.cm(),
        ..y.b.clone()
    };
    let dep = |y: &Plan, e: u64| Rl {
        md: 3,
        lift: 3,
        inp: [2, 2, 0, 0],
        s: Sw { y: again(y, e, y.b.tg.clone()).all(e), ..sw(y, 0, 0) },
        a: open(&Z),
        d: so(y).0,
        n: {
            let mut v = so(y).1;
            v[11] = e;
            v
        },
        ..Default::default()
    };
    more.set(true);
    mine(&rel(n, &dep(&yu, x), st(&a, &[yu.b.word(x)])), &mut [&mut yu]);
    more.set(false);
    let inr = |y: &Plan, i: [&Note; 2], a, k| Rl {
        md: 3,
        lift: 3,
        inp: [1, 1, 2, 2],
        s: sw(y, a, k),
        a: open(&Z),
        d: sl(y).0,
        n: sl(y).1,
        new: a4(i.map(|x| born(x).0)),
        ..Default::default()
    };
    let sb = {
        let bun = go("PayNew", n, n, pw(&yb, [None; 2], i));
        phase("new notes, before approval", &bun);
        let s = rel(&bun, &join(&bun, &yb), st(&a, &[yb.b.word(x)]));
        phase("after approval", &s);
        let mut w = pw(&yb, [None; 2], i);
        w.n[4] += 1;
        no("mint", "PayNew", n, n, w);
        ph.take();
        s
    };
    mine(&sb, &mut [&mut yb]);
    until(30);
    let (a, x) = now();
    let i = [&ya.o[1], &yb.o[0]];
    let mut yc = plan(&i, 0, [600, 570], 1, x, i.map(|x| born(x).1));
    let s = rel(n, &inr(&yc, i, 0, 0), st(&a, &[yc.b.word(x)]));
    phase("new notes, pay inside the release", &s);
    {
        let y = plan(&[], 0, [5, 6], 0, x, [Z; 2]);
        let mut w = Rl { inp: [2, 2, 0, 0], d: so(&y).0, n: so(&y).1, ..inr(&y, i, 0, 0) };
        let t = rel(n, &w, st(&a, &[y.b.word(x)]));
        phase("deposit inside the release", &t);
        bad("first slot idle", "r", &[n], &Rl { inp: [0, 0, 2, 2], ..inr(&y, i, 0, 0) });
        w.n[4] = 7;
        w.n[10] = w.n[10].wrapping_add(7);
        w.s.y = Body { vb: w.n[10], ..y.b.clone() }.all(x);
        bad("idle input with value", "r", &[n], &w);
        for (t, f, ok) in [
            (0, [30; 3], true),
            (!0, [30; 3], false),
            (ELAST - x, [MAXV, 20, MAXV], true),
            (ELAST - x + 1, [30; 3], false),
            (1, [30, 31, 30], false),
            (1, [30, 19, 30], false),
            (1, [19; 3], false),
            (1, [90, 30, 30], false),
            (1, [MAXV + 1, 30, MAXV + 1], false),
        ] {
            em.set(t);
            fw.set(f);
            let y = plan(&i, 0, [600, 570], 1, x, i.map(|x| born(x).1));
            em.set(1);
            fw.set([30, 25, 30]);
            let (v, w) = (inr(&y, i, 0, 0), wt("PayNew", n, n, pw(&y, [None; 2], i)));
            if ok {
                assert!(both("r", &[Z], &v).is_some() && both("p", &[Z; 2], &w).is_some())
            } else {
                bad("emax or fold", "r", &[n], &v);
                bad("emax or fold", "p", &[n, n], &w)
            }
        }
    }
    if neg {
        let mut w = inr(&yc, i, 0, 0);
        w.s = Sw { y: yc.b.d(x), ..filler() };
        bad("pay unsigned", "r", &[n], &w);
        w = inr(&yc, i, 0, 0);
        w.lift = 0;
        bad("free anchor", "r", &[n], &w)
    }
    mine(&s, &mut [&mut yc]);
    {
        let (a, x) = now();
        let i = [&ya.o[0], &yb.o[1]];
        let y = plan(&i, 0, [1, 1], 0, x, [Z; 2]);
        assert!(ch.borrow().admits(&a, &y.b.tgs()).is_none());
        println!("second spend inside the window: refused by the validator")
    }
    if nv("SEAM", 1) == 1 {
        let sec = go("NoteStart", n, n, dw(yc.o[2].d4().to_vec(), vec![10]));
        let (z, e0) = (&yc.o[2], x);
        let b = born(z);
        let sp = go("LiveOpen", &sec, n, Wt { m: vec![b.0], ..dw(vec![b.1], vec![x]) });
        until(4095);
        let sp = go("LiftLive", &sp, n, lw(&hw(&sp.h, 1)));
        ph.take();
        let over = pool.pop().map(|y| {
            wait.set(4096 + 5);
            let o = shape(&[(y.clone(), None, None)], 1, true, "");
            println!("mined over the seam");
            (y, o)
        });
        until(2 * 4096 + 1030);
        let (a, x) = now();
        assert!(x == e0 + 2);
        println!("two seams later; files of {} and {} words", ch.borrow().files[0].z.len() - 2, ch.borrow().files[1].z.len() - 2);
        let hs = |e: u64| ch.borrow().file(e - 1).hi();
        let sph = |x: &Note, e| hd(LIVE, [e, 0, 0], [Z, hs(e), x.cm(), Z, Z]);
        let sy = |k: &O, w: &Gw, h: Hd| {
            if neg {
                vary(w, &h, &ct, &|v| both("sync", &rt(&[k]), v))
            }
            run("sync", &[k], w, h)
        };
        assert!(rows(&g, "sync", &[Z], &yw(&ya.o[0], e0, x)).is_none());
        println!("second spend after the seams: no gap, sync refused");
        bad("refiling past emax", "r", &[n], &dep(&ya, x));
        {
            let b = again(&yu, x, yu.b.tg.clone());
            let s = rel(n, &dep(&yu, x), st(&a, &[b.word(x)]));
            let w = run("wrap", &[&s], &(), s.h);
            let ok = |b: &Body| st(&a, &[b.seen().word(x)]) == w.h;
            let (f, z) = (Body { id: dg(), ..b.clone() }, Body { id: Z, ..b.clone() });
            assert!(
                ch.borrow().admits(&a, &b.tgs()).is_some()
                    && ok(&b)
                    && !c1(&b)
                    && c1(&f)
                    && !ok(&f)
                    && !c1(&z)
                    && !ok(&z)
                    && !c1(&Body { vb: !19, ..z })
            );
            println!("undated deposit built again past the window: same id refused (used), fresh id refused (other header), no id refused (both); no fee and no id refused");
            let i = [&ya.o[0], &ya.o[2]];
            let b = again(&yb, x, [&i.map(|y| [y.nf(x), y.nf(x + 1)])[..], &yb.b.tg[2..]].concat());
            let mut v = Rl {
                inp: [3, 3, 2, 2],
                s: Sw { y: b.all(x), ..sw(&yb, 0, 0) },
                old: a4(i.map(|y| yw(y, e0, x))),
                new: a4([0, 1].map(|_| Mem { jn: open(&hs(x)).up, ..Default::default() })),
                ..inr(&yb, i, 0, 0)
            };
            v.n[11] = x;
            assert!(both("r", &[Z], &v).is_none());
            bad("spent bundle again", "r", &[n], &v);
            assert!(ch.borrow().admits(&hw(&sb.h, 1), &yb.b.tgs()).is_none() && cgr(&Z, x) != cgr(&Z, e0));
            println!("undated spent bundle past the window: no gap, unprovable; its old stamp: anchor too old; an action-free bundle files another zero note each epoch");
            ph.take();
        }
        let i = [&yb.o[1], &yb.o[2]];
        let k0 = sy(n, &yw(i[0], e0, x), sph(i[0], x));
        let k1 = sy(n, &yw(i[1], e0, e0 + 1), sph(i[1], e0 + 1));
        let w1 = Gw { on: 1, h: k1.h, ..yw(i[1], e0 + 1, x) };
        let k2 = sy(&k1, &w1, sph(i[1], x));
        phase("sync of two notes (one in two steps)", &k2);
        if neg {
            bad("spent", "sync", &[n], &yw(&ya.o[0], e0, x));
            bad("birth epoch unread", "sync", &[n], &yw(i[0], e0 + 1, x));
            let f = Note { e: e0, ..note(5, 0) };
            bad("invented note", "sync", &[n], &yw(&f, e0, x));
            bad("other note's child", "sync", &[&k1], &Gw { on: 1, h: k1.h, ..yw(i[0], e0 + 1, x) });
            bad("epoch read twice", "sync", &[&k1], &Gw { on: 1, h: k1.h, ..yw(i[1], e0, x) });
            let mut w = yw(i[0], e0, x);
            w.g.swap(0, 1);
            bad("order", "sync", &[n], &w);
            w = yw(&ya.o[0], e0, x);
            let c = ch.borrow();
            let mut t = ya.o[0].nf(e0);
            t[0] -= 1;
            w.g[0] = c.file(e0).gap(&t);
            bad("gap below", "sync", &[n], &w);
            w = yw(&f, e0, e0);
            w.b.z[0] = f.cm();
            bad("birth, no read", "sync", &[n], &w)
        }
        let mut yd = plan(&i, 0, [200, 160], 0, x, [Z; 2]);
        let bun = go("PaySynced", &k0, &k2, pw(&yd, [Some(&k0), Some(&k2)], i));
        phase("synced notes, before approval", &bun);
        no("not synced to the anchor", "PaySynced", &k0, &k1, pw(&yd, [Some(&k0), Some(&k1)], i));
        no("old note as new", "PayMix", &k0, n, pw(&yd, [Some(&k0), None], i));
        {
            let d = yd.b.d(x);
            let two = go("SpendTwo", &k0, &k2, dw(yd.d[..12].to_vec(), yd.n[..4].to_vec()));
            let t2 = go("LiftAct", &two, n, lw(&hs(x)));
            let (w, h) = (
                |k: &O, md, lift, inp: [usize; 2]| {
                    let inp = inp.map(|j| j + (j > 1) as usize);
                    let mut v = Rl {
                        md,
                        lift,
                        inp: [inp[0], inp[1], 2, 2],
                        s: Sw { h: k.h, l: d[..2 * (md == 5) as usize].to_vec(), ..sw(&yd, 0, 0) },
                        a: open(&hs(x)),
                        d: sl(&yd).0,
                        n: sl(&yd).1,
                        new: a4([0, 1].map(|_| Mem { jn: open(&hs(x)).up, ..Default::default() })),
                        old: a4([yw(i[0], e0 + 1, x), yw(i[1], e0, x)]),
                        ..Default::default()
                    };
                    if md == 5 {
                        (v.n[0], v.n[2], v.old) = (0, 0, Default::default())
                    }
                    v
                },
                st(&a, &[yd.b.word(x)]),
            );
            rel(&two, &w(&two, 5, 1, [0, 0]), h);
            rel(&t2, &w(&t2, 5, 2, [0, 0]), h);
            bad("Act not lifted", "r", &[&two], &w(&two, 5, 0, [0, 0]));
            {
                let (mut dd, mut nn) = so(&yd);
                dd.truncate(14);
                nn.truncate(4);
                nn.extend([0, 0, 0, 0, 2, 2]);
                let v = Wt { d: dd, n: nn, x: [d[..2].to_vec(), vec![]], ..lw(&hs(x)) };
                let c = go("CellA", &two, n, v.clone());
                assert!(hw(&c.h, 1) == a && c.h[1..3] == [yd.b.vb + 30, 0]);
                no("Act not lifted", "CellA", &two, n, Wt { up: vec![], ..v.clone() });
                no("child list dropped", "CellA", &two, n, Wt { x: Default::default(), ..v.clone() });
                no("list without child", "Cell", n, n, v)
            }
            pass(&t2);
            pass(&bun);
            {
                let (e, at) = (hs(x), Mem { kind: 1, ..open(&Z) });
                let b = go("PaySynced", &k0, &k2, Wt { m: vec![at.clone()], ..dw(yd.d.clone(), yd.n.clone()) });
                assert!(hw(&b.h, 1) == e && ch.borrow().admits(&e, &[]).is_some());
                let he = st(&e, &[yd.b.word(x)]);
                let s = rel(&two, &Rl { a: at.clone(), ..w(&two, 5, 2, [0, 0]) }, he);
                {
                    rel(&k0, &Rl { a: at.clone(), ..w(&k0, 6, 3, [3, 2]) }, he);
                    let k = go("LiftLive", &k0, n, lw(&e));
                    rel(&k, &w(&k, 6, 3, [3, 2]), h);
                }
                let f = Mem { kind: 1, ch: vec![Z, dg(), at.ch[2]], ..open(&e) };
                bad("path to a free target", "r", &[&two], &Rl { a: f.clone(), ..w(&two, 5, 1, [0, 0]) });
                bad("free target", "r", &[&k0], &Rl { a: f.clone(), ..w(&k0, 6, 3, [3, 2]) });
                no("free target", "LiftAct", &two, n, Wt { m: vec![f.clone()], ..lw(&e) });
                no("free target", "PaySynced", &k0, &k2, Wt { m: vec![f.clone(); 3], ..dw(yd.d.clone(), yd.n.clone()) });
                {
                    let v = |m: &Mem| Ww {
                        kids: (0..WR.k).map(|i| Kid { h: s.h, on: i == 0, l: vec![yd.b.word(x)], m: m.clone() }).collect(),
                        y: vec![yd.b.word(x)],
                    };
                    let k = vec![&s; WR.k];
                    assert!(both("wr", &rt(&k), &v(&at)) == Some(hroot(&he)));
                    bad("free target", "wr", &k, &v(&f))
                }
            }
            {
                rel(&k0, &w(&k0, 6, 3, [3, 2]), h);
                let k = sy(n, &yw(i[0], e0, e0 + 1), sph(i[0], e0 + 1));
                rel(&k, &w(&k, 6, 3, [4, 2]), h);
                bad("other note's Live", "r", &[&k2], &w(&k2, 6, 3, [3, 2]))
            }
            assert!(
                go(
                    "PayAct",
                    &two,
                    n,
                    lists(&d, &d[..2], &[], Wt { d: yd.d[12..].to_vec(), n: yd.n[4..].to_vec(), ..lw(&hs(x)) })
                )
                .h == bun.h
            );
            ph.take();
        }
        let sd = rel(&bun, &join(&bun, &yd), st(&a, &[yd.b.word(x)]));
        phase("after approval", &sd);
        mine(&sd, &mut [&mut yd]);
        {
            go("LiftBun", &bun, n, lw(&a));
            go("IdStamp", &sd, n, u());
            let (f, au) = (note(0, 0), dg());
            let fcw = hx("fcw", &[&hx("fm", &[&fmw(0, 0, x), &hx("fb", &[&f.pk(), &f.rcm])]), &au]);
            let r = hx("fee", &[&fcw, &Z, &Note { psi: TX.get(), rcm: cgr(&f.rcm, x), ..f.clone() }.cm(), &Z, &nw(x), &TX.get()]);
            go("FeeStart", n, n, lists(&[r], &[], &[], dw(vec![f.pk(), f.rcm, au, Z, a], vec![0, 0, 0, x, x])));
            let (av, m) = (ac[0].avk, yd.b.m);
            let s = run(
                "sg",
                &[n],
                &Sw { links: vec![], ..sw(&yd, 0, 0) },
                hd(AUTHS, [0; 3], [Z, Z, name(ACT, &[]), hx("as", &[&av, &m, &yd.c, &nw(1)]), hx("on", &[&av, &m])]),
            );
            go(
                "AuthWalk",
                &s,
                n,
                lists(
                    &yd.b.a(),
                    &[],
                    &[],
                    dw(
                        [vec![av, m, yd.c], yd.lk.iter().flat_map(|l| [l.below, l.x, l.beta]).collect()].concat(),
                        vec![1, 0, 5, 1, 1, 0, 0, 0, 0],
                    ),
                ),
            );
            ph.take();
        }
        if let Some((y, o)) = over {
            assert!(
                o[0].e == e0 + 1
                    && rows(&g, "sync", &[Z], &yw(&y, e0, e0 + 1)).is_some()
                    && rows(&g, "sync", &[Z], &yw(&y, e0, x)).is_none()
            );
            shape(
                &o.into_iter()
                    .map(|y| {
                        let w = yw(&y, e0 + 1, x);
                        (y, None, Some(w))
                    })
                    .collect::<Vec<_>>(),
                1,
                true,
                "",
            );
            println!("its outputs spent; its input has no gap in the epoch of the block")
        }
        if !pool.is_empty() {
            for (i, o) in [(1, 3), (2, 2), (3, 1), (1, 7), (2, 6), (3, 5), (3, 9)] {
                let v: Vec<_> = pool
                    .drain(..i)
                    .map(|y| {
                        let k = run("sync", &[n], &yw(&y, e0, x), sph(&y, x));
                        (y, Some(k), None)
                    })
                    .collect();
                ph.take();
                shape(&v, o, true, "");
            }
            let v: Vec<_> = pool
                .drain(..2)
                .map(|y| {
                    let w = yw(&y, e0, x);
                    (y, None, Some(w))
                })
                .collect();
            shape(&v, 1, true, "");
        }
        // 2 of 3, old notes read inside the release
        let (a, i) = (now().0, [&yc.o[0], &yc.o[1]]);
        let mut ye = plan(&i, 1, [1000, 140], 0, x, [Z; 2]);
        let on = hx("on", &[&ac[1].avk, &ye.b.m]);
        let au = run(
            "sg",
            &[n],
            &Sw { links: vec![], ..sw(&ye, 1, 0) },
            hd(AUTHS, [0; 3], [Z, Z, name(ACT, &[]), hx("as", &[&ac[1].avk, &ye.b.m, &ye.c, &[1, 1, 0, 0]]), on]),
        );
        let last = |k| {
            let w = inr(&ye, i, 1, k);
            Rl {
                md: 4,
                inp: [3, 3, 2, 2],
                s: Sw { h: au.h, p1: 1, ..w.s.clone() },
                old: a4(i.map(|y| yw(y, e0, x))),
                new: a4([0, 1].map(|_| Mem { jn: open(&hs(x)).up, ..Default::default() })),
                ..w
            }
        };
        let (we, a_e) = (ye.b.word(x), a);
        let se = {
            let s = rel(&au, &last(2), st(&a, &[we]));
            phase("2 of 3, old notes read inside the release", &s);
            bad("same signer twice", "r", &[&au], &last(0));
            let mut w = last(2);
            w.old[1].g.pop();
            bad("last epoch unread", "r", &[&au], &w);
            s
        };
        // served: reads on values only; then one served and one new note
        until(3 * 4096 - 1000);
        let (a, gp) = (now().0, |e| ch.borrow().file(e).gap(&z.nf(e)));
        let seg = |s: u64, t: u64| {
            hd(SEG, [s, t, 0], [gp(s).lo, hs(t), (s..t).fold(hx("s0", &[&nw(s)]), |c, e| hx("sq", &[&c, &z.nf(e)])), Z, Z])
        };
        let yi = |e| Wt { m: vec![gm(&gp(e))], ..dw(vec![z.nf(e), gp(e).lo], vec![e]) };
        let (g0, g1) = (go("ClearOpen", n, n, yi(e0)), sy(n, &Gw { g: vec![gp(e0 + 1)], ..Default::default() }, seg(e0 + 1, x)));
        phase("service, two reads", &g1);
        assert!(
            go("ClearExtend", &g0, n, yi(e0 + 1)).h
                == sy(&g0, &Gw { on: 1, h: g0.h, g: vec![gp(e0 + 1)], ..Default::default() }, seg(e0, x)).h
                && go("ClearJoin", &g0, &g1, dw(vec![z.nf(e0 + 1)], vec![])).h == seg(e0, x)
        );
        no("epoch twice", "ClearExtend", &g0, n, yi(e0));
        ph.take();
        let u0 = go("Bind", &g0, &sec, dw(vec![Z], vec![]));
        let s1 = go("OldLiveOpen", &u0, n, Wt { m: vec![gm(&yw(z, e0, e0).b)], ..u() });
        let k = go("LiveExtend", &s1, &go("Bind", &g1, &sec, dw(vec![Z], vec![])), u());
        phase("wallet over a service (+ NoteStart)", &k);
        no("a gap is no birth", "OldLiveOpen", &u0, n, Wt { m: vec![gm(&gp(e0))], ..u() });
        {
            let r = ch.borrow().file(e0).t.root();
            assert!(go("LiveCross", &go("Shut", &sp, n, dw(vec![r, gp(e0).lo], vec![])), &u0, u()).h == s1.h);
            no("not shut", "LiveCross", &sp, &u0, u())
        }
        let i = [z, &yd.o[0]];
        let mut yf = plan(&i, 0, [100, 80], 0, x, i.map(|x| born(x).1));
        let bun = go("PayMix", &k, n, pw(&yf, [Some(&k), None], i));
        let r: Vec<Dg> = yf.b.a().into_iter().rev().collect();
        let t = run("sg", &[n], &sw(&yf, 0, 0), hd(AUTHS, [0; 3], [Z, Z, name(ACT, &r), Z, hx("on", &[&ac[0].avk, &yf.b.m])]));
        let b = go("AuthJoin", &bun, &t, lists(&yf.b.all(x), &yf.b.d(x), &r, u()));
        let wf = yf.b.word(x);
        let sf = rel(&b, &Rl { md: 1, s: Sw { h: b.h, ..filler() }, ..Default::default() }, st(&a, &[wf]));
        ph.take();
        {
            assert!(
                go("JoinClose", &go("IdBun", &bun, n, u()), &go("IdAuths", &t, n, u()), lists(&yf.b.all(x), &yf.b.d(x), &r, u()))
                    .h
                    == go("Close", &b, n, lists(&[wf], &[], &[], u())).h
            );
            go(
                "IdAct",
                &go(
                    "SpendRoot",
                    &go("SpendAttach", &k, &sec, u()),
                    n,
                    lists(&yf.b.d(x)[..1], &[], &[], dw(vec![z.ak, z.nk, yf.d[5]], vec![])),
                ),
                n,
                u(),
            );
            let (l, f) = (
                hx("rl", &[&g0.h]),
                go("IdRange", &go("RangeJoin", &go("RangeStart", &g0, n, u()), &go("RangeEmpty", n, n, u()), u()), n, u()),
            );
            pass(&t);
            pass(&f);
            pass(&g1);
            bad(
                "Auths lifted",
                "r",
                &[&t],
                &Rl { md: 10, lift: 1, a: open(&a_e), s: Sw { h: t.h, ..filler() }, ..Default::default() },
            );
            assert!(
                go(
                    "RangeOpen",
                    &go("RangeSub", &f, n, dw(vec![l, Z], vec![0])),
                    n,
                    dw(g0.h.chunks(4).map(|q| q.try_into().unwrap()).collect(), vec![])
                )
                .h == g0.h
            );
            ph.take();
        }
        let y = sorted(vec![we, wf]);
        let m = pass(&go("LiftGather", &sf, &se, lists(&y, &[wf], &[we], lw(&a_e))));
        phase("lift + merge", &m);
        no("no lift", "Gather", &sf, &se, lists(&y, &[wf], &[we], u()));
        no("backwards", "LiftGather", &se, &sf, lists(&y, &[we], &[wf], lw(&a_e)));
        let c = rel(&m, &keep(&m, &y, &we), st(&a, &[we]));
        phase("cut to one", &c);
        go(
            "Gather",
            &c,
            &go("Gather1", &m, n, Wt { y: [vec![wf], vec![we]], ..lists(&[], &y, &[], u()) }),
            lists(&y, &[we], &[wf], u()),
        );
        ph.take();
        {
            let t = pass(&run(
                "im",
                &[&run(
                    "ga",
                    &[&c, &sf],
                    &Bw {
                        l: c.h.to_vec(),
                        r: sf.h.to_vec(),
                        b: 1,
                        i: [vec![we], vec![wf]],
                        o: [y.clone(), vec![]],
                        ..Default::default()
                    },
                    m.h,
                )],
                &(),
                m.h,
            ));
            phase("bulk gather + import + mask", &t)
        }
        bad("foreign word", "r", &[&sf], &keep(&sf, &y, &we));
        assert!(rel(&se, &Rl { lift: 1, a: open(&a_e), ..keep(&se, &[we], &we) }, c.h).h == go("LiftStamp", &se, n, lw(&a_e)).h);
        no("over a seam", "LiftStamp", &sa, n, lw(&a_e));
        ph.take();
        let m = {
            let ks: Vec<&O> = (0..WR.k).map(|i| [&se, &sf][i.min(1)]).collect();
            let w = Ww {
                kids: ks
                    .iter()
                    .enumerate()
                    .map(|(i, k)| Kid { h: k.h, on: i < 2, l: vec![[we, wf][i.min(1)]], m: open(&a_e) })
                    .collect(),
                y: y.clone(),
            };
            let mut v = w.clone();
            v.kids[0].m.up[1].0 ^= 1;
            bad("wide path", "wr", &ks, &v);
            let t = run("wr", &ks, &w, m.h);
            let t = run(
                "wc",
                &vec![&t; WC.k],
                &Ww {
                    kids: (0..WC.k).map(|i| Kid { h: t.h, on: i == 0, l: y.clone(), ..Default::default() }).collect(),
                    y: y.clone(),
                },
                m.h,
            );
            let t = pass(&run("imp", &[&run("dn", &[&t], &(), m.h)], &(), m.h));
            phase("wide twice + down + import + mask", &t);
            t
        };
        mine(&m, &mut [&mut ye, &mut yf]);
        println!("all payments mined, each checked from its bodies; shielded value {}", held.get())
    }
    // cold notes: files of which only the paths exist (depth FD)
    let ne = nv("COLD", 0) as u64;
    if ne > 0 {
        let i = [0, 1].map(|_| Note { e: FIRST, psi: dg(), ..note(50, 0) });
        let (mut lo, mut w) = (
            ch.borrow().files.first().map_or(ch.borrow().hist, |f| f.lo),
            [0, 1].map(|j| Gw { own: 1, d: i[j].d4(), v: 50, ..Default::default() }),
        );
        let mut los = vec![lo];
        for e in FIRST..FIRST + ne {
            let fin = dg();
            let mut v: Vec<Gap> = (0..4)
                .map(|j| {
                    let x = if j < 2 { i[j].nf(e) } else { i[j - 2].cm() };
                    let mut z = [x; 2];
                    z[0][1] -= (j < 2) as u64;
                    z[1][1] += 1;
                    Gap {
                        z,
                        up: (2..FD)
                            .map(|_| {
                                let s = dg();
                                (s[0] & 1, s)
                            })
                            .collect(),
                        lo,
                        e,
                        x,
                        fin,
                    }
                })
                .collect();
            let t = Tr::of(
                "yf",
                2,
                v.iter()
                    .map(|y| {
                        y.up.iter().fold(hx("yl", &[&y.z.concat()]), |a, s| {
                            if s.0 == 1 {
                                hx("yf", &[&s.1, &a])
                            } else {
                                hx("yf", &[&a, &s.1])
                            }
                        })
                    })
                    .collect(),
            );
            for j in 0..4 {
                v[j].up.extend(t.path(j))
            }
            for j in 0..2 {
                if e == FIRST {
                    w[j].b = v[2 + j].clone()
                }
                w[j].g.push(v[j].clone())
            }
            lo = shut(&lo, e, &t.root(), &fin);
            los.push(lo)
        }
        let (x, sp) = (FIRST + ne, Tr::of("ys", DS, vec![lo]));
        let am = Mem { ch: vec![dg(), lo, sp.root()], at: x as usize, up: sp.path(0), ..Default::default() };
        let a = hx("zb", &[&sp.root()]);
        println!("cold: {} B of leaves and paths a note", (ne as usize + 1) * 32 * (FD + 3));
        let k: Vec<O> = (0..2)
            .map(|j| {
                let (mut o, mut s) = (n.clone(), 0);
                while s < ne as usize {
                    let t = (s + SYNC).min(ne as usize);
                    let (v, id) = (Gw { on: (s > 0) as u64, h: o.h, g: w[j].g[s..t].to_vec(), ..w[j].clone() }, "sync");
                    if neg {
                        let k = &[&o];
                        vary(&v, &hd(LIVE, [FIRST + t as u64, 0, 0], [Z, los[t], i[j].cm(), Z, Z]), &ct, &|v| {
                            both(id, &rt(k), v)
                        });
                        let mut y = v.clone();
                        y.g.remove(0);
                        bad("first epoch unread", id, k, &y);
                        y = v.clone();
                        y.g.remove(1);
                        bad("epoch skipped", id, k, &y);
                        y = v.clone();
                        y.g[1] = w[1 - j].g[s + 1].clone();
                        bad("other gap", id, k, &y)
                    }
                    o = run(id, &[&o], &v, hd(LIVE, [FIRST + t as u64, 0, 0], [Z, los[t], i[j].cm(), Z, Z]));
                    s = t
                }
                phase(&format!("cold note, {ne} epochs"), &o);
                o
            })
            .collect();
        let y = plan(&[&i[0], &i[1]], 0, [40, 30], 0, x, [Z; 2]);
        let b = go("PaySynced", &k[0], &k[1], Wt { m: vec![am.clone(); 3], ..dw(y.d.clone(), y.n.clone()) });
        let s = rel(&b, &join(&b, &y), st(&a, &[y.b.word(x)]));
        phase("pay + release", &s);
        let y = plan(&[&i[0]], 0, [10, 10], 0, x, [Z; 2]);
        let s = rel(
            &k[0],
            &Rl {
                md: 6,
                lift: 3,
                inp: [4, 0, 2, 2],
                s: Sw { h: k[0].h, ..sw(&y, 0, 0) },
                a: am.clone(),
                d: sl(&y).0,
                n: sl(&y).1,
                new: a4([0, 1].map(|_| Mem { jn: am.up.clone(), ..Default::default() })),
                ..Default::default()
            },
            st(&a, &[y.b.word(x)]),
        );
        phase("one note, pay inside the release", &s)
    }
    fin()
}
