//! Hosts that follow the rule Fresh, with real lattice rows, an ideal hidden signer and ideal proofs of the page's moves.
use shifted_keys::{keccak::*, model::*, signer::*, wire::*, words::*};
use std::collections::{BTreeMap, BTreeSet};
const CH: Chain = Chain { net: 1, id: [0x11; 32] };
const LABEL: Word = [1; 32];
fn h(t: u64, w: &[&Word]) -> Word {
    CH.h(t, &w.iter().map(|w| &w[..]).collect::<Vec<_>>())
}
fn pair(x: &Word, y: &Word) -> Word {
    h(1031, &[x, y])
}
fn owe(x: &Word, d: &Word) -> Word {
    h(tag::OWE, &[x, d])
}
fn ok(n: u64, l: u64, m: &Word, a: &Word) -> Word {
    h(1030, &[&nums([n, l, 0, 0]), m, a])
}
fn clr(ak: &Word) -> Word {
    h(203, &[ak])
}
fn val(x: &[u8]) -> Word {
    CH.h(25, &[x])
}
fn auth(a: &Word, iota: &Word) -> Word {
    h(tag::ITEM, &[a, iota, &ZERO])
}
fn msg(iota: &Word) -> Word {
    h(tag::MSG, &[iota, &nums([0, 1, 0, 0])])
}
/// The ideal hidden signer: the relation is given sk.
fn pk(sk: &Word) -> Word {
    f("hidden-key", &[sk]).take()
}

#[derive(Clone, PartialEq)]
struct Proof {
    root: Word,
    anchor: u64,
    bytes: Vec<u8>,
}
fn public(root: &Word, anchor: u64) -> Vec<u8> {
    [*root, nums([anchor, 0, 0, 0])].concat()
}
#[derive(Clone)]
struct Count {
    n: u64,
    l: u64,
    m: Word,
    au: Word,
    t: u64,
    root: Word,
    hv: Word,
    pk: Word,
    y: Word,
    path: Path,
}
/// The moves of Definition 2. All but Value and Start act on the conditional words; Close makes a word true.
enum Move {
    Pair(Word, Word),
    Value(Vec<u8>, Value),
    Start(Count),
    Sign(Count, Option<Word>),
    Link(Count, Word, Word, Word, Word),
    Authorize(Count, Word, Open),
    Open(Word, Word),
    Split(Word, Word),
    Join(Word, Word),
    Add(Word),
    Drop(Word),
    Close(Word),
}
struct Step {
    steps: Vec<Proof>,
    links: Vec<(Word, Word, Vec<u8>)>,
    rows: Vec<(Word, Vec<u8>)>,
    moves: Vec<Move>,
}
struct World<'a> {
    p: &'a Params,
    step: Ideal<'a, Step>,
    link: Ideal<'a, Link>,
    row: Ideal<'a, (Word, Vec<u8>)>,
    off: Off<'a>,
    tip: std::cell::Cell<u64>,
}
fn run(l: &Ledger, x: &[u8], s: &Step) -> Option<()> {
    let need = |b: bool| b.then_some(());
    let anchor = u64::from_le_bytes(x[32..40].try_into().unwrap());
    need(s.steps.iter().all(|c| c.anchor <= anchor && Ideal::<()>::new(1, |_, _| false).verify(&public(&c.root, c.anchor), &c.bytes)))?;
    need(
        s.links.iter().all(|c| Ideal::<()>::new(2, |_, _| false).verify(&[c.0, c.1].concat(), &c.2))
            && s.rows.iter().all(|c| Ideal::<()>::new(3, |_, _| false).verify(&c.0, &c.1)),
    )?;
    let mut t: BTreeSet<Word> = s.steps.iter().map(|c| c.root).chain([ZERO]).collect();
    let (mut q, mut n, mut linked) = (t.clone(), BTreeSet::new(), false);
    let counted = |q: &BTreeSet<Word>, c: &Count| {
        let p = seat(&c.path) as u64;
        (c.n >= 1
            && c.l <= p
            && q.contains(&ok(c.n, c.l, &c.m, &c.au))
            && c.au == policy(&CH, c.t, &c.root, &c.hv)
            && climb(&CH, leaf(&CH, &[c.pk, c.y]), &c.path) == c.root)
            .then(|| ok(c.n - 1, p + 1, &c.m, &c.au))
    };
    for m in &s.moves {
        match m {
            Move::Pair(a, b) => {
                need(q.contains(a) && q.contains(b))?;
                q.insert(pair(a, b));
            }
            Move::Value(x, w) => {
                need(l.value(&CH, x, w))?;
                t.insert(val(x));
                q.insert(val(x));
            }
            Move::Start(c) => {
                need(c.t >= 1)?;
                let w = ok(c.t, 0, &c.m, &policy(&CH, c.t, &c.root, &c.hv));
                t.insert(w);
                q.insert(w);
            }
            Move::Sign(c, sk) => {
                need(pk(&(*sk)?) == c.pk)?;
                q.insert(counted(&q, c)?);
            }
            Move::Link(c, ak, kd, xi, iota) => {
                need(!linked && c.y == clr(ak) && s.links.iter().any(|e| e.0 == *ak && e.1 == *kd))?;
                linked = true;
                q.insert(counted(&q, c)?);
                n.insert(h(tag::DEBT, &[&h(tag::TX, &[&h(tag::COV, &[xi, &c.m]), iota]), kd]));
            }
            Move::Authorize(c, iota, o) => {
                need(q.contains(&ok(0, c.l, &c.m, &c.au)) && c.m == msg(iota) && o.os[0] == own(&CH, &c.au, &o.beta[0]))?;
                q.insert(auth(&o.word(&CH), iota));
            }
            Move::Open(x, d) => {
                need(q.contains(&owe(x, d)))?;
                q.insert(*x);
                n.insert(*d);
            }
            Move::Split(a, b) => {
                need(n.remove(&pair(a, b)))?;
                n.extend([*a, *b])
            }
            Move::Join(a, b) => {
                need(n.remove(a) && n.remove(b))?;
                n.insert(pair(a, b));
            }
            Move::Add(d) => {
                n.insert(*d);
            }
            Move::Drop(d) => {
                need(s.rows.iter().any(|r| r.0 == *d))?;
                n.remove(d);
            }
            Move::Close(x) => {
                need(q.contains(x) && n.len() < 2)?;
                t.insert(n.first().map_or(*x, |d| owe(x, d)));
            }
        }
    }
    need(t.contains(&x[..32]))
}
impl<'a> World<'a> {
    fn new(p: &'a Params, l: &'a Ledger, off: Off<'a>) -> World<'a> {
        World {
            p,
            off,
            tip: 0.into(),
            step: Ideal::new(1, |x, s| run(l, x, s).is_some()),
            link: Ideal::new(2, |x, w: &Link| w.holds(p) && x == [w.lk(p), p.kd(0, &w.key())].concat()),
            row: Ideal::new(3, |x, w: &(Word, Vec<u8>)| verify_debt_row(p, &w.1, &w.0).is_some_and(|r| x == debt(p, &r.0, &r.1))),
        }
    }
    fn proofs(&self) -> usize {
        self.step.count.get() + self.link.count.get() + self.row.count.get()
    }
    fn prove(&self, root: Word, s: Step) -> Option<Proof> {
        Some(Proof { bytes: self.step.prove(&public(&root, self.tip.get()), &s)?, root, anchor: self.tip.get() })
    }
    /// Check, for a riding form.
    fn check(&self, core: &Word, iota: &Word, f: &Form) -> bool {
        verify_debt_row(self.p, &f.1, iota)
            .is_some_and(|r| f.0.anchor == self.tip.get() && self.step.verify(&public(&owe(core, &debt(self.p, &r.0, &r.1)), f.0.anchor), &f.0.bytes))
    }
    fn dummy(&self, x: &mut Xof, iota: &Word) -> (Word, Vec<u8>) {
        let mut y = if self.off.has("fresh coins") { rng("stuck", 0) } else { shake256(&[&x.take::<64>()]) };
        let d = dummy(self.p, y.take(), Request::Debt { build: [7; 32], theta: y.take(), a: 0, kd: ZERO, m: y.take(), iota: *iota }).unwrap();
        let r = verify_debt_row(self.p, &d.row(), iota).unwrap();
        (debt(self.p, &r.0, &r.1), d.row())
    }
    /// Keyless: pays the given rows of a proof that owes the debts ds, and keeps the others.
    fn pay(&self, core: &Word, iota: &Word, pr: &Proof, ds: &[Word], rows: &[(Word, Vec<u8>)]) -> Option<Proof> {
        let leaves = rows.iter().map(|r| Some((r.0, self.row.prove(&r.0, &(*iota, r.1.clone()))?))).collect::<Option<Vec<_>>>()?;
        let mut moves = vec![Move::Open(*core, bundle(ds))];
        if ds.len() == 2 {
            moves.push(Move::Split(ds[0], ds[1]))
        }
        moves.extend(rows.iter().map(|r| Move::Drop(r.0)));
        moves.push(Move::Close(*core));
        let left: Vec<Word> = ds.iter().copied().filter(|d| rows.iter().all(|r| r.0 != *d)).collect();
        self.prove(if left.is_empty() { *core } else { owe(core, &left[0]) }, Step { steps: vec![pr.clone()], links: vec![], rows: leaves, moves })
    }
    fn dress(&self, x: &mut Xof, core: &Word, iota: &Word, bare: &Proof, kept: &mut Option<(Word, Vec<u8>)>) -> Form {
        let d = kept.clone().filter(|_| self.off.has("new dummy")).unwrap_or_else(|| self.dummy(x, iota));
        *kept = Some(d.clone());
        (
            self.prove(owe(core, &d.0), Step { steps: vec![bare.clone()], links: vec![], rows: vec![], moves: vec![Move::Add(d.0), Move::Close(*core)] })
                .unwrap(),
            d.1,
        )
    }
}
fn bundle(d: &[Word]) -> Word {
    if d.len() == 2 {
        pair(&d[0], &d[1])
    } else {
        d[0]
    }
}
type Form = (Proof, Vec<u8>);
struct Member {
    dev: Device,
    sk: Word,
    ex: Option<Export>,
    tag: Word,
}
#[derive(Clone)]
struct Drawn {
    q: Request,
    s: Shift,
    k: Word,
    xi: Word,
    leaf: Vec<u8>,
}
/// What is saved. early owes every draw's debt, and exists if all signers sign in the clear.
#[derive(Clone)]
struct Plan {
    draws: Vec<Option<Drawn>>,
    replies: Vec<Option<Vec<u8>>>,
    value: Proof,
    early: Option<Proof>,
    bare: Option<Proof>,
    sent: Option<Form>,
    kept: Option<(Word, Vec<u8>)>,
}
#[derive(Clone)]
struct Package {
    proof: Option<(Proof, Vec<Word>)>,
    rows: BTreeMap<Word, Vec<u8>>,
    keys: Vec<Option<Drawn>>,
    tokens: BTreeSet<Word>,
}
struct Host<'a> {
    w: &'a World<'a>,
    a: Account,
    ms: Vec<Member>,
    g: Group,
    body: Body,
    core: Word,
    iota: Word,
    plan: Plan,
    tokens: BTreeSet<Word>,
    payer: BTreeSet<Vec<u8>>,
    x: Xof,
}
impl<'a> Host<'a> {
    fn new(w: &'a World<'a>, l: &Ledger, kind: &str, mut x: Xof) -> Host<'a> {
        let mut ms: Vec<Member> = kind
            .chars()
            .map(|k| {
                let dev = Device::new(x.take(), [5; 32]);
                Member { ex: (k == 'W').then(|| Signer::new(dev.signer_seed(&LABEL), ZERO).export(w.p)), dev, sk: x.take(), tag: ZERO }
            })
            .collect();
        let a = Account { t: ms.len() as u64, seats: ms.iter().map(|m| [pk(&m.sk), m.ex.as_ref().map_or(ZERO, |e| clr(&e.lk(w.p)))]).collect(), hv: x.take() };
        for (m, s) in ms.iter_mut().zip(&a.seats) {
            m.tag = m.dev.enroll(&CH, &LABEL, &a, s).unwrap()
        }
        let n = l.mint(&mut x, a.key(&CH), 10);
        let g = Group::new(&mut x, Some(n), 5, 3);
        let open = g.open(&CH, &a.key(&CH), 0, 1);
        let body = Body { cells: vec![open.word(&CH)], nfs: vec![g.nf()], extra: vec![], memo: ZERO, expiry: 9, branch: 1 };
        let (iota, vx) = (body.sighash(&CH), value_public(&body.cells[0], &g.nf(), 0, 1));
        let value = w
            .prove(val(&vx), Step { steps: vec![], links: vec![], rows: vec![], moves: vec![Move::Value(vx.clone(), Value { open, group: g.clone() })] })
            .unwrap();
        let mut h = Host {
            w,
            core: pair(&value.root, &auth(&body.cells[0], &iota)),
            iota,
            body,
            g,
            x,
            tokens: BTreeSet::new(),
            payer: BTreeSet::new(),
            plan: Plan { draws: vec![], replies: vec![None; ms.len()], value, early: None, bare: None, sent: None, kept: None },
            a,
            ms,
        };
        h.draw();
        h
    }
    /// Fresh draws with their tokens and link leaves, and as much of the proof as needs no reply.
    fn draw(&mut self) {
        let (p, m) = (self.w.p, msg(&self.iota));
        self.plan.draws = self
            .ms
            .iter()
            .map(|u| {
                let ex = u.ex.as_ref()?;
                let theta = if self.w.off.has("fresh coins") { [3; 64] } else { self.x.take() };
                let (q, s) = Request::Debt { build: u.dev.build.get(), theta, a: 0, kd: ZERO, m, iota: self.iota }.draw(p, ex);
                let (xi, _, f) = debt_words(p, &s.sr, s.a, &m, &self.iota);
                Some(Drawn { leaf: self.w.link.prove(&[ex.lk(p), s.kd].concat(), &Link::new(p, ex, &s)).unwrap(), k: debt(p, &f, &s.kd), xi, q, s })
            })
            .collect();
        self.tokens.extend(self.plan.draws.iter().flatten().map(|d| d.k));
        self.plan.early = None;
        if self.plan.draws.iter().all(|d| d.is_some()) {
            self.plan.early = Some(self.authority(None))
        }
    }
    fn debts(&self) -> Vec<Word> {
        self.plan.draws.iter().flatten().map(|d| d.k).collect()
    }
    /// One step for each link, then one that signs, authorizes and closes, taking on a dummy's debt if there is no other.
    fn authority(&self, dummy: Option<Word>) -> Proof {
        let (a, w) = (&self.a, self.w);
        let mut c = Count { n: a.t, l: 0, m: msg(&self.iota), au: a.key(&CH), t: a.t, root: a.root(&CH), hv: a.hv, pk: ZERO, y: ZERO, path: a.path(&CH, 0) };
        let (mut moves, mut steps, mut ds) = (vec![Move::Start(c.clone())], vec![], vec![]);
        for (i, u) in self.ms.iter().enumerate() {
            c = Count { pk: a.seats[i][0], y: a.seats[i][1], path: a.path(&CH, i), ..c };
            let was = c.clone();
            c.n -= 1;
            c.l = i as u64 + 1;
            let Some(d) = &self.plan.draws[i] else {
                moves.push(Move::Sign(was, self.plan.replies[i].as_ref().map(|_| u.sk)));
                continue;
            };
            let (ak, now) = (u.ex.as_ref().unwrap().lk(w.p), ok(c.n, c.l, &c.m, &c.au));
            moves.push(Move::Link(was, ak, d.s.kd, d.xi, self.iota));
            ds.push(d.k);
            if ds.len() == 2 {
                moves.push(Move::Join(ds[0], ds[1]))
            }
            moves.push(Move::Close(now));
            steps = vec![w.prove(owe(&now, &bundle(&ds)), Step { steps, links: vec![(ak, d.s.kd, d.leaf.clone())], rows: vec![], moves }).unwrap()];
            moves = vec![Move::Open(now, bundle(&ds))]
        }
        moves.extend([
            Move::Authorize(c.clone(), self.iota, self.g.open(&CH, &c.au, 0, 1)),
            Move::Pair(self.plan.value.root, auth(&self.body.cells[0], &self.iota)),
        ]);
        if let Some(d) = dummy {
            ds.push(d);
            moves.push(Move::Add(d))
        }
        moves.push(Move::Close(self.core));
        steps.push(self.plan.value.clone());
        w.prove(owe(&self.core, &bundle(&ds)), Step { steps, links: vec![], rows: vec![], moves }).unwrap()
    }
    fn ask(&mut self) {
        for (i, u) in self.ms.iter().enumerate() {
            let s = Shown { label: LABEL, au: self.a.key(&CH), tag: u.tag, body: self.body.clone(), lo: 0, groups: vec![self.g.clone()] };
            self.plan.replies[i] = match &self.plan.draws[i] {
                None => u.dev.approve(&CH, &s, Off(&[])).map(|_| vec![]),
                Some(d) => u
                    .dev
                    .approve(&CH, &s, Off(&[]))
                    .and_then(|_| Signer::new(u.dev.signer_seed(&LABEL), u.dev.build.get()).answer(self.w.p, &d.q).ok())
                    .map(|r| r.0),
            }
        }
    }
    fn stale(&self) -> bool {
        self.plan.draws.iter().zip(&self.ms).any(|(d, u)| d.as_ref().is_some_and(|d| *d.q.build() != u.dev.build.get()))
    }
    fn approved(&self) -> bool {
        self.plan.replies.iter().all(|r| r.is_some())
    }
    fn rows(&self) -> Vec<(Word, Vec<u8>)> {
        self.plan.draws.iter().zip(&self.plan.replies).filter_map(|(d, r)| Some((d.as_ref()?.k, [&d.as_ref()?.s.key[..], r.as_ref()?].concat()))).collect()
    }
    /// A new riding form. A real row rides only if this session holds its token.
    fn release(&mut self, payer: bool) -> Form {
        let (w, rows, ds) = (self.w, self.rows(), self.debts());
        if ds.is_empty() {
            let d = self.plan.kept.clone().filter(|_| w.off.has("new dummy")).unwrap_or_else(|| w.dummy(&mut self.x, &self.iota));
            self.plan.kept = Some(d.clone());
            return (self.authority(Some(d.0)), d.1);
        }
        if self.plan.bare.is_none() {
            let pr = self.plan.early.clone().unwrap_or_else(|| self.authority(None));
            let ride = rows.iter().rev().find(|r| self.tokens.contains(&r.0) || w.off.has("token")).cloned();
            let home: Vec<_> = rows.iter().filter(|r| Some(*r) != ride.as_ref()).cloned().collect();
            for r in &home {
                if payer && (self.tokens.remove(&r.0) || w.off.has("token for a payer")) {
                    self.payer.insert(r.1[..KEY].to_vec());
                }
            }
            let pr = if home.is_empty() && pr.anchor == w.tip.get() { pr } else { w.pay(&self.core, &self.iota, &pr, &ds, &home).unwrap() };
            if let Some(r) = ride {
                if !w.off.has("clear") {
                    self.tokens.remove(&r.0);
                }
                return (pr, r.1);
            }
            self.plan.bare = Some(pr)
        }
        w.dress(&mut self.x, &self.core, &self.iota, self.plan.bare.as_ref().unwrap(), &mut self.plan.kept)
    }
    /// What goes to a finisher: after approval a finished form or the early proof with its rows, and before it the early proof alone.
    fn hand(&mut self) -> Package {
        let tokens = if self.w.off.has("token stays") { self.tokens.clone() } else { BTreeSet::new() };
        self.tokens.clear();
        if self.approved() && self.plan.early.is_none() {
            let f = self.release(false);
            let r = verify_debt_row(self.w.p, &f.1, &self.iota).unwrap();
            let k = debt(self.w.p, &r.0, &r.1);
            return Package { proof: Some((f.0, vec![k])), rows: [(k, f.1)].into(), keys: vec![], tokens };
        }
        Package { proof: self.plan.early.clone().map(|p| (p, self.debts())), rows: self.rows().into_iter().collect(), keys: self.plan.draws.clone(), tokens }
    }
    fn finish(&mut self, b: &Package) -> Option<Form> {
        let (w, (pr, ds)) = (self.w, b.proof.as_ref()?);
        let rows = ds.iter().map(|d| Some((*d, b.rows.get(d)?.clone()))).collect::<Option<Vec<_>>>()?;
        if let Some(r) = rows.iter().find(|r| b.tokens.contains(&r.0)) {
            let o: Vec<_> = rows.iter().filter(|x| x.0 != r.0).cloned().collect();
            return Some((w.pay(&self.core, &self.iota, pr, ds, &o)?, r.1.clone()));
        }
        Some(w.dress(&mut self.x, &self.core, &self.iota, &w.pay(&self.core, &self.iota, pr, ds, &rows)?, &mut None))
    }
}
const OPS: [&str; 12] = ["ask", "release", "release", "payer", "resend", "save", "load", "age", "build", "hand", "copy", "finish"];
/// The view of the mempool and of a payer: the pattern of proofs and rows, and whether a payer has seen a riding row. None if an operation does not apply.
fn view(p: &Params, kind: &str, ops: &[&str], off: &[&str], seed: usize) -> Option<(Vec<(usize, usize)>, bool)> {
    let l = Ledger::default();
    let w = World::new(p, &l, Off(off));
    let mut h = Host::new(&w, &l, kind, rng(kind, seed));
    let (mut file, mut b, mut pool, mut asked): (Option<(Plan, BTreeSet<Word>, bool)>, Option<Package>, Vec<Form>, bool) = (None, None, vec![], false);
    for &o in ops {
        match o {
            "ask" => {
                if asked {
                    return None;
                }
                if h.stale() {
                    h.draw()
                }
                h.ask();
                asked = true
            }
            "build" => {
                if asked {
                    return None;
                }
                let n = h.x.take();
                for u in &h.ms {
                    u.dev.build.set(n)
                }
            }
            "release" | "payer" => {
                if !asked {
                    return None;
                }
                let f = h.release(o == "payer");
                assert!(w.check(&h.core, &h.iota, &f));
                h.plan.sent = Some(f.clone());
                pool.push(f)
            }
            "resend" => pool.push(h.plan.sent.clone()?),
            "save" => file = Some((h.plan.clone(), h.tokens.clone(), asked)),
            "load" => {
                let f = file.clone()?;
                h.plan = f.0;
                asked = f.2;
                h.tokens = if w.off.has("token off disk") { f.1 } else { BTreeSet::new() }
            }
            "age" => w.tip.set(w.tip.get() + 1),
            "hand" => b = Some(h.hand()),
            "copy" => {
                if !asked {
                    return None;
                }
                let (r, b) = (h.rows(), b.as_mut()?);
                b.rows.extend(r.into_iter().filter(|r| b.keys.iter().flatten().any(|d| d.k == r.0)))
            }
            _ => {
                if let Some(f) = h.finish(b.as_ref()?) {
                    assert!(w.check(&h.core, &h.iota, &f));
                    pool.push(f)
                }
            }
        }
    }
    let mut n = BTreeMap::new();
    let mut name = |b: &[u8]| {
        let k = n.len();
        *n.entry(b.to_vec()).or_insert(k)
    };
    Some((pool.iter().map(|f| (name(&f.0.bytes), name(&f.1[..KEY]))).collect(), pool.iter().any(|f| h.payer.contains(&f.1[..KEY]))))
}
fn compare(p: &Params, n: usize, off: &[&str]) {
    let th = std::thread::available_parallelism().unwrap().get();
    let r: Vec<(Vec<&str>, bool)> = std::thread::scope(|s| {
        (0..th)
            .map(|t| {
                s.spawn(move || {
                    (t..n)
                        .step_by(th)
                        .map(|i| {
                            let mut x = rng("ops", i);
                            loop {
                                let ops: Vec<&str> = (0..3 + i % 6).map(|_| OPS[below(&mut x, 12)]).collect();
                                let (mut a, mut f, mut b, mut s) = (false, None, false, false);
                                if !ops.iter().all(|&o| match o {
                                    "ask" => !std::mem::replace(&mut a, true),
                                    "build" => !a,
                                    "release" | "payer" => {
                                        s = true;
                                        a
                                    }
                                    "resend" => s,
                                    "save" => {
                                        f = Some((a, s));
                                        true
                                    }
                                    "load" => f.map(|f| (a, s) = f).is_some(),
                                    "hand" => {
                                        b = true;
                                        true
                                    }
                                    "copy" => a && b,
                                    "finish" => b,
                                    _ => true,
                                }) {
                                    continue;
                                }
                                let v: BTreeSet<_> = ["W", "H", "WW", "HW", "HH"].iter().map(|k| view(p, k, &ops, off, i)).collect();
                                break (ops, v.len() > 1);
                            }
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    let early = |o: &[&str]| {
        let (mut a, mut f) = (false, false);
        o.iter().any(|&x| {
            match x {
                "ask" => a = true,
                "save" => f = a,
                "load" => a = f,
                _ => {}
            }
            x == "hand" && !a
        })
    };
    let d = |e: bool| r.iter().filter(move |x| x.1 && early(&x.0) == e);
    let short = |e| d(e).min_by_key(|x| (x.0.len(), x.0.clone())).map_or("none".into(), |x| x.0.join(" "));
    println!(
        "{}: {n} sequences, five kinds of account; views differ in {} without an early proof (shortest: {}) and in {} with one (shortest: {})",
        off.first().map_or("Fresh".into(), |o| format!("without '{o}' (control)")),
        d(false).count(),
        short(false),
        d(true).count(),
        short(true)
    );
}
fn main() {
    let n = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(2000);
    let p = &Params::new(Scheme::Debt, CH);
    for kind in ["H", "W", "WW"] {
        let mut o = vec![];
        for case in ["live", "ledger moved", "reloaded"] {
            let l = Ledger::default();
            let w = World::new(p, &l, Off(&[]));
            let mut h = Host::new(&w, &l, kind, rng(case, 0));
            if case == "reloaded" {
                h.tokens.clear()
            }
            h.ask();
            if case == "ledger moved" {
                w.tip.set(1)
            }
            let before = w.proofs();
            let f = h.release(false);
            assert!(w.check(&h.core, &h.iota, &f) && f.1.len() == 7264 && !w.check(&h.core, &ZERO, &f));
            o.push(format!("{case} {} of {}", w.proofs() - before, w.proofs()))
        }
        println!("proofs after approval, of all proofs, one group, kind {kind}: {}", o.join(", "))
    }
    compare(p, n, &[]);
    for o in ["token", "clear", "token off disk", "token for a payer", "new dummy", "token stays", "fresh coins"] {
        compare(p, n / 4, &[o])
    }
}
