//! Hosts and devices for the twice-shifted key, with real rows and ideal proofs.
use shifted_keys::{keccak::Xof, model::*, ring::*, signer::*, wire::*, words::*};
use std::collections::BTreeMap;
const CH: Chain = Chain { net: 1, id: [0x11; 32] };
const LABEL: Word = [1; 32];
fn kw(kds: &[Word]) -> Word {
    CH.h(1092, &[kds.as_flattened()])
}
fn fact(a: &Word, j: u64, prev: &Word, extra: &Word) -> Word {
    CH.h(1090, &[&CH.h(205, &[a, &ZERO, &nums([j, 0, 0, 0]), prev]), extra])
}
/// A build's name fixes its code: the first byte chooses between two correct programs.
fn code(build: &Word) -> Quirk {
    Quirk { mirror: build[0] & 1 == 1, ..Quirk::default() }
}

/// The witness of one group's link fact.
#[derive(Clone)]
struct Fact {
    head: bool,
    j: u64,
    lo: u64,
    hi: u64,
    t: u64,
    root: Word,
    hv: Word,
    cur: Open,
    prev: Word,
    before: Open,
    rows: Vec<(Link, Option<(Word, Path)>)>,
}
fn linked(p: &Params, x: &[u8], w: &Fact, off: Off) -> Option<()> {
    let au = policy(&CH, w.t, &w.root, &w.hv);
    off.need("one account", w.cur.os == w.cur.beta.map(|b| own(&CH, &au, &b)))?;
    off.need("one range", w.cur.al == range(&CH, &w.cur.zeta, w.lo, w.hi))?;
    off.need("j < hi", w.j < w.hi)?;
    off.need("threshold", (1..=2).contains(&w.t))?;
    let extra = if w.head {
        off.need("head is group 0", w.j == 0)?;
        off.need("head is first", w.j == w.lo)?;
        let on: Vec<_> = w.rows.iter().filter_map(|r| Some((&r.0, r.1.as_ref()?))).collect();
        off.need("ring", w.rows.iter().all(|r| r.0.holds(p)))?;
        off.need("quorum", on.len() as u64 >= w.t && on.iter().all(|(l, s)| climb(&CH, leaf(&CH, &[s.0, l.lk(p)]), &s.1) == w.root))?;
        off.need("seats rise", on.windows(2).all(|s| seat(&s[0].1 .1) < seat(&s[1].1 .1)))?;
        kw(&w.rows.iter().map(|r| p.kd(0, &r.0.key())).collect::<Vec<_>>())
    } else {
        off.need("follower is later", w.lo < w.j)?;
        off.need(
            "inherits",
            w.prev == w.before.word(&CH) && w.before.al == range(&CH, &w.before.zeta, w.lo, w.hi) && w.before.os[0] == own(&CH, &au, &w.before.beta[0]),
        )?;
        ZERO
    };
    (x == fact(&w.cur.word(&CH), w.j, &w.prev, &extra)).then_some(())
}
/// One release of a transaction. claimed holds the public inputs as the sender states them.
#[derive(Clone)]
struct Version {
    body: Body,
    anchor: u64,
    fee: u64,
    values: Vec<Vec<u8>>,
    links: Vec<Vec<u8>>,
    rows: Vec<u8>,
    claimed: Vec<Vec<u8>>,
}
struct World<'a> {
    p: &'a Params,
    ledger: &'a Ledger,
    value: Ideal<'a, Value>,
    link: Ideal<'a, Fact>,
    off: Off<'a>,
}
impl<'a> World<'a> {
    fn new(p: &'a Params, ledger: &'a Ledger, off: Off<'a>) -> World<'a> {
        World { p, ledger, value: Ideal::new(1, |x, w| ledger.value(&CH, x, w)), link: Ideal::new(2, move |x, w| linked(p, x, w, off).is_some()), off }
    }
    fn proofs(&self) -> usize {
        self.value.count.get() + self.link.count.get()
    }
    fn check(&self, v: &Version) -> Option<()> {
        let (b, c) = (&v.body, v.body.cells.len());
        (c > 0 && b.extra.len() == c && b.nfs.len() == c && v.values.len() == c && v.links.len() == c).then_some(())?;
        self.off.need("zeros", b.extra[1..].iter().all(|e| *e == ZERO))?;
        let rows = verify_rows(self.p, &v.rows, 2, &b.item(&CH, &b.sighash(&CH), 0))?;
        (kw(&[rows[0].0, rows[1].0]) == b.extra[0]).then_some(())?;
        (0..c)
            .all(|j| {
                let x = fact(&b.cells[j], j as u64, &b.prev(j), &b.extra[j]);
                self.value.verify(&value_public(&b.cells[j], &b.nfs[j], v.anchor, v.fee), &v.values[j])
                    && self.link.verify(if self.off.has("recompute") { &v.claimed[j] } else { &x }, &v.links[j])
            })
            .then_some(())
    }
    fn mine(&self, v: &Version) -> bool {
        self.check(v).is_some() && self.ledger.mine(&v.body)
    }
    /// The device: build first, then the range and the approval, then the signer.
    fn ask(&self, d: &Device, s: &Shown, q: &Request, quirk: Quirk) -> Result<Vec<u8>, Option<Word>> {
        if *q.build() != d.build.get() {
            return Err(Some(d.build.get()));
        }
        let Request::Twice { phi, n, .. } = q else { return Err(None) };
        if s.body.cells.is_empty() || *phi != s.body.item(&CH, &s.body.sighash(&CH), 0) || s.lo != 0 {
            return Err(None);
        }
        self.off.need("range ends last", s.groups.len() == s.body.cells.len()).ok_or(None)?;
        d.approve(&CH, s, self.off).ok_or(None)?;
        let sg = Signer { quirk, ..Signer::new(d.signer_seed(&LABEL), d.build.get()) };
        if !self.off.has("words") {
            return sg.answer(self.p, q).map(|r| r.0).map_err(|_| None);
        }
        let k = Secret::new(self.p, &sg.seed);
        let sh = q.shift(self.p, &k.export(self.p)).ok_or(None)?;
        sign(self.p, &k, &sh, &sg.build, &self.p.mu(&sh.kd, phi, *n, Some(&ZERO)), quirk).map(|r| r.0).map_err(|_| None)
    }
}
struct Member {
    dev: Device,
    export: Export,
    tag: Word,
    code: std::cell::Cell<Quirk>,
}
fn account(p: &Params, x: &mut Xof, n: usize, t: u64) -> (Account, Vec<Member>) {
    let d: Vec<_> = (0..n)
        .map(|_| {
            let d = Device::new(x.take(), x.take());
            let e = Signer::new(d.signer_seed(&LABEL), ZERO).export(p);
            (d, e)
        })
        .collect();
    let a = Account { t, seats: d.iter().map(|(d, e)| [d.uw(&LABEL), e.lk(p)]).collect(), hv: x.take() };
    let m = d
        .into_iter()
        .enumerate()
        .map(|(i, (dev, export))| Member { tag: dev.enroll(&CH, &LABEL, &a, &a.seats[i]).unwrap(), code: code(&dev.build.get()).into(), dev, export })
        .collect();
    (a, m)
}
/// The list of builds and the rows for one sighash. It is sealed in the plan's file.
#[derive(Clone)]
struct Cache {
    sighash: Word,
    builds: Vec<Word>,
    sigs: Vec<Option<Vec<u8>>>,
}
impl Cache {
    fn bytes(&self) -> Vec<u8> {
        [
            &self.sighash[..],
            self.builds.as_flattened(),
            &self.sigs.iter().flat_map(|s| [vec![s.is_some() as u8], s.clone().unwrap_or(vec![0; SIG])].concat()).collect::<Vec<_>>(),
        ]
        .concat()
    }
    fn parse(b: &[u8]) -> Cache {
        let w = |i: usize| b[32 * i..32 * i + 32].try_into().unwrap();
        Cache { sighash: w(0), builds: vec![w(1), w(2)], sigs: b[96..].chunks(SIG + 1).map(|c| (c[0] == 1).then(|| c[1..].to_vec())).collect() }
    }
}
#[derive(Clone)]
struct Plan {
    acct: Account,
    draw: Draw,
    groups: Vec<Group>,
    body: Body,
    shifts: Vec<Shift>,
    exports: Vec<Export>,
    known: Vec<Word>,
    anchor: u64,
    fee: u64,
    values: Vec<Vec<u8>>,
    links: Vec<Vec<u8>>,
    sealed: Option<Vec<u8>>,
}
struct Host {
    build: Word,
    code: Quirk,
    key: Word,
    plan: Plan,
    cache: Option<Cache>,
}
impl Host {
    fn plan(w: &World, x: &mut Xof, acct: &Account, ms: &[Member], who: &[usize], groups: Vec<Group>) -> Host {
        let draw = Draw { theta: x.take(), zeta: x.take(), seats: [2, who[0] as u8, who.get(1).map_or(255, |&s| s as u8), 255] };
        let exports: Vec<Export> =
            (0..2).map(|n| who.get(n).map_or_else(|| Signer::new(draw.dummy_seed(n as u8), ZERO).export(w.p), |&s| ms[s].export.clone())).collect();
        let shifts: Vec<Shift> = (0..2).map(|n| first_shift(w.p, &exports[n], &sr3(w.p, &draw, &exports[n].kappa0, n as u8), n as u8)).collect();
        let (c, au) = (groups.len(), acct.key(&CH));
        let mut extra = vec![ZERO; c];
        extra[0] = kw(&[shifts[0].kd, shifts[1].kd]);
        let body = Body {
            cells: groups.iter().map(|g| g.open(&CH, &au, 0, c as u64).word(&CH)).collect(),
            nfs: groups.iter().map(|g| g.nf()).collect(),
            extra,
            memo: x.take(),
            expiry: 100,
            branch: 1,
        };
        let build = x.take();
        Host {
            build,
            code: code(&build),
            key: x.take(),
            cache: None,
            plan: Plan {
                acct: acct.clone(),
                draw,
                groups,
                body,
                shifts,
                exports,
                known: who.iter().map(|&s| ms[s].dev.build.get()).collect(),
                anchor: w.ledger.height.get(),
                fee: 1,
                values: vec![],
                links: vec![],
                sealed: None,
            },
        }
    }
    fn open(&self, j: usize) -> Open {
        let p = &self.plan;
        p.groups[j].open(&CH, &p.acct.key(&CH), 0, p.groups.len() as u64)
    }
    fn value(&mut self, w: &World) {
        let p = &self.plan;
        self.plan.values = (0..p.groups.len())
            .map(|j| {
                w.value
                    .prove(&value_public(&p.body.cells[j], &p.body.nfs[j], p.anchor, p.fee), &Value { open: self.open(j), group: p.groups[j].clone() })
                    .unwrap()
            })
            .collect()
    }
    fn witness(&self, w: &World, j: usize) -> Fact {
        let p = &self.plan;
        let c = p.groups.len();
        Fact {
            head: j == 0,
            j: j as u64,
            lo: 0,
            hi: c as u64,
            t: p.acct.t,
            root: p.acct.root(&CH),
            hv: p.acct.hv,
            cur: self.open(j),
            prev: p.body.prev(j),
            before: self.open((j + c - 1) % c),
            rows: (0..2)
                .map(|n| {
                    let s = p.draw.seats[n + 1] as usize;
                    (Link::new(w.p, &p.exports[n], &p.shifts[n]), (s != 255).then(|| (p.acct.seats[s][0], p.acct.path(&CH, s))))
                })
                .collect(),
        }
    }
    fn link(&mut self, w: &World) {
        let b = &self.plan.body;
        self.plan.links =
            (0..b.cells.len()).map(|j| w.link.prove(&fact(&b.cells[j], j as u64, &b.prev(j), &b.extra[j]), &self.witness(w, j)).unwrap()).collect()
    }
    fn phi(&self) -> Word {
        let b = &self.plan.body;
        b.item(&CH, &b.sighash(&CH), 0)
    }
    fn words(&self, c: &Cache) -> Vec<Word> {
        (0..2).map(|n| self.plan.draw.word(n as u8, &c.builds[n], &self.phi())).collect()
    }
    fn request(&self, c: &Cache, n: usize) -> Request {
        let s = &self.plan.shifts[n];
        Request::Twice { build: c.builds[n], draw: self.plan.draw.clone(), a: s.a, n: n as u8, kd: s.kd, phi: self.phi(), words: self.words(c) }
    }
    fn bw(&self, w: &World, c: &Cache) -> Word {
        if w.off.has("words") {
            ZERO
        } else {
            bw(w.p, &self.words(c))
        }
    }
    /// The cache for the current sighash. A new one lists the builds, and the host signs its dummy, twice, before any request.
    fn cache(&mut self, w: &World, x: &mut Xof) -> Cache {
        let m = self.plan.body.sighash(&CH);
        if let Some(c) = self.cache.as_ref().filter(|c| c.sighash == m) {
            return c.clone();
        }
        let mut c = Cache { sighash: m, builds: [&self.plan.known[..], &[self.build]].concat()[..2].to_vec(), sigs: vec![None; 2] };
        if self.plan.known.len() == 1 {
            let (k, s) = (Secret::new(w.p, &self.plan.draw.dummy_seed(1)), &self.plan.shifts[1]);
            let mu = w.p.mu(&s.kd, &self.phi(), 1, Some(&self.bw(w, &c)));
            let coins = if w.off.has("dummy repeats") { x.take() } else { self.build };
            let [a, b] = [0; 2].map(|_| sign(w.p, &k, s, &coins, &mu, self.code).unwrap().0);
            assert!(a == b);
            c.sigs[1] = Some(a);
        }
        self.cache = Some(c.clone());
        c
    }
    fn shown(&self, m: &Member) -> Shown {
        Shown { label: LABEL, au: self.plan.acct.key(&CH), tag: m.tag, body: self.plan.body.clone(), lo: 0, groups: self.plan.groups.clone() }
    }
    /// Takes a reply, or the report of another build.
    fn take(&mut self, w: &World, n: usize, r: Result<Vec<u8>, Option<Word>>) {
        let c = self.cache.clone().unwrap();
        match r {
            Ok(g) => {
                let s = &self.plan.shifts[n];
                if verify(w.p, &s.key, &w.p.mu(&s.kd, &self.phi(), n as u8, Some(&self.bw(w, &c))), &g).is_some() {
                    self.cache.as_mut().unwrap().sigs[n] = Some(g)
                }
            }
            Err(Some(b)) => {
                self.plan.known[n] = b;
                if w.off.has("one cache") {
                    self.cache.as_mut().unwrap().builds[n] = b
                } else {
                    self.cache = None
                }
            }
            Err(None) => {}
        }
    }
    fn ask(&mut self, w: &World, x: &mut Xof, ms: &[Member], n: usize) {
        let c = self.cache(w, x);
        let m = &ms[self.plan.draw.seats[n + 1] as usize];
        let r = w.ask(&m.dev, &self.shown(m), &self.request(&c, n), m.code.get());
        self.take(w, n, r)
    }
    /// Asks until every row is there. Returns the number of trips.
    fn approve(&mut self, w: &World, x: &mut Xof, ms: &[Member]) -> usize {
        let mut trips = 0;
        while let Some(n) = self.cache(w, x).sigs.iter().position(|s| s.is_none()) {
            self.ask(w, x, ms, n);
            trips += 1;
            assert!(trips < 9)
        }
        trips
    }
    fn release(&self, w: &World) -> Option<Version> {
        let (p, c) = (&self.plan, self.cache.as_ref()?);
        if c.sighash != p.body.sighash(&CH) || p.values.is_empty() || p.links.is_empty() {
            return None;
        }
        let mut rows = self.bw(w, c).to_vec();
        for n in 0..2 {
            rows.extend(&p.shifts[n].key);
            rows.extend(c.sigs[n].as_ref()?)
        }
        Some(Version { body: p.body.clone(), anchor: p.anchor, fee: p.fee, values: p.values.clone(), links: p.links.clone(), rows, claimed: vec![] })
    }
    fn save(&self, x: &mut Xof) -> Plan {
        Plan { sealed: self.cache.as_ref().map(|c| seal(&self.key, &x.take(), &c.bytes())), ..self.plan.clone() }
    }
    fn load(&mut self, p: &Plan) {
        self.cache = p.sealed.as_ref().and_then(|s| unseal(&self.key, s)).map(|b| Cache::parse(&b));
        self.plan = p.clone()
    }
}
const KINDS: [(usize, u64, &[usize]); 4] = [(1, 1, &[0]), (3, 1, &[1]), (2, 2, &[0, 1]), (3, 2, &[0, 2])];
fn groups(w: &World, x: &mut Xof, a: &Account, c: usize) -> Vec<Group> {
    (0..c)
        .map(|_| {
            let n = w.ledger.mint(x, a.key(&CH), 10);
            Group::new(x, Some(n), 5, 3)
        })
        .collect()
}
fn par<const N: usize>(n: usize, f: impl Fn(usize) -> [usize; N] + Sync) -> [usize; N] {
    let th = std::thread::available_parallelism().unwrap().get();
    let f = &f;
    std::thread::scope(|s| {
        (0..th)
            .map(|t| s.spawn(move || (t..n).step_by(th).map(f).fold([0; N], |a, b| std::array::from_fn(|i| a[i] + b[i]))))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|h| h.join().unwrap())
            .fold([0; N], |a, b| std::array::from_fn(|i| a[i] + b[i]))
    })
}

fn orders(p: &Params) {
    let r = par(6 * 4 * 3 * 2, |i| {
        let (l, mut x) = (Ledger::default(), rng("orders", i));
        let w = World::new(p, &l, Off(&[]));
        let k = KINDS[i / 6 % 4];
        let (a, ms) = account(p, &mut x, k.0, k.1);
        let g = groups(&w, &mut x, &a, 1 + i / 24 % 3);
        let mut h = Host::plan(&w, &mut x, &a, &ms, k.2, g);
        for s in ORDERS[i % 6] {
            match s {
                b'V' => h.value(&w),
                b'L' => h.link(&w),
                _ => {
                    h.approve(&w, &mut x, &ms);
                }
            }
            if i >= 72 {
                let f = h.save(&mut x);
                h.load(&f)
            }
        }
        let v = h.release(&w).unwrap();
        [w.mine(&v) as usize, (v.rows.len() == 14496) as usize, w.mine(&v) as usize]
    });
    println!("six orders, four kinds of account, one to three groups, live or through the file after each step: {} of 144 mined, {} with 14,496 bytes of rows, {} mined twice", r[0], r[1], r[2]);
}
fn changes(p: &Params) {
    for (name, who) in [("one signer", 0), ("two signers", 2)] {
        let mut o = vec![];
        for ch in ["fee or anchor", "memo", "first signer's build", "last signer's build", "host's build"] {
            let (l, mut x) = (Ledger::default(), rng(ch, who));
            let w = World::new(p, &l, Off(&[]));
            let k = KINDS[who];
            let (a, ms) = account(p, &mut x, k.0, k.1);
            let g = groups(&w, &mut x, &a, 1);
            let mut h = Host::plan(&w, &mut x, &a, &ms, k.2, g);
            h.value(&w);
            h.link(&w);
            if ch == "fee or anchor" || ch == "memo" {
                h.approve(&w, &mut x, &ms);
            }
            let n = || (w.proofs(), ms.iter().map(|m| m.dev.approvals()).sum::<usize>());
            let before = n();
            match ch {
                "fee or anchor" => {
                    h.plan.fee = 2;
                    h.value(&w)
                }
                "memo" => h.plan.body.memo = x.take(),
                "host's build" => {
                    h.build = x.take();
                    h.code = code(&h.build)
                }
                _ => {
                    let m = &ms[if ch.starts_with("first") { k.2[0] } else { *k.2.last().unwrap() }];
                    m.dev.build.set(x.take());
                    m.code.set(code(&m.dev.build.get()))
                }
            }
            let trips = h.approve(&w, &mut x, &ms);
            assert!(w.mine(&h.release(&w).unwrap()));
            o.push(format!("{ch} {}/{}/{trips}", n().0 - before.0, n().1 - before.1))
        }
        println!("new proofs/approvals/trips after a change, {name}: {}", o.join(", "))
    }
}
/// Random schedules. Counts pairs of versions on one sighash that share all, none or some of their signatures.
fn repeats(p: &Params, n: usize, off: &[&str]) {
    let r = par(n, |i| {
        let (l, mut x) = (Ledger::default(), rng("repeat", i));
        let w = World::new(p, &l, Off(off));
        let k = KINDS[i % 4];
        let (a, ms) = account(p, &mut x, k.0, k.1);
        let g = groups(&w, &mut x, &a, 1);
        let mut h = Host::plan(&w, &mut x, &a, &ms, k.2, g);
        h.value(&w);
        h.link(&w);
        let (mut files, mut seen, memos, mut o) = (vec![h.save(&mut x)], BTreeMap::<Word, Vec<Vec<u8>>>::new(), [h.plan.body.memo, x.take()], [0; 5]);
        let mut old: Vec<(usize, Result<Vec<u8>, Option<Word>>)> = vec![];
        for _ in 0..14 {
            let s = below(&mut x, k.2.len());
            match below(&mut x, 12) {
                0 => files.push(h.save(&mut x)),
                1 | 2 => {
                    let j = below(&mut x, files.len());
                    h.load(&files[j])
                }
                3 => {
                    let m = &ms[k.2[s]];
                    let b = x.take();
                    m.code.set(code(&b));
                    if !w.off.has("builds name code") {
                        m.dev.build.set(b)
                    }
                }
                4 => {
                    let b = x.take();
                    h.code = code(&b);
                    if !w.off.has("builds name code") {
                        h.build = b
                    }
                }
                5 => h.plan.body.memo = memos[below(&mut x, 2)],
                6 => h.key = x.take(),
                7 => {
                    let c = h.cache(&w, &mut x);
                    let m = &ms[k.2[s]];
                    old.push((s, w.ask(&m.dev, &h.shown(m), &h.request(&c, s), m.code.get())))
                } // the reply is delayed
                8 => {
                    if !old.is_empty() {
                        h.cache(&w, &mut x);
                        let (s, r) = old[below(&mut x, old.len())].clone();
                        h.take(&w, s, r)
                    }
                }
                9 => {
                    h.cache(&w, &mut x);
                    let b = x.take();
                    h.take(&w, s, Err(Some(b)))
                } // a forged report
                _ => {
                    h.approve(&w, &mut x, &ms);
                    h.plan.fee = 1 + below(&mut x, 3) as u64;
                    h.value(&w);
                    let v = h.release(&w).unwrap();
                    if w.check(&v).is_none() {
                        o[4] += 1;
                        continue;
                    }
                    o[0] += 1;
                    let e = seen.entry(v.body.sighash(&CH)).or_default();
                    for u in e.iter() {
                        let same = (0..2).filter(|n| u[32 + n * ROW..][..ROW] == v.rows[32 + n * ROW..][..ROW]).count();
                        o[[2, 3, 1][same]] += 1
                    }
                    e.push(v.rows)
                }
            }
        }
        o
    });
    println!(
        "repeats{}: {n} schedules, {} versions, {} invalid; pairs on one sighash share all rows {}, none {}, some {}",
        if off.is_empty() { String::new() } else { format!(" without '{}' (control)", off[0]) },
        r[0],
        r[4],
        r[1],
        r[2],
        r[3]
    );
}
/// d / c in the ring, if c is invertible.
fn divide(d: &Poly, c: &Poly) -> Option<Poly> {
    let (d, c) = (ntt(d), ntt(c));
    c.iter().all(|&v| v != 0).then(|| intt(&std::array::from_fn(|i| (d[i] as i64 * inv(c[i]) as i64 % Q as i64) as i32)))
}
fn setting(p: &Params, x: &mut Xof) -> (Secret, Shift) {
    let k = Secret::new(p, &x.take());
    let s = first_shift(p, &k.export(p), &x.take(), 0);
    (k, s)
}
/// The number of polynomials of s1 that a host reads from two rows whose masks are equal (sign 1) or add up to 1 (sign -1).
fn read(k: &Secret, s: &Shift, a: &RowWitness, b: &RowWitness, sign: i32) -> usize {
    (0..7)
        .filter(|&j| {
            divide(&std::array::from_fn(|i| a.z[j][i] - sign * b.z[j][i] - (sign < 0) as i32), &std::array::from_fn(|i| a.c[i] - sign * b.c[i]))
                .is_some_and(|y| (0..256).all(|i| y[i] - s.r[j][i] - s.a1[j][i] == k.s1[j][i]))
        })
        .count()
}
fn programs(p: &Params, n: usize) {
    for one in [true, false] {
        let r = par(n, |i| {
            let mut x = rng("programs", i);
            let (k, s) = setting(p, &mut x);
            let (b, b2, mu) = (x.take(), x.take(), x.take());
            let f = |b: &Word, mirror| verify(p, &s.key, &mu, &sign(p, &k, &s, b, &mu, Quirk { mirror, ..Quirk::default() }).unwrap().0).unwrap();
            [(read(&k, &s, &f(&b, false), &f(if one { &b } else { &b2 }, true), -1) == 7) as usize]
        });
        println!(
            "two correct programs under {}: the pair of rows on one message gives all of s1 for {} of {n} messages",
            if one { "one name (control)" } else { "their own names" },
            r[0]
        )
    }
}
fn faults(p: &Params, n: usize) {
    for passes in [1, 2] {
        let r = par(n, |i| {
            let mut x = rng("fault", i);
            let draw = Draw { theta: x.take(), zeta: x.take(), seats: [2, 0, 255, 255] };
            let a = twice_rows(p, &draw, &[Some(Signer::new(x.take(), x.take())), None], &ZERO, &x.take()).unwrap().1.remove(0);
            let (s, mu) = (&a.shift, a.request.mu(p, &a.shift).0);
            let Ok((h, _)) = Signer { passes, quirk: Quirk { mask: Some((a.trials - 1, i % 7)), ..Quirk::default() }, ..a.signer }.answer(p, &a.request) else {
                return [0, 0];
            };
            let (u, v) = (verify(p, &s.key, &mu, &a.reply).unwrap(), verify(p, &s.key, &mu, &h));
            v.map_or([0, 0], |v| [(a.reply != h) as usize, (read(&Secret::new(p, &a.signer.seed), s, &u, &v, 1) >= 6) as usize])
        });
        println!(
            "one fault in the mask of the accepted trial, {}: second valid row in {} of {n} runs, six of the seven polynomials of s1 in {}",
            if passes == 1 { "computing once" } else { "computing twice and comparing" },
            r[0],
            r[1]
        )
    }
}
/// A host that holds the victim's export and note, with an account of its own.
fn thefts(p: &Params) {
    let run = |name: &str, off: &[&str]| {
        let (l, mut x) = (Ledger::default(), rng(name, 0));
        let w = World::new(p, &l, Off(off));
        let ((va, vm), (ta, tm)) = (account(p, &mut x, 1, 1), account(p, &mut x, 1, 1));
        let vg = groups(&w, &mut x, &va, 2);
        let prove = |b: &Body, j: usize, f: &Fact| w.link.prove(&fact(&b.cells[j], j as u64, &b.prev(j), &b.extra[j]), f);
        let v = match name {
            "second head" => {
                let g = groups(&w, &mut x, &ta, 1);
                let mut t = Host::plan(&w, &mut x, &ta, &tm, &[0], g);
                let mut v = Host::plan(&w, &mut x, &va, &vm, &[0], vg[..1].to_vec());
                let open = vg[0].open(&CH, &va.key(&CH), 1, 2);
                let b = &mut t.plan.body;
                b.cells.push(open.word(&CH));
                b.nfs.push(vg[0].nf());
                b.extra.push(v.plan.body.extra[0]);
                v.plan.body = b.clone();
                let f1 = Fact { j: 1, lo: 1, hi: 2, cur: open.clone(), prev: b.cells[0], ..v.witness(&w, 0) };
                let b = b.clone();
                t.value(&w);
                t.plan.values.push(w.value.prove(&value_public(&b.cells[1], &b.nfs[1], 0, 1), &Value { open, group: vg[0].clone() }).unwrap());
                t.plan.links = vec![prove(&b, 0, &t.witness(&w, 0))?, prove(&b, 1, &f1)?];
                let c = t.cache(&w, &mut x);
                let g = Signer::new(tm[0].dev.signer_seed(&LABEL), c.builds[0]).answer(p, &t.request(&c, 0)).unwrap().0;
                t.take(&w, 0, Ok(g));
                t.release(&w)?
            }
            "hidden group" => {
                let mut h = Host::plan(&w, &mut x, &va, &vm, &[0], vg[..1].to_vec());
                let open = vg[1].open(&CH, &va.key(&CH), 0, 1);
                let b = &mut h.plan.body;
                b.cells.push(open.word(&CH));
                b.nfs.push(vg[1].nf());
                b.extra.push(ZERO);
                let b = b.clone();
                let f0 = h.witness(&w, 0);
                let f1 = Fact { head: false, j: 1, cur: open.clone(), prev: b.cells[0], before: f0.cur.clone(), ..f0.clone() };
                h.value(&w);
                h.plan.values.push(w.value.prove(&value_public(&b.cells[1], &b.nfs[1], 0, 1), &Value { open, group: vg[1].clone() }).unwrap());
                h.plan.links = vec![prove(&b, 0, &f0)?, prove(&b, 1, &f1)?];
                h.ask(&w, &mut x, &vm, 0);
                vm[0].dev.log.borrow_mut().retain(|e| e.3 == 2);
                h.release(&w)?
            }
            "sender's inputs" => {
                let g = groups(&w, &mut x, &ta, 1);
                let mut t = Host::plan(&w, &mut x, &ta, &tm, &[0], g);
                t.link(&w);
                let b0 = t.plan.body.clone();
                let mut v = Host::plan(&w, &mut x, &va, &vm, &[0], vg[..1].to_vec());
                v.value(&w);
                t.plan.values = v.plan.values;
                t.plan.body = Body { extra: b0.extra.clone(), ..v.plan.body };
                let c = t.cache(&w, &mut x);
                let g = Signer::new(tm[0].dev.signer_seed(&LABEL), c.builds[0]).answer(p, &t.request(&c, 0)).unwrap().0;
                t.take(&w, 0, Ok(g));
                Version { claimed: vec![fact(&b0.cells[0], 0, &b0.cells[0], &b0.extra[0]).to_vec()], ..t.release(&w)? }
            }
            _ => {
                let (a, ms) = account(p, &mut x, 2, 2);
                let g = groups(&w, &mut x, &a, 1);
                let mut h = Host::plan(&w, &mut x, &a, &ms, &[0, 0], g);
                let b = h.plan.body.clone();
                h.value(&w);
                h.plan.links = vec![prove(&b, 0, &h.witness(&w, 0))?];
                h.approve(&w, &mut x, &ms);
                h.release(&w)?
            }
        };
        (w.mine(&v) && vm[0].dev.approvals() == 0).then_some(())
    };
    for (name, offs) in [
        ("second head", &[&[][..], &["zeros"], &["head is group 0"], &["zeros", "head is group 0"]][..]),
        ("hidden group", &[&[][..], &["range ends last"], &["j < hi"], &["range ends last", "j < hi"]]),
        ("sender's inputs", &[&[][..], &["recompute"]]),
        ("one member twice", &[&[][..], &["seats rise"]]),
    ] {
        println!(
            "theft by {name}: {}",
            offs.iter()
                .map(|o| format!(
                    "{} {}",
                    if o.is_empty() { "all checks".into() } else { format!("without {}", o.join(" and ")) },
                    if run(name, o).is_some() { "SUCCEEDS" } else { "fails" }
                ))
                .collect::<Vec<_>>()
                .join("; ")
        )
    }
    let l = Ledger::default();
    let body = Body { cells: vec![], nfs: vec![], extra: vec![], memo: ZERO, expiry: 100, branch: 1 };
    let v = Version { body, anchor: 0, fee: 1, values: vec![], links: vec![], rows: vec![], claimed: vec![] };
    println!("a version with no groups: {}", if World::new(p, &l, Off(&[])).mine(&v) { "mined" } else { "refused" })
}
/// Signs under a shifted key with any short vector x for which 2^13 t1 - A x is short.
fn sign_with(p: &Params, key: &[u8], x: &V7, mu: &B64) -> Vec<u8> {
    let t1: V8 = unplanes(key);
    let e = zip(&p.f(x, &[ZP; 8]), &t1, |a, t| cen(md(a - (t << 13))));
    let k = Secret { s1: [ZP; 7], s2: [ZP; 8], k0: [0; 64], kappa0: [0; 64] };
    let s = Shift { sr: [0; 64], a: 0, n: 0, salt: [0; 64], a1: [ZP; 7], a2: [ZP; 8], r: *x, t1, e, key: key.to_vec(), kd: ZERO };
    sign(p, &k, &s, &ZERO, mu, Quirk::default()).unwrap().0
}
/// What a thief does with the secret x1 + r behind a row. The secrets are handed to it. It succeeds if a payment is mined with fewer approvals than the
/// threshold.
fn exposed(p: &Params) {
    let run = |name: &str, kind: usize, have: [bool; 2]| {
        let (l, mut x) = (Ledger::default(), rng(name, kind));
        let w = World::new(p, &l, Off(&[]));
        let k = KINDS[kind];
        let (a, ms) = account(p, &mut x, k.0, k.1);
        let g = groups(&w, &mut x, &a, 2);
        let mut h = Host::plan(&w, &mut x, &a, &ms, k.2, g[..1].to_vec());
        h.value(&w);
        h.link(&w);
        let seed = |n: usize| k.2.get(n).map_or_else(|| h.plan.draw.dummy_seed(n as u8), |&s| ms[s].dev.signer_seed(&LABEL));
        let behind = |n: usize, s: &Shift| zip(&zip(&Secret::new(p, &seed(n)).s1, &s.a1, |a, b| a + b), &s.r, |a, b| a + b);
        let mut known: Vec<V7> = (0..2).map(|n| if have[n] { behind(n, &h.plan.shifts[n]) } else { h.plan.shifts[n].r }).collect();
        let mut keys: Vec<Vec<u8>> = h.plan.shifts.iter().map(|s| s.key.clone()).collect();
        let cells = |g: &[Group]| (g.iter().map(|g| g.open(&CH, &a.key(&CH), 0, 1).word(&CH)).collect(), g.iter().map(|g| g.nf()).collect());
        let mut given = None;
        match name {
            "another memo" => h.plan.body.memo = x.take(),
            "a declined version" => {
                h.plan.body.memo = x.take();
                if h.cache(&w, &mut x).sigs[1].is_none() {
                    h.ask(&w, &mut x, &ms, 1)
                }
                let c = h.cache(&w, &mut x);
                given = Some((h.bw(&w, &c), c.sigs[1].clone()?))
            }
            "another note" => {
                (h.plan.body.cells, h.plan.body.nfs) = cells(&g[1..]);
                h.plan.groups = g[1..].to_vec();
                h.value(&w)
            }
            "an edited plan" => {
                let mut f = h.save(&mut x);
                (f.body.cells, f.body.nfs) = cells(&g[1..]);
                f.groups = g[1..].to_vec();
                h.load(&f);
                h.value(&w);
                h.link(&w)
            }
            _ => {
                // The link's witness turns x1 + r into s1. The thief shifts the key again and links it to another note.
                let old = h.witness(&w, 0);
                (h.plan.body.cells, h.plan.body.nfs) = cells(&g[1..]);
                h.plan.groups = g[1..].to_vec();
                let mut f = Fact { rows: old.rows.clone(), ..h.witness(&w, 0) };
                for n in 0..2 {
                    let (lk, seat) = &mut f.rows[n];
                    let s1 = if seat.is_some() { zip(&known[n], &lk.r, |a, b| a - b) } else { [ZP; 7] };
                    if seat.is_none() {
                        lk.h = [ZP; 8]
                    }
                    loop {
                        lk.r = unpack(&x.take::<2912>(), 13, |v| (v - 4096).clamp(-4090, 4090));
                        let v = p.f(&lk.r, &map(&lk.h, |h| h << 11));
                        (lk.t1, lk.e) = (map(&v, |v| p2r(v).0), map(&v, |v| p2r(v).1));
                        if within(&lk.t1, 1, 1022) {
                            break;
                        }
                    }
                    known[n] = zip(&s1, &lk.r, |a, b| a + b);
                    keys[n] = lk.key()
                }
                let b = &mut h.plan.body;
                b.extra[0] = kw(&[p.kd(0, &keys[0]), p.kd(1, &keys[1])]);
                h.plan.links = vec![w.link.prove(&fact(&b.cells[0], 0, &b.prev(0), &b.extra[0]), &f)?];
                h.value(&w)
            }
        }
        let bw = given.as_ref().map_or(ZERO, |g| g.0);
        let mut rows = bw.to_vec();
        for n in 0..2 {
            rows.extend(&keys[n]);
            match &given {
                Some(g) if n == 1 => rows.extend(&g.1),
                _ => {
                    let short = inf(&zip(&p.f(&known[n], &[ZP; 8]), &unplanes::<8>(&keys[n]), |a, t| cen(md(a - (t << 13))))) < 8192;
                    rows.extend(short.then(|| sign_with(p, &keys[n], &known[n], &p.mu(&p.kd(n as u8, &keys[n]), &h.phi(), n as u8, Some(&bw))))?)
                }
            }
        }
        let q = &h.plan;
        let v = Version { body: q.body.clone(), anchor: q.anchor, fee: q.fee, values: q.values.clone(), links: q.links.clone(), rows, claimed: vec![] };
        (w.mine(&v) && (ms.iter().map(|m| m.dev.approvals()).sum::<usize>() as u64) < a.t).then_some(())
    };
    for name in ["another memo", "another note", "a declined version", "an edited plan", "the link's witness"] {
        let o: Vec<String> = [("one signer", 0), ("two signers", 2)]
            .iter()
            .flat_map(|&(who, k)| [("no", [false, false]), ("one", [true, false]), ("both", [true, true])].map(|(n, h)| (who, k, n, h)))
            .map(|(who, k, n, h)| format!("{who}, {n}: {}", if run(name, k, h).is_some() { "SUCCEEDS" } else { "fails" }))
            .collect();
        println!("exposed secrets, {name}: {}", o.join("; "))
    }
}
/// Someone who can write to a stored export but not read it clears one bit at a time, sees whether the host can still link, and restores the bit.
fn overwrites(p: &Params) {
    let mut x = rng("overwrite", 0);
    let (a, ms) = account(p, &mut x, 1, 1);
    let (plain, key): (_, Word) = (ms[0].export.bytes(), x.take());
    for sealed in [false, true] {
        let mut disk = if sealed { seal(&key, &x.take(), &plain) } else { plain.clone() };
        let mut read = vec![0u8; disk.len()];
        for i in 0..8 * disk.len() {
            disk[i / 8] &= !(1 << (i % 8));
            let b = if sealed { unseal(&key, &disk) } else { Some(disk.clone()) };
            if !b.and_then(|b| Export::parse(&b)).is_some_and(|e| e.lk(p) == a.seats[0][1]) {
                disk[i / 8] |= 1 << (i % 8);
                read[i / 8] |= 1 << (i % 8)
            }
        }
        let body = if sealed { &read[32..read.len() - 32] } else { &read[..] };
        let same = body.iter().zip(&plain).filter(|(a, b)| a == b).count();
        println!("overwritten export, {}: the bytes read agree with the export in {same} of {} places", if sealed { "sealed" } else { "unsealed" }, plain.len())
    }
}
/// Two versions with an update between them. The host keeps its cache, or loses it in one of three ways.
fn updates(p: &Params) {
    for up in ["host", "device"] {
        let mut o = vec![];
        for loss in ["cache kept", "older file", "lost key", "forged report"] {
            let same = [0, 2].map(|kind| {
                let (l, mut x) = (Ledger::default(), rng(loss, kind));
                let w = World::new(p, &l, Off(&[]));
                let k = KINDS[kind];
                let (a, ms) = account(p, &mut x, k.0, k.1);
                let g = groups(&w, &mut x, &a, 1);
                let mut h = Host::plan(&w, &mut x, &a, &ms, k.2, g);
                h.value(&w);
                h.link(&w);
                let first = h.save(&mut x);
                h.approve(&w, &mut x, &ms);
                let v = h.release(&w).unwrap();
                if up == "host" {
                    h.build = x.take();
                    h.code = code(&h.build)
                } else {
                    ms[0].dev.build.set(x.take());
                    ms[0].code.set(code(&ms[0].dev.build.get()))
                }
                match loss {
                    "older file" => h.load(&first),
                    "lost key" => {
                        let f = h.save(&mut x);
                        h.key = x.take();
                        h.load(&f)
                    }
                    "forged report" => {
                        let b = x.take();
                        h.take(&w, 0, Err(Some(b)))
                    }
                    _ => {}
                }
                h.approve(&w, &mut x, &ms);
                if h.release(&w).unwrap().rows == v.rows {
                    "repeat"
                } else {
                    "change"
                }
            });
            o.push(format!("{loss} {}/{}", same[0], same[1]))
        }
        println!("rows after an update of the {up}, one signer/two signers: {}", o.join(", "))
    }
    let mut x = rng("enroll", 0);
    let (mut a, ms) = account(p, &mut x, 3, 2);
    a.t = 3;
    println!("enrollment with threshold 3: {}", if ms[0].dev.enroll(&CH, &LABEL, &a, &a.seats[0]).is_some() { "accepted" } else { "refused" })
}
fn main() {
    let n = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(1000);
    let p = &Params::new(Scheme::Twice, CH);
    orders(p);
    changes(p);
    thefts(p);
    exposed(p);
    overwrites(p);
    updates(p);
    repeats(p, n, &[]);
    for o in ["words", "builds name code", "dummy repeats", "one cache"] {
        repeats(p, n / 4, &[o])
    }
    programs(p, 2 * n);
    faults(p, 2 * n);
}
