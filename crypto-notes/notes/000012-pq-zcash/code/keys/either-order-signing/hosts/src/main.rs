//! Hosts, devices and carriers for both schemes of the page, with real rows and ideal proofs.
use shifted_keys::{keccak::*, many, model::*, signer::*, wire::*, words::*};
use std::time::Instant;
const CH: Chain = Chain { net: 1, id: [0x11; 32] };
const LABEL: Word = [1; 32];
const COVER: u64 = 204;
type K1<'a> = (&'a Params, Link);
type K4<'a> = (&'a many::Params, many::Link);
const KINDS: [(usize, u64, &[usize]); 4] = [(1, 1, &[0]), (3, 1, &[1]), (2, 2, &[0, 1]), (16, 2, &[3, 15])];
struct Member<E> {
    dev: Device,
    export: E,
    tag: Word,
}
fn account<E>(x: &mut Xof, n: usize, t: u64, export: impl Fn(&Word) -> (E, Word)) -> (Account, Vec<Member<E>>) {
    let d: Vec<_> = (0..n)
        .map(|_| {
            let d = Device::new(x.take(), x.take());
            let e = export(&d.signer_seed(&LABEL));
            (d, e)
        })
        .collect();
    let a = Account { t, seats: d.iter().map(|(d, e)| [e.1, d.uw(&LABEL)]).collect(), hv: x.take() };
    let m = d.into_iter().enumerate().map(|(i, (dev, e))| Member { tag: dev.enroll(&CH, &LABEL, &a, &a.seats[i]).unwrap(), dev, export: e.0 }).collect();
    (a, m)
}
/// The part of a plan that both schemes share: one account, one range, and the value proofs.
#[derive(Clone)]
struct Draft {
    acct: Account,
    who: Vec<usize>,
    groups: Vec<Group>,
    body: Body,
    fee: u64,
    values: Vec<Vec<u8>>,
}
impl Draft {
    fn new(l: &Ledger, x: &mut Xof, a: &Account, who: &[usize], c: usize, token: Option<Word>) -> Draft {
        let mut groups: Vec<Group> = (0..c)
            .map(|_| {
                let n = l.mint(x, a.key(&CH), 10);
                Group::new(x, Some(n), 5, 3)
            })
            .collect();
        if let Some(t) = token {
            groups[0].cover = cover(&t, &groups.get(1).map_or(ZERO, |g| g.open(&CH, &a.key(&CH), 0, c as u64).word(&CH)))
        }
        let body = Body {
            cells: groups.iter().map(|g| g.open(&CH, &a.key(&CH), 0, c as u64).word(&CH)).collect(),
            nfs: groups.iter().map(|g| g.nf()).collect(),
            extra: vec![],
            memo: x.take(),
            expiry: 100,
            branch: 1,
        };
        Draft { acct: a.clone(), who: who.to_vec(), groups, body, fee: 1, values: vec![] }
    }
    fn open(&self, j: usize) -> Open {
        self.groups[j].open(&CH, &self.acct.key(&CH), 0, self.groups.len() as u64)
    }
    fn value(&mut self, v: &impl Proofs<Value>) {
        self.values = (0..self.groups.len())
            .map(|j| {
                v.prove(&value_public(&self.body.cells[j], &self.body.nfs[j], 0, self.fee), &Value { open: self.open(j), group: self.groups[j].clone() })
                    .unwrap()
            })
            .collect()
    }
    fn valued(&self, v: &impl Proofs<Value>) -> bool {
        (0..self.body.cells.len()).all(|j| self.values.get(j).is_some_and(|p| v.verify(&value_public(&self.body.cells[j], &self.body.nfs[j], 0, self.fee), p)))
    }
    /// The seat of row n of group l, if it is a signer's.
    fn real(&self, l: usize, n: usize) -> Option<usize> {
        if l == 0 {
            self.who.get(n).copied()
        } else {
            None
        }
    }
    fn witness<K>(&self, m: &Word, l: usize, keys: Vec<K>) -> GroupLink<K> {
        let (a, c) = (&self.acct, self.groups.len());
        GroupLink {
            a: self.body.cells[l],
            ap: self.body.prev(l),
            m: *m,
            l: l as u64,
            lo: 0,
            hi: c as u64,
            t: a.t,
            cur: self.open(l),
            prev: self.open((l + c - 1) % c),
            au: a.key(&CH),
            root: a.root(&CH),
            hv: a.hv,
            rows: keys
                .into_iter()
                .enumerate()
                .map(|(n, k)| self.real(l, n).map_or((ZERO, [(false, ZERO); DEPTH]), |s| (a.seats[s][1], a.path(&CH, s))).into_row(k))
                .collect(),
        }
    }
    fn shown<E>(&self, m: &Member<E>) -> Shown {
        Shown { label: LABEL, au: self.acct.key(&CH), tag: m.tag, body: self.body.clone(), lo: 0, groups: self.groups.clone() }
    }
}
trait IntoRow {
    fn into_row<K>(self, k: K) -> RowLink<K>;
}
impl IntoRow for (Word, Path) {
    fn into_row<K>(self, k: K) -> RowLink<K> {
        RowLink { k, uw: self.0, path: self.1 }
    }
}

// One message per key
struct Row {
    ex: Export,
    q: Request,
    s: Shift,
    sig: Option<Vec<u8>>,
}
struct One<'a> {
    p: &'a Params,
    d: Draft,
    rows: Vec<Vec<Row>>,
    links: Vec<Vec<u8>>,
}
fn ask1(p: &Params, d: &Device, s: &Shown, q: &Request, off: Off) -> Option<Vec<u8>> {
    let Request::Tower { phi, build, .. } = q else { return None };
    off.need("d_item", *build == d.build.get() && *phi == s.body.item(&CH, &s.body.sighash(&CH), s.lo as usize))?;
    d.approve(&CH, s, off)?;
    Signer { passes: 2, ..Signer::new(d.signer_seed(&LABEL), d.build.get()) }.answer(p, q).ok().map(|r| r.0)
}
impl<'a> One<'a> {
    /// Draws all rows for the current sighash and builds, and signs the dummies.
    fn draw(p: &'a Params, d: Draft, ms: &[Member<Export>], x: &mut Xof) -> One<'a> {
        let m = d.body.sighash(&CH);
        let rows = (0..d.groups.len())
            .map(|l| {
                (0..2)
                    .map(|n| {
                        let mut q = |build| Request::Tower { build, theta: x.take(), a: 0, n: n as u8, kd: ZERO, phi: d.body.item(&CH, &m, l) };
                        match d.real(l, n) {
                            Some(s) => {
                                let ex = ms[s].export.clone();
                                let (q, s) = q(ms[s].dev.build.get()).draw(p, &ex);
                                Row { ex, q, s, sig: None }
                            }
                            None => {
                                let q = q([7; 32]);
                                let y = dummy(p, x.take(), q).unwrap();
                                Row { ex: y.export, q: y.request, s: y.shift, sig: Some(y.reply) }
                            }
                        }
                    })
                    .collect()
            })
            .collect();
        One { p, d, rows, links: vec![] }
    }
    fn witness(&self, l: usize) -> GroupLink<K1<'a>> {
        self.d.witness(&self.d.body.sighash(&CH), l, self.rows[l].iter().map(|r| (self.p, Link::new(self.p, &r.ex, &r.s))).collect())
    }
    fn link(&mut self, pr: &impl Proofs<GroupLink<K1<'a>>>) {
        self.links = (0..self.rows.len())
            .map(|l| {
                let w = self.witness(l);
                pr.prove(&w.public(&CH), &w).unwrap()
            })
            .collect()
    }
    fn approve(&mut self, ms: &[Member<Export>]) {
        for (n, &s) in self.d.who.iter().enumerate() {
            self.rows[0][n].sig = ask1(self.p, &ms[s].dev, &self.d.shown(&ms[s]), &self.rows[0][n].q, Off(&[]))
        }
    }
    /// The finishing step: every row of the first group verifies under the key that the draw determines.
    fn release(&self) -> Option<Vec<Vec<Vec<u8>>>> {
        let m = self.d.body.sighash(&CH);
        self.rows
            .iter()
            .enumerate()
            .map(|(l, g)| {
                g.iter()
                    .enumerate()
                    .map(|(n, r)| {
                        let row = [&r.s.key[..], r.sig.as_ref()?].concat();
                        (l > 0 || verify_row(self.p, &row, &self.d.body.item(&CH, &m, l), n as u8).is_some()).then_some(row)
                    })
                    .collect()
            })
            .collect()
    }
}
/// A link and two rows of this length for each group
fn shaped(d: &Draft, links: &[Vec<u8>], rows: &[Vec<Vec<u8>>], row: usize) -> bool {
    let n = d.body.cells.len();
    links.len() == n && rows.len() == n && rows.iter().all(|g| g.len() == 2 && g.iter().all(|r| r.len() == row))
}
fn check1<'a>(p: &Params, d: &Draft, v: &impl Proofs<Value>, pr: &impl Proofs<GroupLink<K1<'a>>>, links: &[Vec<u8>], rows: &[Vec<Vec<u8>>]) -> bool {
    let m = d.body.sighash(&CH);
    d.valued(v)
        && shaped(d, links, rows, ROW)
        && (0..links.len()).all(|l| {
            let phi = d.body.item(&CH, &m, l);
            pr.verify(&[&phi, &rows[l][0][..KEY], &rows[l][1][..KEY]].concat(), &links[l])
                && (0..2).all(|n| verify_row(p, &rows[l][n], &phi, n as u8).is_some())
        })
}
fn ex1(p: &Params) -> impl Fn(&Word) -> (Export, Word) + '_ {
    move |s| {
        let e = Signer::new(*s, ZERO).export(p);
        let k = e.lk(p);
        (e, k)
    }
}
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn one(p: &Params, time: bool) {
    let (mut ok, mut t) = (0, vec![]);
    for i in 0..72 {
        let (l, mut x, k) = (Ledger::default(), rng("one", i), KINDS[i / 6 % 4]);
        let (v, pr) = (Ideal::new(1, |x, w| l.value(&CH, x, w)), Ideal::new(2, |x, w: &GroupLink<K1>| w.holds(&CH, x, Off(&[]))));
        let (a, ms) = account(&mut x, k.0, k.1, ex1(p));
        let d = Draft::new(&l, &mut x, &a, k.2, 1 + i / 24, None);
        let mut h = One::draw(p, d, &ms, &mut x);
        for s in ORDERS[i % 6] {
            match s {
                b'V' => h.d.value(&v),
                b'L' => h.link(&pr),
                _ => h.approve(&ms),
            }
        }
        let z = Instant::now();
        let r = h.release().unwrap();
        t.push(z.elapsed().as_secs_f64() * 1e3);
        ok += (check1(p, &h.d, &v, &pr, &h.links, &r) && l.mine(&h.d.body) && r.concat().iter().all(|r| r.len() == 7232)) as usize
    }
    if time {
        return println!("one message: host's work after approval, two rows verified and assembled, median {:.2} ms", median(t));
    }
    println!("one message: six orders, four kinds of account, one to three groups: {ok} of 72 mined, rows of 7,232 bytes");
    let mut o = vec![];
    for ch in ["fee", "expiry", "memo", "other signers", "new build"] {
        let (l, mut x) = (Ledger::default(), rng(ch, 0));
        let (v, pr) = (Ideal::new(1, |x, w| l.value(&CH, x, w)), Ideal::new(2, |x, w: &GroupLink<K1>| w.holds(&CH, x, Off(&[]))));
        let (a, ms) = account(&mut x, 3, 2, ex1(p));
        let d = Draft::new(&l, &mut x, &a, &[0, 1], 2, None);
        let mut h = One::draw(p, d, &ms, &mut x);
        h.d.value(&v);
        h.link(&pr);
        h.approve(&ms);
        let (old, mut need) = (h.release().unwrap(), vec![]);
        match ch {
            "fee" => h.d.fee = 2,
            "expiry" => h.d.body.expiry += 1,
            "memo" => h.d.body.memo = x.take(),
            "other signers" => h.d.who = vec![0, 2],
            _ => ms[1].dev.build.set(x.take()),
        }
        if !h.d.valued(&v) {
            h.d.value(&v);
            need.push("value proofs")
        }
        if !check1(p, &h.d, &v, &pr, &h.links, &old) || ch == "other signers" || ch == "new build" {
            h.approve(&ms);
            assert!(h.release().is_none_or(|r| !check1(p, &h.d, &v, &pr, &h.links, &r))); // the old draw cannot serve
            h = One::draw(p, h.d, &ms, &mut x);
            h.link(&pr);
            h.approve(&ms);
            need.push("approvals and links")
        }
        let mut rows = h.release().unwrap();
        assert!(check1(p, &h.d, &v, &pr, &h.links, &rows) && !check1(p, &h.d, &v, &pr, &h.links, &rows[..1]));
        rows[0][1].truncate(9);
        assert!(!check1(p, &h.d, &v, &pr, &h.links, &rows));
        o.push(format!("{ch}: {}", need.join(" and ")))
    }
    println!("one message, what a change needs again: {}", o.join("; "));
    let mut x = rng("once", 0);
    let (l, (a, ms)) = (Ledger::default(), account(&mut x, 1, 1, ex1(p)));
    let d = Draft::new(&l, &mut x, &a, &[0], 1, None);
    let h = One::draw(p, d, &ms, &mut x);
    let (r, s) = (&h.rows[0][0], h.d.shown(&ms[0]));
    let first = ask1(p, &ms[0].dev, &s, &r.q, Off(&[])).unwrap();
    let (mut same, mut second, mut keys) = (0, 0, 0);
    for i in 0..200 {
        same += (ask1(p, &ms[0].dev, &s, &r.q, Off(&[])).unwrap() == first) as usize;
        let (mut s, mut q) = (s.clone(), r.q.clone());
        let Request::Tower { phi, build, .. } = &mut q else { panic!() };
        let dev = Device::new(ms[0].dev.seed, *build);
        if i % 2 == 0 {
            s.body.memo = x.take();
            *phi = s.body.item(&CH, &s.body.sighash(&CH), 0)
        } else {
            *build = x.take();
            dev.build.set(*build)
        }
        second += ask1(p, &dev, &s, &q, Off(&[])).is_some() as usize;
        keys += (q.draw(p, &r.ex).1.key == r.s.key) as usize
    }
    println!("one reply per key: the same request gets the same reply {same} of 200 times; with another message or build and the same draw, {second} of 200 are answered under the old key and {keys} lead to it");
}
/// For each rule of the link relation, a witness that breaks that rule alone; then three rules of the device.
fn rules(p: &Params) {
    let (l, mut x) = (Ledger::default(), rng("rules", 0));
    let (a, ms) = account(&mut x, 3, 2, ex1(p));
    let d = Draft::new(&l, &mut x, &a, &[0, 2], 2, None);
    let h = One::draw(p, d, &ms, &mut x);
    let (junk, other) = (x.take::<32>(), h.witness(1).rows[0].k.clone());
    let mut bad = vec![];
    let reseal = |w: &mut GroupLink<K1>| {
        w.au = policy(&CH, w.t, &w.root, &w.hv);
        for o in [&mut w.cur, &mut w.prev] {
            o.os = o.beta.map(|b| own(&CH, &w.au, &b));
            o.al = range(&CH, &o.zeta, w.lo, w.hi)
        }
        w.a = w.cur.word(&CH);
        w.ap = w.prev.word(&CH)
    };
    let names = [
        "keys", "l_item", "l_cell", "l_h", "l_al", "l_lo", "l_hi", "l_au", "l_thT", "l_th1", "l_ring", "l_rng", "l_root", "l_rise", "l_pcell", "l_prng",
        "l_pau",
    ];
    for r in names {
        let mut w = h.witness(r.starts_with("l_p") as usize + (r == "l_hi") as usize);
        assert!(w.holds(&CH, &w.public(&CH), Off(&[])));
        let mut x = None;
        match r {
            "keys" => {
                let mut y = w.public(&CH);
                y[40] ^= 1;
                x = Some(y)
            }
            "l_item" => {
                let mut y = w.public(&CH);
                y[0] ^= 1;
                x = Some(y)
            }
            "l_cell" => w.a = junk,
            "l_h" => {
                w.cur.os[3] = junk;
                w.a = w.cur.word(&CH)
            }
            "l_al" => {
                w.cur.al = junk;
                w.a = w.cur.word(&CH)
            }
            "l_lo" => {
                w.lo = 1;
                reseal(&mut w)
            }
            "l_hi" => {
                w.hi = 1;
                reseal(&mut w)
            }
            "l_au" => w.t = 1,
            "l_thT" => {
                w.t = 3;
                reseal(&mut w)
            }
            "l_th1" => {
                w.t = 0;
                w.root = junk;
                reseal(&mut w)
            }
            "l_ring" => w.rows[0].k.1.t1 = other.1.t1,
            "l_rng" => {
                let s = if w.rows[0].k.1.t1[0][0] > 2 { 2 } else { -2 };
                w.rows[0].k.1.e[0][0] += 8192 * s;
                w.rows[0].k.1.t1[0][0] -= s
            }
            "l_root" => w.rows[1].k = other.clone(),
            "l_rise" => w.rows[1] = w.rows[0].clone(),
            "l_pcell" => w.ap = junk,
            "l_prng" => {
                w.prev.al = junk;
                w.ap = w.prev.word(&CH)
            }
            _ => {
                w.prev.os[0] = junk;
                w.ap = w.prev.word(&CH)
            }
        }
        let x = x.unwrap_or(w.public(&CH));
        if w.holds(&CH, &x, Off(&[])) || !w.holds(&CH, &x, Off(&[r])) {
            bad.push(r)
        }
    }
    let dev = ["d_tag", "d_cell", "d_item"];
    for r in dev {
        let mut s = h.d.shown(&ms[0]);
        match r {
            "d_tag" => s.tag = junk,
            "d_cell" => s.groups[1].pay = 1,
            _ => s.body.memo = junk,
        }
        if ask1(p, &ms[0].dev, &s, &h.rows[0][0].q, Off(&[])).is_some() || ask1(p, &ms[0].dev, &s, &h.rows[0][0].q, Off(&[r])).is_none() {
            bad.push(r)
        }
    }
    println!(
        "rules: {} false link witnesses and {} false requests, each refused, and accepted once its rule is removed; exceptions {bad:?}",
        names.len(),
        dev.len()
    );
}

// Many messages per key
struct Row4 {
    seed: Option<Word>,
    ex: many::Export,
    theta: B64,
    s: many::Shift,
}
struct Many<'a> {
    p: &'a many::Params,
    bound: bool,
    d: Draft,
    token: Word,
    rows: Vec<Vec<Row4>>,
    links: Vec<Vec<u8>>,
    key: Word,
}
/// What a carrier holds before approval: the body with its value proofs, the sealed links, the requests and the kit.
struct Package {
    d: Draft,
    links: Vec<u8>,
    kit: Vec<u8>,
    mac: Word,
    requests: Vec<many::Request>,
}
fn cover(token: &Word, next: &Word) -> Word {
    CH.h(COVER, &[token, next])
}
fn read(bound: bool, b: &Body) -> Word {
    if bound {
        b.bound(&CH)
    } else {
        ZERO
    }
}
fn message(bound: bool, b: &Body, l: usize) -> Word {
    CH.h(tag::SIGNED, &[&b.item(&CH, &read(bound, b), l), &b.sighash(&CH)])
}
fn ask4(p: &many::Params, bound: bool, d: &Device, s: &Shown, q: &many::Request, rnd: &Word) -> Option<Vec<u8>> {
    (q.ob == s.body.item(&CH, &ZERO, s.lo as usize) && q.m == message(bound, &s.body, s.lo as usize)).then_some(())?;
    d.approve(&CH, s, Off(&[]))?;
    many::answer(p, &d.signer_seed(&LABEL), &d.build.get(), rnd, q, many::Quirk::default(), true).ok().map(|r| r.0)
}
fn kit_keys(tags: &[B64]) -> (Word, Word) {
    let mut x = f("kit", &[tags.as_flattened()]);
    (x.take(), x.take())
}
impl<'a> Many<'a> {
    fn draw(p: &'a many::Params, bound: bool, d: Draft, token: Word, ms: &[Member<many::Export>], x: &mut Xof) -> Many<'a> {
        let rows = (0..d.groups.len())
            .map(|l| {
                (0..2)
                    .map(|n| {
                        let seed = d.real(l, n).is_none().then(|| x.take());
                        let ex = seed.map_or_else(|| ms[d.who[n]].export.clone(), |s| many::Secret::new(p, &s).export(p));
                        let (theta, s, _) = many::draw(p, &ex, &d.body.item(&CH, &ZERO, l), n as u8, x);
                        Row4 { seed, ex, theta, s }
                    })
                    .collect()
            })
            .collect();
        Many { p, bound, d, token, rows, links: vec![], key: x.take() }
    }
    fn link(&mut self, pr: &impl Proofs<GroupLink<K4<'a>>>) {
        let m = read(self.bound, &self.d.body);
        self.links = (0..self.rows.len())
            .map(|l| {
                let w = self.d.witness(&m, l, self.rows[l].iter().map(|r| (self.p, many::Link::new(&r.ex, &r.s))).collect());
                pr.prove(&w.public(&CH), &w).unwrap()
            })
            .collect()
    }
    fn request(&self, l: usize, n: usize) -> many::Request {
        let r = &self.rows[l][n];
        many::Request { theta: r.theta, ob: self.d.body.item(&CH, &ZERO, l), n: n as u8, kd: r.s.kd, m: message(self.bound, &self.d.body, l) }
    }
    /// The kit holds the links' key, the token, the signers' shifted keys and the dummies' seeds and draws. One code authenticates it, and another ties it to the sealed links and the sighash.
    fn package(&self, x: &mut Xof) -> Package {
        let requests: Vec<_> = (0..self.d.who.len()).map(|n| self.request(0, n)).collect();
        let (k, a) = kit_keys(&requests.iter().zip(&self.rows[0]).map(|(q, r)| many::reply_tag(self.p, &r.ex.kappa0, &r.s, &q.m, q.n)).collect::<Vec<_>>());
        let mut m = [self.key, self.token].concat();
        for r in self.rows.iter().flatten() {
            match r.seed {
                Some(s) => {
                    m.extend(s);
                    m.extend(r.theta)
                }
                None => m.extend(many::key_bytes(&r.s.t1)),
            }
        }
        let links = if self.bound { seal(&self.key, &ZERO, &self.links.concat()) } else { self.links.concat() };
        Package { mac: f("kit-tie", &[&a, &self.d.body.sighash(&CH), &links]).take(), kit: seal(&k, &x.take(), &m), links, requests, d: self.d.clone() }
    }
}
struct Sent {
    links: Vec<Vec<u8>>,
    rows: Vec<Vec<Vec<u8>>>,
    token: Word,
}
fn check4<'a>(p: &many::Params, bound: bool, d: &Draft, pr: &impl Proofs<GroupLink<K4<'a>>>, s: &Sent, only: impl Fn(usize, usize) -> bool) -> bool {
    shaped(d, &s.links, &s.rows, many::ROW)
        && (!bound || cover(&s.token, d.body.cells.get(1).unwrap_or(&ZERO)) == d.groups[0].cover)
        && (0..d.body.cells.len()).all(|l| {
            pr.verify(&[&d.body.item(&CH, &read(bound, &d.body), l), &s.rows[l][0][..many::KEY], &s.rows[l][1][..many::KEY]].concat(), &s.links[l])
                && (0..2).all(|n| !only(l, n) || many::verify(p, &s.rows[l][n], &message(bound, &d.body, l), n as u8).is_some())
        })
}
/// The carrier: opens the kit with the replies' tags, signs the dummies, and checks links and replies.
fn carry<'a>(p: &many::Params, bound: bool, k: &Package, replies: &[Vec<u8>], pr: &impl Proofs<GroupLink<K4<'a>>>, x: &mut Xof) -> Option<Sent> {
    let (signers, groups) = (k.d.who.len(), k.d.groups.len());
    (replies.len() == signers && signers <= 2 && groups > 0 && replies.iter().all(|r| r.len() == many::SIG + 64)).then_some(())?;
    let (key, a) = kit_keys(&replies.iter().map(|r| arr64(&r[many::SIG..])).collect::<Vec<_>>());
    let m = unseal(&key, &k.kit)?;
    (f("kit-tie", &[&a, &k.d.body.sighash(&CH), &k.links]).take() == k.mac).then_some(())?;
    (m.len() == 64 + signers * many::KEY + (2 * groups - signers) * 96).then_some(())?;
    let links = if bound { unseal(&m[..32], &k.links)? } else { k.links.clone() };
    (links.len() >= groups).then_some(())?;
    let mut at = 64;
    let rows = (0..groups)
        .map(|l| {
            (0..2)
                .map(|n| {
                    if k.d.real(l, n).is_some() {
                        at += many::KEY;
                        Some([&m[at - many::KEY..at], &replies[n][..many::SIG]].concat())
                    } else {
                        at += 96;
                        let sk = many::Secret::new(p, m[at - 96..at - 64].try_into().unwrap());
                        let s = many::shift(p, &sk.export(p), &arr64(&m[at - 64..at]), &k.d.body.item(&CH, &ZERO, l), n as u8)?;
                        let mu = p.mu(&s.kd, &message(bound, &k.d.body, l), n as u8);
                        let sig = many::sign(p, &sk, &s, &[7; 32], &mu, &x.take(), false, many::Quirk::default()).ok()?.0;
                        Some([many::key_bytes(&s.t1), sig].concat())
                    }
                })
                .collect()
        })
        .collect::<Option<_>>()?;
    let s = Sent { links: links.chunks(links.len() / groups).map(|c| c.to_vec()).collect(), rows, token: m[32..64].try_into().unwrap() };
    check4(p, bound, &k.d, pr, &s, |l, n| k.d.real(l, n).is_some()).then_some(s)
}
fn ex4(p: &many::Params) -> impl Fn(&Word) -> (many::Export, Word) + '_ {
    move |s| {
        let e = many::Secret::new(p, s).export(p);
        let k = e.lk(p);
        (e, k)
    }
}
fn replies(h: &Many, ms: &[Member<many::Export>], x: &mut Xof) -> Vec<Vec<u8>> {
    h.d.who.iter().enumerate().map(|(n, &s)| ask4(h.p, h.bound, &ms[s].dev, &h.d.shown(&ms[s]), &h.request(0, n), &x.take()).unwrap()).collect()
}
fn many(p: &many::Params, time: bool) {
    let (mut ok, mut t) = (0, [vec![], vec![]]);
    for i in 0..if time { 400 } else { 96 } {
        let (l, mut x, k, bound) = (Ledger::default(), rng("many", i), KINDS[i / 6 % 4], time || i < 48);
        let (v, pr) = (Ideal::new(1, |x, w| l.value(&CH, x, w)), Ideal::new(2, |x, w: &GroupLink<K4>| w.holds(&CH, x, Off(&[]))));
        let (a, ms) = account(&mut x, k.0, k.1, ex4(p));
        let token = x.take();
        let d = Draft::new(&l, &mut x, &a, k.2, if time { 1 } else { 1 + i / 24 % 2 }, Some(token));
        let mut h = Many::draw(p, bound, d, token, &ms, &mut x);
        let mut r = vec![];
        for s in ORDERS[i % 6] {
            match s {
                b'V' => h.d.value(&v),
                b'L' => h.link(&pr),
                _ => r = replies(&h, &ms, &mut x),
            }
        }
        let pk = h.package(&mut x);
        let z = Instant::now();
        let s = carry(p, bound, &pk, &r, &pr, &mut x).unwrap();
        t[k.2.len() - 1].push(z.elapsed().as_secs_f64() * 1e3);
        ok += (h.d.valued(&v) && check4(p, bound, &h.d, &pr, &s, |_, _| true) && l.mine(&h.d.body) && s.rows.concat().iter().all(|r| r.len() == 7992)) as usize
    }
    if time {
        return println!(
            "many messages: carrier's work after approval, without the link's verifier, mean {:.2} ms for one signer and a dummy, {:.2} ms for two signers",
            t[0].iter().sum::<f64>() / t[0].len() as f64,
            t[1].iter().sum::<f64>() / t[1].len() as f64
        );
    }
    println!(
        "many messages: six orders, four kinds of account, one or two groups, bound and free links: {ok} of 96 mined through a carrier, rows of 7,992 bytes"
    );
    for bound in [true, false] {
        let mut o = vec![];
        for ch in ["fee", "expiry", "branch", "memo", "new build"] {
            let (l, mut x) = (Ledger::default(), rng(ch, 4));
            let (v, pr) = (Ideal::new(1, |x, w| l.value(&CH, x, w)), Ideal::new(2, |x, w: &GroupLink<K4>| w.holds(&CH, x, Off(&[]))));
            let (a, ms) = account(&mut x, 2, 2, ex4(p));
            let token = x.take();
            let d = Draft::new(&l, &mut x, &a, &[0, 1], 1, Some(token));
            let mut h = Many::draw(p, bound, d, token, &ms, &mut x);
            h.d.value(&v);
            h.link(&pr);
            let (mut r, mut need, mut kit) = (replies(&h, &ms, &mut x), vec![], h.package(&mut x));
            let old = carry(p, bound, &kit, &r, &pr, &mut x).unwrap();
            match ch {
                "fee" => h.d.fee = 2,
                "expiry" => h.d.body.expiry += 1,
                "branch" => h.d.body.branch += 1,
                "memo" => h.d.body.memo = x.take(),
                _ => ms[1].dev.build.set(x.take()),
            }
            if !h.d.valued(&v) {
                h.d.value(&v);
                need.push("a value proof".into())
            }
            if !check4(p, bound, &h.d, &pr, &old, |_, _| false) {
                h.link(&pr);
                need.push("a link".into())
            }
            if !check4(p, bound, &h.d, &pr, &Sent { links: h.links.clone(), rows: old.rows.clone(), token }, |_, _| true) || ch == "new build" {
                r = replies(&h, &ms, &mut x);
                need.push("approvals".into())
            }
            kit.d = h.d.clone();
            if carry(p, bound, &kit, &r, &pr, &mut x).is_none() {
                kit = h.package(&mut x);
                need.push("a kit".into())
            }
            let new = carry(p, bound, &kit, &r, &pr, &mut x).unwrap();
            if ch == "expiry" {
                assert!(old.links == new.links && (0..2).all(|n| old.rows[0][n][..many::KEY] == new.rows[0][n][..many::KEY]));
                need.push(format!("{} bytes change", 2 * many::SIG))
            }
            o.push(format!("{ch}: {}", need.join(", ")))
        }
        println!("many messages, {} link, what a change needs again: {}", if bound { "bound" } else { "free" }, o.join("; "))
    }
    let (l, mut x) = (Ledger::default(), rng("kit", 0));
    let pr = Ideal::new(2, |x, w: &GroupLink<K4>| w.holds(&CH, x, Off(&[])));
    let (a, ms) = account(&mut x, 2, 2, ex4(p));
    let token = x.take();
    let d = Draft::new(&l, &mut x, &a, &[0, 1], 1, Some(token));
    let mut h = Many::draw(p, true, d, token, &ms, &mut x);
    h.link(&pr);
    let (k, r) = (h.package(&mut x), replies(&h, &ms, &mut x));
    let opens = |t: &[B64]| unseal(&kit_keys(t).0, &k.kit).is_some();
    let t: Vec<B64> = r.iter().map(|r| arr64(&r[many::SIG..])).collect();
    let by_export = {
        let s = k.requests[1].shift(p, &ms[1].export).unwrap();
        many::reply_tag(p, &ms[1].export.kappa0, &s, &k.requests[1].m, 1)
    };
    h.d.body.expiry += 1;
    let later = arr64(&replies(&h, &ms, &mut x)[1][many::SIG..]);
    h.d.body.expiry -= 1;
    let mut flips = 0;
    for i in 0..k.kit.len() + k.links.len() + 32 {
        let mut b = Package { d: k.d.clone(), links: k.links.clone(), kit: k.kit.clone(), mac: k.mac, requests: vec![] };
        *b.kit.iter_mut().chain(&mut b.links).chain(&mut b.mac).nth(i).unwrap() ^= 1;
        flips += carry(p, true, &b, &r, &pr, &mut x).is_some() as usize
    }
    let mut s = carry(p, true, &k, &r, &pr, &mut x).unwrap();
    // Short or missing replies, a short kit under the right key, and missing, short or surplus rows and links are refused.
    for bad in [vec![], r[..1].to_vec(), vec![r[0].clone(), r[1][..100].to_vec()]] {
        assert!(carry(p, true, &k, &bad, &pr, &mut x).is_none())
    }
    let short = Package { d: k.d.clone(), links: k.links.clone(), kit: seal(&kit_keys(&t).0, &ZERO, &[0; 20]), mac: k.mac, requests: vec![] };
    assert!(carry(p, true, &short, &r, &pr, &mut x).is_none());
    let edits: [fn(&mut Sent); 5] =
        [|s| s.links.push(vec![]), |s| s.links.clear(), |s| s.rows.clear(), |s| drop(s.rows[0].pop()), |s| s.rows[0][1].truncate(9)];
    for edit in edits {
        let mut y = Sent { links: s.links.clone(), rows: s.rows.clone(), token: s.token };
        edit(&mut y);
        assert!(!check4(p, true, &h.d, &pr, &y, |_, _| true))
    }
    s.token[0] ^= 1;
    println!("kit of {} bytes for two signers: opens with both tags {}, one tag {}, one tag and the other export {}, a tag for another expiry {}; altered bytes accepted {flips}; wrong token accepted {}",
        k.kit.len(), opens(&t), opens(&[t[0], [0; 64]]), opens(&[t[0], by_export]), opens(&[t[0], later]), check4(p, true, &h.d, &pr, &s, |_, _| true));
}
fn main() {
    let time = std::env::args().nth(1).as_deref() == Some("time");
    let (p, q) = (Params::new(Scheme::Tower, CH), many::Params::new(CH));
    one(&p, time);
    if !time {
        rules(&p)
    }
    many(&q, time);
}
