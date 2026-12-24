//! Witnesses for the steps. The numbers are those of the variables in Lean's `GateAlgebraRelations` and `GateRelations`.
//! Each function writes what it is given and computes the output. Whether the relation holds is for the prover to find.
use crate::device::*;
use crate::registry::*;
use ledger::chain::Anchor;
use ledger::keys::Policy;
use ledger::net::{tag, Net, C, SEAT_BITS};
use ledger::witness::{anchor, join_bits, kid, slot, Auth, Book, Kid, Vars, Witness};
use ledger::{num2, W, Z};
use prover::hash::words_from;
use shifted_keys::ring::planes;
use shifted_keys::signer::Link;

pub fn owe(net: &Net, x: &W, d: &W) -> W {
    net.h2(OWE, x, d)
}
/// x, bare or under a debt.
pub fn under(net: &Net, x: W, d: Option<W>) -> W {
    d.map_or(x, |d| owe(net, &x, &d))
}
/// The word ok: approvals still needed, the first seat that may count, the message and the account.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Count {
    pub need: u64,
    pub from: u64,
    pub msg: W,
    pub avk: W,
}
impl Count {
    pub fn start(net: &Net, policy: &Policy, msg: W) -> Count {
        Count { need: policy.t, from: 0, msg, avk: policy.avk(net) }
    }
    pub fn word(&self, net: &Net) -> W {
        net.h(tag::OK, &[num2(self.need, self.from), self.msg, self.avk])
    }
    fn seat(self, p: usize) -> Count {
        Count { need: self.need.wrapping_sub(1), from: p as u64 + 1, ..self }
    }
}
/// One check of a hidden signature. An idle check verifies a signature too, under any key.
#[derive(Clone, Copy)]
pub struct Check<'a> {
    pub active: bool,
    pub policy: &'a Policy,
    pub approval: &'a Approval,
}
/// The countdown that a step continues (`on`) or starts.
#[derive(Clone, Copy)]
pub struct Run<'a> {
    pub on: bool,
    pub count: Count,
    pub policy: &'a Policy,
}
/// `coreK` on the variables from s on, with rows at the offsets os.
fn core(net: &Net, wit: &mut Witness, v: &mut Vars, s: usize, os: &[usize], r: Run, checks: &[Check]) -> Count {
    let mut c = r.count;
    v.b(s, r.on);
    [c.need, c.from, r.policy.t].into_iter().enumerate().for_each(|(i, x)| v.n(s + i, x));
    [c.msg, c.avk, r.policy.root(net), r.policy.hv].into_iter().enumerate().for_each(|(i, x)| v.w(s + 4 + i, x));
    for (i, (o, x)) in os.iter().zip(checks).enumerate() {
        let (o, seat, m) = (s + o, x.policy.seats[x.approval.seat], x.approval.msg);
        let row = net.h2(tag::ROW, &seat.0, &m);
        [seat.0, seat.1, m, row].into_iter().enumerate().for_each(|(j, w)| v.w(o + j, w));
        v.b(o, x.active);
        v.path(o + 4, &x.policy.path(net, x.approval.seat));
        c = if x.active { c.seat(x.approval.seat) } else { c };
        wit.parts.push((format!("row{i}"), Vars { w: vec![seat.0, m], moved: row, ..Default::default() }));
        wit.sigs.push(x.approval.vars.to_vec());
    }
    c
}
/// An opening of owe at o. Without a debt the bit is off, and the second word is `free`.
fn open(v: &mut Vars, o: usize, x: W, d: Option<W>, free: W) {
    v.b(o, d.is_some());
    v.w(o, x);
    v.w(o + 1, d.unwrap_or(free));
}
/// A slot that picks x in the tree. A word that is not there gets an empty path.
fn pick(v: &mut Vars, o: usize, book: &Book, tree: W, x: W) {
    slot(v, o, x, false, &book.picks(tree, 5)(&x).unwrap_or_default());
}
fn done(mut wit: Witness, v: Vars, out: W) -> Witness {
    wit.parts.push(("app".into(), v));
    Witness { out, ..wit }
}

/// `null`: two checks from a fresh count. With `keep` false the output is 0.
pub fn null(net: &Net, r: Run, checks: [Check; 2], keep: bool) -> (Witness, Count) {
    let (mut wit, mut v) = (Witness::new(8, Z, vec![]), Vars::default());
    let c = core(net, &mut wit, &mut v, 0, &[8, 12 + SEAT_BITS], r, &checks);
    v.b(2, keep);
    (done(wit, v, if keep { net.item(&c.word(net), &Z) } else { Z }), c)
}
/// `sgx`: one more check on the count that its child outputs, bare or under a debt. The output has the anchor 0.
pub fn sgx(net: &Net, child: &Kid, r: Run, debt: Option<W>, check: Check) -> (Witness, Count, W) {
    let (mut wit, mut v) = (Witness::new(9, Z, vec![]), Vars::default());
    let c = core(net, &mut wit, &mut v, 0, &[8], r, &[check]);
    [net.item(&child.y, &child.anchor), child.y, child.anchor].into_iter().enumerate().for_each(|(i, w)| v.w(1 + i, w));
    open(&mut v, SEAT_BITS + 12, r.count.word(net), debt, Z);
    let y = under(net, c.word(net), debt);
    (done(wit, v, net.item(&y, &Z)), c, y)
}

/// A leaf of rl's tree: the word, its opening under the second debt, whether slot 0's value replaces it, and an S to join.
#[derive(Clone, Default)]
pub struct Leaf {
    pub u: W,
    pub opened: Option<W>,
    pub put: bool,
    pub auth: Option<Auth>,
}
/// `rl` picks two words in its child: `first` under the debt d0, and the join of the leaves, under d1 if `open1`.
#[derive(Clone)]
pub struct Rl<'a> {
    pub first: W,
    pub d0: Option<W>,
    pub run: Run<'a>,
    pub check: Check<'a>,
    pub leaves: Vec<Leaf>,
    pub d1: W,
    pub open1: bool,
    /// the output is under a debt; d0 = d1; `first` joins on the left; d1 is owed; S replaces leaf 0
    pub wrap: bool,
    pub equal: bool,
    pub left: bool,
    pub owed: bool,
    pub replace: bool,
}
pub fn rl(net: &Net, book: &mut Book, a: &Anchor, k: &Kid, x: &Rl) -> (Witness, W) {
    let (mut wit, mut v) = (Witness::new(11, Z, vec![]), Vars::default());
    anchor(&mut v, a);
    kid(&mut v, 5, k);
    let (s, at) = (net.lg_e + 9, |i: usize| net.lg_e + 55 + SEAT_BITS + (C + 12) * i);
    let u = book.join(net, &x.leaves.iter().map(|l| l.u).collect::<Vec<_>>());
    pick(&mut v, s, book, k.y, under(net, x.first, x.d0));
    pick(&mut v, s + 17, book, k.y, under(net, u, x.open1.then_some(x.d1)));
    core(net, &mut wit, &mut v, s + 34, &[8], x.run, &[x.check]);
    let (filler, bits, e, mut out) = (Auth::filler(net), join_bits(GROUPS, x.leaves.len()), at(GROUPS), vec![]);
    v.b(0, x.replace);
    for i in 0..GROUPS {
        let (o, l) = (at(i), x.leaves.get(i).cloned().unwrap_or_default());
        let au = l.auth.as_ref().unwrap_or(&filler);
        v.w(o, l.u);
        v.w(o + 1, l.opened.unwrap_or(Z));
        [l.auth.is_some(), l.opened.is_some(), *bits.get(i).unwrap_or(&false)]
            .into_iter()
            .enumerate()
            .for_each(|(j, b)| v.b(o + j, b));
        v.b(e + 9 + i, l.put);
        au.words.iter().enumerate().for_each(|(j, x)| v.w(o + 3 + j, *x));
        au.numbers.iter().enumerate().for_each(|(j, x)| v.n(o + 3 + j, *x));
        let y = if l.put { x.first } else { l.opened.unwrap_or(l.u) };
        out.extend((i < x.leaves.len()).then(|| match &l.auth {
            Some(au) if i == 0 && x.replace => au.item,
            Some(au) => book.sn(net, y, au.item),
            None => y,
        }));
    }
    open(&mut v, e, x.first, x.d0, Z);
    open(&mut v, e + 2, u, x.open1.then_some(x.d1), x.d1);
    [x.wrap, x.equal, x.left, false, x.owed].into_iter().enumerate().for_each(|(j, b)| v.b(e + 4 + j, b));
    let t = book.join(net, &out);
    let t = if x.left { book.sn(net, x.first, t) } else { t };
    let d = x.d0.map_or(x.d1, |d0| if x.owed && !x.equal { net.h2(tag::SN, &d0, &x.d1) } else { d0 });
    let y = under(net, t, x.wrap.then_some(d));
    (done(wit, v, net.item(&y, &a.word)), y)
}

/// `kdK`: a child read without a lift, or none, and the two words picked in it. `root` is the child's output.
#[derive(Clone, Copy)]
pub struct Child {
    pub root: W,
    pub has: bool,
    pub y: W,
    pub anchor: W,
    pub picks: [W; 2],
}
fn child(v: &mut Vars, book: &Book, c: &Child) {
    [(1, c.root), (5, c.y), (6, c.anchor)].into_iter().for_each(|x| v.w(x.0, x.1));
    v.b(5, c.has);
    pick(v, 7, book, c.y, c.picks[0]);
    pick(v, 24, book, c.y, c.picks[1]);
}
/// What `lj` reads of a link.
#[derive(Clone, Copy)]
pub struct Seat {
    pub seat: usize,
    pub ak: W,
    pub beside: W,
    pub kd: W,
    pub xi: W,
    pub txid: W,
}
/// `lj`: counts a seat, and adds the debt to `debt`. With `join` the second pick stays beside the count.
/// Returns the count, its debts and the output's tree.
pub fn lj(
    net: &Net,
    book: &mut Book,
    c: &Child,
    leaf: W,
    r: Run,
    debt: Option<W>,
    s: &Seat,
    join: bool,
) -> (Witness, Count, W, W) {
    let (mut wit, mut v) = (Witness::new(LJ, Z, vec![]), Vars::default());
    child(&mut v, book, c);
    v.w(2, leaf);
    v.w(3, s.txid);
    v.b(0, join);
    open(&mut v, 41, r.count.word(net), debt, Z);
    let n = core(net, &mut wit, &mut v, 43, &[], r, &[]).seat(s.seat);
    v.b(51, true);
    [s.ak, s.kd, r.policy.seats[s.seat].0, s.beside, s.xi].into_iter().enumerate().for_each(|(i, w)| v.w(51 + i, w));
    v.path(56, &r.policy.path(net, s.seat));
    let k = net.h2(DEBT, &net.h2(TX, &net.h2(COV, &s.xi, &r.count.msg), &s.txid), &s.kd);
    let d = debt.map_or(k, |d| book.sn(net, d, k));
    let t = owe(net, &n.word(net), &d);
    let y = if join { book.sn(net, t, c.picks[1]) } else { t };
    (done(wit, v, net.item(&y, &c.anchor)), n, d, y)
}

/// A step of the machine (bits split, paid, swap, hold is empty, see, next) or of the walk (pop, pay, emit, emit the row word,
/// see, next), with the words a0, a1, r0, r1, q0, q1.
#[derive(Clone, Copy, Default)]
pub struct Move {
    pub b: [bool; 6],
    pub w: [W; 6],
}
impl Move {
    pub fn new(bits: &[usize], w: [W; 6]) -> Move {
        Move { b: std::array::from_fn(|i| bits.contains(&i)), w }
    }
}
/// `rj` and `jn`. The first pick is x, under `debt`. `rows` is the row leaf's output, or for jn a third pick.
/// ends: hold is empty, all paid, spill in, rest of A, rest of R, spill out, join.
#[derive(Clone)]
pub struct Pay {
    pub id: usize,
    pub x: W,
    pub debt: Option<W>,
    pub rows: W,
    pub machine: Vec<Move>,
    pub walk: Vec<Move>,
    pub out: W,
    pub left: W,
    pub ends: [bool; 7],
}
pub fn rj(net: &Net, book: &mut Book, c: &Child, p: &Pay) -> (Witness, W) {
    let (mut v, jn, e) = (Vars::default(), p.id == JN, p.ends);
    let sn = |a: &W, b: &W| net.h2(tag::SN, a, b);
    child(&mut v, book, c);
    if jn {
        pick(&mut v, 41, book, c.y, p.rows);
    } else {
        v.w(2, p.rows);
    }
    v.w(3, p.left);
    v.w(4, p.out);
    open(&mut v, 58, p.x, p.debt, Z);
    e.into_iter().enumerate().for_each(|(i, b)| v.b(60 + i, b));
    let mut s = [p.debt.unwrap_or(Z), Z, p.rows];
    let walk = if jn { WALK_JN } else { WALK };
    assert!(p.machine.len() <= MACHINE && p.walk.len() <= walk);
    for i in 0..MACHINE + walk {
        let Move { b, w } = if i < MACHINE { p.machine.get(i) } else { p.walk.get(i - MACHINE) }.copied().unwrap_or_default();
        if i == MACHINE {
            let (d, x) = (if e[0] { s[0] } else { sn(&s[1], &s[0]) }, if p.debt.is_some() { p.x } else { c.picks[0] });
            s = [under(net, x, (p.debt.is_some() && !e[1]).then_some(d)), if e[2] { p.left } else { p.out }, s[2]];
        }
        let r = if b[5] { w[2] } else { s[2] };
        s = if i >= MACHINE {
            [if b[0] { w[0] } else { s[0] }, if b[2] { w[5] } else { s[1] }, r]
        } else {
            let u = if b[1] {
                Z
            } else if b[0] {
                w[1]
            } else {
                s[0]
            };
            match (b[0], b[2]) {
                (true, _) => [
                    w[0],
                    if b[1] {
                        s[1]
                    } else if b[3] {
                        u
                    } else {
                        sn(&s[1], &u)
                    },
                    r,
                ],
                (_, true) => [s[1], u, r],
                _ => [u, s[1], r],
            }
        };
        let o = 67 + 9 * i;
        w.iter().chain(&s).enumerate().for_each(|(j, x)| v.w(o + j, *x));
        b.into_iter().enumerate().for_each(|(j, x)| v.b(o + j, x));
    }
    let y = if e[5] {
        let x = if jn { book.sn(net, s[0], s[2]) } else { s[0] };
        book.sn(net, x, net.h2(SPILL, &s[1], &p.out))
    } else if e[6] {
        book.sn(net, p.out, c.picks[1])
    } else {
        p.out
    };
    (done(Witness::new(p.id, Z, vec![]), v, net.item(&y, &c.anchor)), y)
}
/// `wq`: the list of a row leaf, as a step's output.
pub fn wq(net: &Net, list: W) -> Witness {
    done(Witness::new(RA[2].2, Z, vec![]), Vars { w: vec![Z, list], ..Default::default() }, net.item(&list, &Z))
}

/// The witness of a link leaf or a row leaf: the variables of each part, and the words of each copy of the region.
pub struct Plain {
    pub id: usize,
    pub out: W,
    /// the frame's variables from 20 on
    pub frame: Vec<u64>,
    pub ties: Vec<Vec<u64>>,
    pub list: Vars,
    pub words: Vec<Vec<u64>>,
}
pub fn lk(net: &Net, ring: &Ring, k: &Link, ak: W, kd: W) -> Plain {
    let tie = words_from(&[&k.key()[..], &k.salt, &planes(&k.h, 12)].concat());
    let words = vec![ring.link.witness(k)];
    Plain { id: LK, out: net.h2(LINKS, &ak, &kd), frame: [ak, kd].concat(), ties: vec![tie], list: Vars::default(), words }
}
/// The chain of the rows' debts, on the smallest leaf that takes them. The first row fills the places left over.
pub fn ra(net: &Net, book: &mut Book, ring: &Ring, rows: &[&Row]) -> Plain {
    ra_on(net, book, ring, rows, RA.iter().position(|r| r.0 >= rows.len()).expect("at most 32 rows"))
}
/// The same on the leaf RA[size].
pub fn ra_on(net: &Net, book: &mut Book, ring: &Ring, rows: &[&Row], size: usize) -> Plain {
    let (n, id, _) = RA[size];
    let (mut list, mut ties, mut words) = (Vars::default(), vec![], vec![]);
    for i in 0..n {
        let r = rows.get(i).unwrap_or(&rows[0]);
        [(1 + i, r.k), (n + 2 * i + 2, r.f), (n + 2 * i + 3, r.kd)].into_iter().for_each(|x| list.w(x.0, x.1));
        list.b(1 + i, i < rows.len());
        ties.push([words_from(&r.bytes[..shifted_keys::signer::KEY]), r.f.to_vec()].concat());
        words.push(if i < rows.len() {
            ring.row.witness(&r.witness, &b32(&r.kd), &b32(&r.f), None, 0)
        } else {
            Vec::clone(&words[0])
        });
    }
    let out = book.chain(net, Z, &rows.iter().map(|r| r.k).collect::<Vec<_>>());
    Plain { id, out, frame: vec![], ties, list, words }
}
