//! Honest witnesses for the relations that the circuits enforce. A relation reads numbered words, numbers and bits,
//! and the numbers here are those of its Lean definition, which each function names.

use crate::bundle::{birth, Act, Body, Plan};
use crate::chain::Anchor;
use crate::keys::{Approval, Policy};
use crate::net::{tag, Net, C, PORTS, SEAT_BITS};
use crate::signer::Set;
use crate::{num2, Path, W, Z};
use inner::{EpochTree, Read};
use std::collections::{HashMap, VecDeque};

/// Values of a relation's variables. Those not set are 0.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Vars {
    pub w: Vec<W>,
    pub n: Vec<u64>,
    pub b: Vec<bool>,
    /// The relation's own output, where `Rel.moved` shows it at a port as word `FREE` + 1.
    pub moved: W,
}
/// The free word of `Rel.moved`.
pub const FREE: usize = 1_000_000;
fn put<T: Copy + Default>(v: &mut Vec<T>, i: usize, x: T) {
    if v.len() <= i {
        v.resize(i + 1, T::default());
    }
    v[i] = x;
}
impl Vars {
    pub fn w(&mut self, i: usize, x: W) {
        put(&mut self.w, i, x)
    }
    pub fn n(&mut self, i: usize, x: u64) {
        put(&mut self.n, i, x)
    }
    pub fn b(&mut self, i: usize, x: bool) {
        put(&mut self.b, i, x)
    }
    pub fn path(&mut self, o: usize, p: &[(bool, W)]) {
        for (j, s) in p.iter().enumerate() {
            self.b(o + j, s.0);
            self.w(o + j, s.1);
        }
    }
    /// The 64-bit variable i of the compiled relation: word j has 6j to 6j + 3, number j has 6j + 4, bit j has 6j + 5.
    pub fn limb(&self, i: usize) -> u64 {
        let j = i / 6;
        match i % 6 {
            l if j == FREE + 1 && l < 4 => self.moved[l],
            4 => self.n.get(j).copied().unwrap_or(0),
            5 => self.b.get(j).copied().unwrap_or(false) as u64,
            l => self.w.get(j).map_or(0, |w| w[l]),
        }
    }
}

/// A port of an inner proof: in use, a key or the end of a trail, and the lowest epoch.
pub type Port = (bool, W, u64);

/// What an inner proof has to show under the history root of an anchor: for each port, words that are absent
/// from epochs e - 1 down to lo, with the reads that show it. A history proof has the nullifiers under the port's key.
#[derive(Clone)]
pub struct Inner {
    pub service: bool,
    pub hist: W,
    pub ports: [Port; PORTS],
    pub words: Vec<Vec<W>>,
    pub reads: Vec<Vec<Read>>,
}
impl Inner {
    /// None if a word is present.
    pub fn new(service: bool, a: &Anchor, epochs: &[EpochTree], ports: [Port; PORTS], words: Vec<Vec<W>>) -> Option<Inner> {
        let run = |l: &Vec<W>| l.iter().enumerate().map(|(i, g)| epochs[a.e as usize - 1 - i].read(g)).collect();
        Some(Inner { service, hist: a.hist, ports, reads: words.iter().map(run).collect::<Option<_>>()?, words })
    }
    pub fn history(net: &Net, a: &Anchor, epochs: &[EpochTree], ports: [Port; PORTS]) -> Option<Inner> {
        let words = ports.iter().map(|p| if p.0 { (p.2..a.e).rev().map(|e| net.fin(&p.1, e)).collect() } else { vec![] });
        Inner::new(false, a, epochs, ports, words.collect())
    }
}

/// The application's part of a step's witness.
#[derive(Clone, Default)]
pub struct Witness {
    pub id: usize,
    /// The output that the circuit computes.
    pub out: W,
    /// The relations, under their names in `tools/Parts.lean`. A repeated part has the number of its copy appended.
    pub parts: Vec<(String, Vars)>,
    /// The variables of each signature check, in the order of the rows.
    pub sigs: Vec<Vec<u64>>,
    pub inner: Option<Inner>,
}
impl Witness {
    pub fn new(id: usize, out: W, parts: Vec<(&str, Vars)>) -> Witness {
        Witness { id, out, parts: parts.into_iter().map(|p| (p.0.into(), p.1)).collect(), ..Default::default() }
    }
    pub fn part(&self, name: &str) -> &Vars {
        &self.parts.iter().find(|p| p.0 == name).expect("the circuit's part").1
    }
}

/// V for group k (`cutQuad`, in the order of `Tr.vin`). `paths` has the path of each spend under the anchor.
/// Gives the variables and the ports.
pub fn value(net: &Net, plan: &Plan, body: &Body, k: usize, a: &Anchor, paths: &[Option<Path>]) -> (Vars, [Port; PORTS]) {
    let (x, g, mut v) = (body.vpub(net, k), &plan.groups[k], Vars::default());
    v.w.push(a.word);
    v.b.extend([x.first, x.last, x.has_u]);
    v.w.extend([x.prev, x.cell, x.u]);
    for p in x.g {
        v.b.push(p.0);
        v.w.extend([p.1, p.2]);
    }
    v.n.extend([x.vbal, x.fee]);
    v.w.push(x.cm_chg);
    v.n.extend([x.x, a.e]);
    v.w.extend([a.rt, a.hist, a.span, g.gamma, g.link.rho, plan.tau, plan.ground]);
    v.b.extend([k == 0, k == 0 && plan.by_u]);
    v.n.push(g.link.e_max);
    let mut ports = [(false, Z, 0); PORTS];
    for (i, p) in g.pos.iter().enumerate() {
        let idle = vec![(false, Z); net.d_i + net.d_h];
        let (spend, ground, value, wires, path) = match &p.act {
            Act::Spend { note, addr, ground } => {
                let path = paths[i].as_ref().expect("a path for each spend");
                if birth(net, path) < a.e {
                    ports[i] = (true, note.ka(net, addr), birth(net, path));
                }
                (true, *ground, note.v, [addr.nk, note.psi, note.rcm], path)
            }
            Act::Output { note, s } => (false, false, note.v, [*s, note.kappa(net), Z], &idle),
            Act::Unused => (false, false, 0, [Z; 3], &idle),
        };
        v.b.extend([spend, ground, false]);
        v.n.push(value);
        v.w.extend([p.ak, wires[0], p.theta, wires[1], wires[2]]);
        v.b.extend(path.iter().map(|s| s.0));
        v.w.extend(path.iter().map(|s| s.1));
    }
    let prev = &plan.groups[(k + plan.groups.len() - 1) % plan.groups.len()].link;
    v.w.extend([prev.rk, prev.acts, prev.rho]);
    v.n.extend([prev.sum, prev.e_max]);
    v.b.push(prev.owed);
    v.w.push(plan.kappa_chg(net));
    v.n.extend([plan.fee.w, plan.fee.cap]);
    for p in ports {
        v.w.push(p.1);
        v.n.push(p.2);
        v.b.push(p.0);
    }
    v.b.extend((0..C).flat_map(|i| (0..PORTS).map(move |j| i == j && ports[i].0)));
    (v, ports)
}

/// `pay`: V with its history proof.
pub fn pay(
    net: &Net,
    plan: &Plan,
    body: &Body,
    k: usize,
    a: &Anchor,
    paths: &[Option<Path>],
    epochs: &[EpochTree],
) -> Option<Witness> {
    let (mut v, ports) = value(net, plan, body, k, a, paths);
    let out = net.item(&body.vpub(net, k).digest(net), &a.word);
    v.moved = out;
    Some(Witness { inner: Some(Inner::history(net, a, epochs, ports)?), ..Witness::new(5, out, vec![("file", v)]) })
}

/// The openings of tree nodes that a prover knows: a node's tag (true for ls) and its two words.
#[derive(Default, Clone)]
pub struct Book(HashMap<W, (bool, W, W)>);
/// The steps up from a picked word: tag, side and sibling.
pub type Pick = Vec<(bool, bool, W)>;
impl Book {
    pub fn sn(&mut self, net: &Net, a: W, b: W) -> W {
        let y = net.h2(tag::SN, &a, &b);
        self.0.insert(y, (false, a, b));
        y
    }
    pub fn ls(&mut self, net: &Net, a: W, b: W) -> W {
        let y = net.h2(tag::LS, &a, &b);
        self.0.insert(y, (true, a, b));
        y
    }
    /// The full join.
    pub fn join(&mut self, net: &Net, l: &[W]) -> W {
        let mut l = l.to_vec();
        while l.len() > 1 {
            l = l.chunks(2).map(|p| if p.len() == 2 { self.sn(net, p[0], p[1]) } else { p[0] }).collect();
        }
        l.first().copied().unwrap_or(Z)
    }
    pub fn chain(&mut self, net: &Net, from: W, l: &[W]) -> W {
        l.iter().fold(from, |y, x| self.ls(net, y, *x))
    }
    /// The shortest pick of every word within depth d of u.
    pub fn picks(&self, u: W, d: usize) -> impl Fn(&W) -> Option<Pick> {
        let mut up: HashMap<W, Option<(bool, bool, W, W)>> = HashMap::from([(u, None)]);
        let mut queue = VecDeque::from([(u, 0)]);
        while let Some((y, depth)) = queue.pop_front() {
            if let Some(&(t, a, b)) = self.0.get(&y).filter(|_| depth < d) {
                for (x, side, sib) in [(a, false, b), (b, true, a)] {
                    up.entry(x).or_insert_with(|| {
                        queue.push_back((x, depth + 1));
                        Some((t, side, sib, y))
                    });
                }
            }
        }
        move |x| {
            let (mut x, mut p) = (*x, vec![]);
            while let Some((t, side, sib, y)) = *up.get(&x)? {
                p.push((t, side, sib));
                x = y;
            }
            Some(p)
        }
    }
}
/// The bits under which a tree on n leaves is the full join of its first c.
pub fn join_bits(n: usize, c: usize) -> Vec<bool> {
    let (mut n, mut c, mut bits) = (n, c, vec![]);
    while n > 1 {
        bits.extend((0..n / 2).map(|i| 2 * i + 1 < c));
        (n, c) = (n.div_ceil(2), c.div_ceil(2));
    }
    bits
}

/// A child's tree word and anchor, with the path that lifts that anchor if it is neither 0 nor the step's own.
#[derive(Clone)]
pub struct Kid {
    pub y: W,
    pub anchor: W,
    pub lift: Option<Path>,
}
/// The step's anchor and its opening, at words 1 to 4 and number 0.
pub fn anchor(v: &mut Vars, a: &Anchor) {
    for (i, x) in [a.word, a.rt, a.hist, a.span].into_iter().enumerate() {
        v.w(1 + i, x);
    }
    v.n(0, a.e);
}
/// `kidK` at o.
pub fn kid(v: &mut Vars, o: usize, k: &Kid) {
    v.w(o, k.y);
    v.w(o + 1, k.anchor);
    v.b(o, k.lift.is_some());
    v.b(o + 1, k.anchor == Z);
    v.path(o + 2, k.lift.as_deref().unwrap_or(&[]));
}
/// `slotK` at o: a pick of depth 5.
pub fn slot(v: &mut Vars, o: usize, x: W, on: bool, p: &Pick) {
    v.w(o, x);
    v.b(o, on);
    for (j, s) in p.iter().enumerate() {
        v.path(o + 1 + j, &[(s.1, s.2)]);
        v.b(o + 12 + j, s.0);
    }
    v.b(o + 6 + p.len(), true);
}

/// `mg`: the join of two children, or the first alone.
pub fn mg(net: &Net, book: &mut Book, a: &Anchor, kids: [&Kid; 2], both: bool) -> (Witness, W) {
    let mut v = Vars::default();
    anchor(&mut v, a);
    kid(&mut v, 5, kids[0]);
    kid(&mut v, net.lg_e + 9, kids[1]);
    v.b(0, both);
    let y = if both { book.sn(net, kids[0].y, kids[1].y) } else { kids[0].y };
    (Witness::new(6, net.item(&y, &a.word), vec![("app", v)]), y)
}

/// Words that `mv` can add from picks.
pub const MV_PICKS: usize = 16;

fn places(l: &[W]) -> HashMap<W, usize> {
    l.iter().enumerate().map(|(i, x)| (*x, i)).collect()
}
/// The next step of `mv`: whether it takes a word off the first chain, and whether it keeps it.
/// It works toward the target's last word, and drops only words that the rest of the target lacks. `at` has the places in all three.
fn pop(a: &[W], b: &[W], target: &[W], at: &[HashMap<W, usize>; 3]) -> Option<(bool, bool)> {
    let (v, within) = (target.last()?, |x: &W, k: usize, n: usize| at[k].get(x).is_some_and(|p| *p < n));
    let from_a = a.last() == Some(v) || b.last() != Some(v) && within(v, 0, a.len());
    let x = if from_a { a.last()? } else { b.last()? };
    (x == v || !within(x, 2, target.len())).then_some((from_a, x == v))
}
/// What is left of two lists and the target after all the steps of one `mv`.
pub fn unwind(net: &Net, a: &[W], b: &[W], target: &[W]) -> Option<[usize; 3]> {
    let (p, [mut i, mut j, mut t]) = ([a, b, target].map(places), [a.len(), b.len(), target.len()]);
    for _ in 0..net.sizes.mv {
        let (from_a, keep) = pop(&a[..i], &b[..j], &target[..t], &p)?;
        (i, j, t) = (i - from_a as usize, j - !from_a as usize, t - keep as usize);
    }
    Some([i, j, t])
}

/// `mv`: the chain of `target` from the chains of `first` and of `second` followed by `singles`.
/// An empty list is not picked. None if a pick is too deep, the steps do not suffice, or the orders disagree.
pub fn mv(
    net: &Net,
    book: &mut Book,
    a: &Anchor,
    k: &Kid,
    first: &[W],
    second: &[W],
    singles: &[W],
    target: &[W],
) -> Option<(Witness, W)> {
    let mut v = Vars::default();
    anchor(&mut v, a);
    kid(&mut v, 5, k);
    let mut prefixes = |l: &[W]| -> Vec<W> {
        let mut p = vec![Z];
        l.iter().for_each(|x| p.push(book.ls(net, *p.last().unwrap(), *x)));
        p
    };
    let lb = [second, singles].concat();
    let (pa, pb, pt) = (prefixes(first), prefixes(&lb), prefixes(target));
    let (find, s, r) = (book.picks(k.y, 5), net.lg_e + 9, net.lg_e + 315);
    // With no first list, A is the child's word and is never unwound.
    let top = |l: &[W], p: &[W]| if l.is_empty() { k.y } else { p[l.len()] };
    let picked = [(top(first, &pa), true), (top(second, &pb), !second.is_empty())];
    if singles.len() > MV_PICKS {
        return None;
    }
    let more = (0..MV_PICKS).map(|i| singles.get(i).map_or((k.y, false), |x| (*x, true)));
    for (i, (x, on)) in picked.into_iter().chain(more).enumerate() {
        slot(&mut v, s + 17 * i, x, on, &find(&x)?);
    }
    let last = [first, &lb, target].map(places);
    let (mut i, mut j, mut t) = (first.len(), lb.len(), target.len());
    let ra = |i: usize| if first.is_empty() { k.y } else { pa[i] };
    for step in 0..=net.sizes.mv {
        let o = r + 6 * step;
        v.w(o, ra(i));
        v.w(o + 1, pb[j]);
        v.w(o + 2, pt[t]);
        let done = t == 0 || pt[t] == ra(i) || pt[t] == pb[j];
        if step == net.sizes.mv {
            v.b(0, t > 0 && pt[t] == ra(i));
            v.b(1, t > 0 && pt[t] == pb[j]);
            return done.then(|| (Witness::new(7, net.item(&pt[target.len()], &a.word), vec![("app", v)]), pt[target.len()]));
        }
        if done {
            continue;
        }
        let (from_a, keep) = pop(&first[..i], &lb[..j], &target[..t], &last)?;
        let (rest, x) = if from_a { (pa[i - 1], first[i - 1]) } else { (pb[j - 1], lb[j - 1]) };
        (i, j, t) = (i - from_a as usize, j - !from_a as usize, t - keep as usize);
        v.b(o, from_a);
        v.b(o + 1, !from_a);
        v.b(o + 2, keep);
        v.w(o + 3, rest);
        v.w(o + 4, x);
        v.w(o + 5, pt[t]);
    }
    None
}

/// A count of signatures: how many are still needed, the seats used, the message and the account key.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Count {
    pub need: u64,
    pub used: u64,
    pub msg: W,
    pub avk: W,
}
impl Count {
    pub fn word(&self, net: &Net) -> W {
        net.h(tag::OK, &[num2(self.need, self.used), self.msg, self.avk])
    }
}
/// One signature check. An idle check verifies a signature too, under any key and on any message.
pub struct Check<'a> {
    pub active: bool,
    pub policy: &'a Policy,
    pub approval: &'a Approval,
}
/// `coreK` on the variables from s on, with rows at the offsets os. Starts afresh under `policy`, or continues `from`.
pub fn core(
    net: &Net,
    wit: &mut Witness,
    v: &mut Vars,
    s: usize,
    os: &[usize],
    from: Option<Count>,
    msg: W,
    policy: &Policy,
    checks: &[Check],
) -> Count {
    let mut c = from.unwrap_or(Count { need: policy.t, used: 0, msg, avk: policy.avk(net) });
    v.b(s, from.is_some());
    v.n(s, c.need);
    v.n(s + 1, c.used);
    v.n(s + 2, policy.t);
    for (i, x) in [c.msg, c.avk, policy.root(net), policy.hv].into_iter().enumerate() {
        v.w(s + 4 + i, x);
    }
    for (i, (o, x)) in os.iter().zip(checks).enumerate() {
        let (o, seat, m) = (s + o, x.policy.seats[x.approval.seat], x.approval.msg);
        // under a standard signer the check reads the seat's second word, and the circuits hash the two in the other order
        let seat = if net.stock.is_some() { (seat.1, seat.0) } else { seat };
        for (j, w) in [seat.0, seat.1, m, net.h2(tag::ROW, &seat.0, &m)].into_iter().enumerate() {
            v.w(o + j, w);
        }
        v.b(o, x.active);
        v.path(o + 4, &x.policy.path(net, x.approval.seat));
        if x.active {
            (0..1 << SEAT_BITS).for_each(|j| v.b(o + 4 + SEAT_BITS + j, c.used >> j & 1 == 1));
            (c.need, c.used) = (c.need - 1, c.used | 1 << x.approval.seat);
        }
        if net.stock.is_some() {
            wit.sigs.push([&m[..], &x.approval.sig].concat());
            continue;
        }
        wit.parts
            .push((format!("row{i}"), Vars { w: vec![seat.0, m], moved: net.h2(tag::ROW, &seat.0, &m), ..Default::default() }));
        wit.sigs.push(match net.other {
            Some(_) => [&seat.0[..], &m, &x.approval.sig].concat(),
            None => Set::new(&net.chid).circuit_vars(&seat.0, &m, &x.approval.sig).expect("a signature as the signer makes it"),
        });
    }
    c
}
/// `null`: two checks from a fresh count. With `keep` false the output is 0.
pub fn null(net: &Net, msg: W, policy: &Policy, checks: [Check; 2], keep: bool) -> (Witness, Count) {
    let (mut wit, mut v) = (Witness::new(8, Z, vec![]), Vars::default());
    let c = core(net, &mut wit, &mut v, 0, &[8, 12 + SEAT_BITS + (1 << SEAT_BITS)], None, msg, policy, &checks);
    v.b(2, keep);
    wit.out = if keep { net.item(&c.word(net), &Z) } else { Z };
    wit.parts.push(("app".into(), v));
    (wit, c)
}
/// `sgx`: one more check on the count that its child, a `null` or `sgx`, has output under the anchor 0.
pub fn sgx(net: &Net, from: Count, policy: &Policy, check: Check) -> (Witness, Count) {
    let (mut wit, mut v) = (Witness::new(9, Z, vec![]), Vars::default());
    let c = core(net, &mut wit, &mut v, 0, &[8], Some(from), from.msg, policy, &[check]);
    v.w(1, net.item(&from.word(net), &Z));
    v.w(2, from.word(net));
    wit.out = net.item(&c.word(net), &Z);
    wit.parts.push(("app".into(), v));
    (wit, c)
}

/// A witness of S for group k, with its item.
#[derive(Clone)]
pub struct Auth {
    pub words: [W; 6 + C],
    pub numbers: [u64; 3],
    pub item: W,
}
impl Auth {
    pub fn new(net: &Net, plan: &Plan, k: usize) -> Auth {
        let (g, cells, m) = (&plan.groups[k], &plan.head.cells, plan.head.txid(net));
        let prev = cells[(k + cells.len() - 1) % cells.len()];
        let head = [cells[k], m, prev, plan.avk, g.gamma, g.link.rest(net)];
        let words = std::array::from_fn(|i| if i < 6 { head[i] } else { g.pos[i - 6].beta });
        Auth {
            words,
            numbers: [k as u64, 0, cells.len() as u64],
            item: net.h(tag::DS, &[cells[k], m, crate::num(k as u64), prev]),
        }
    }
    /// A witness that anyone can make, for leaves that are not selected.
    pub fn filler(net: &Net) -> Auth {
        let ak = net.h2(tag::OW, &Z, &Z);
        let mut words = [Z; 6 + C];
        words[0] = net.h2(tag::CELL, &net.h(tag::RK, &[Z, ak, ak, ak, ak]), &Z);
        Auth { words, numbers: [0, 0, 1], item: Z }
    }
}
/// `rl`: picks the count `from` (if any) and the full join of `leaves` in its child, makes one check,
/// and joins each leaf with the item of its S. With no `auths` it passes the join on.
#[allow(clippy::too_many_arguments)]
pub fn rl(
    net: &Net,
    book: &mut Book,
    a: &Anchor,
    k: &Kid,
    from: Option<Count>,
    policy: &Policy,
    check: Check,
    leaves: &[W],
    auths: &[Auth],
) -> Option<(Witness, W)> {
    let (mut wit, mut v) = (Witness::new(11, Z, vec![]), Vars::default());
    anchor(&mut v, a);
    kid(&mut v, 5, k);
    let (u, s) = (book.join(net, leaves), net.lg_e + 9);
    let (x, find) = (from.map_or(k.y, |c| c.word(net)), book.picks(k.y, 5));
    slot(&mut v, s, x, false, &find(&x)?);
    slot(&mut v, s + 17, u, false, &find(&u)?);
    let c = core(net, &mut wit, &mut v, s + 34, &[8], from, check.approval.msg, policy, &[check]);
    if !auths.is_empty() && (c.need != 0 || auths.len() != leaves.len()) || leaves.len() > net.sizes.rl {
        return None;
    }
    let (filler, bits) = (Auth::filler(net), join_bits(net.sizes.rl, leaves.len()));
    for i in 0..net.sizes.rl {
        let o = net.lg_e + 55 + SEAT_BITS + (1 << SEAT_BITS) + (C + 12) * i;
        let au = auths.get(i).or(auths.first()).unwrap_or(&filler);
        v.w(o, *leaves.get(i).unwrap_or(&Z));
        v.b(o, i < auths.len());
        v.b(o + 2, *bits.get(i).unwrap_or(&false));
        au.words.iter().enumerate().for_each(|(j, x)| v.w(o + 3 + j, *x));
        au.numbers.iter().enumerate().for_each(|(j, x)| v.n(o + 3 + j, *x));
    }
    let out: Vec<W> = leaves.iter().enumerate().map(|(i, u)| auths.get(i).map_or(*u, |au| book.sn(net, *u, au.item))).collect();
    let y = book.join(net, &out);
    wit.out = net.item(&y, &a.word);
    wit.parts.push(("app".into(), v));
    Some((wit, y))
}

/// The parts that `wr` and `wc` share: `tpR` and `kdR`. Missing children repeat the first.
fn wide_top(net: &Net, book: &mut Book, a: &Anchor, kids: &[Kid], n: usize, chain: bool) -> (Vec<(String, Vars)>, W) {
    let (mut top, mut parts) = (Vars::default(), vec![]);
    top.b(0, chain);
    for i in 0..n {
        let (k, mut v) = (kids.get(i).unwrap_or(&kids[0]), Vars::default());
        anchor(&mut v, a);
        kid(&mut v, 5, k);
        parts.push((format!("kid{i}"), v));
        top.w(1 + i, k.y);
        top.b(1 + i, i < kids.len());
    }
    join_bits(n, kids.len()).into_iter().enumerate().for_each(|(i, b)| top.b(n + 1 + i, b));
    parts.push(("join".into(), top));
    let ys: Vec<W> = kids.iter().map(|k| k.y).collect();
    (parts, if chain { book.chain(net, Z, &ys) } else { book.join(net, &ys) })
}
/// `wr`: the full join of its children, or their chain from 0.
pub fn wr(net: &Net, book: &mut Book, a: &Anchor, kids: &[Kid], chain: bool) -> (Witness, W) {
    let (mut parts, y) = wide_top(net, book, a, kids, net.sizes.wr, chain);
    parts.push(("end".into(), Vars { w: vec![Z, a.word, y], ..Default::default() }));
    (Witness { id: 16, out: net.item(&y, &a.word), parts, ..Default::default() }, y)
}
/// `wc`: the chain of words picked in the join of its children.
pub fn wc(net: &Net, book: &mut Book, a: &Anchor, kids: &[Kid], target: &[W]) -> Option<(Witness, W)> {
    let (mut parts, u) = wide_top(net, book, a, kids, net.sizes.wc, false);
    let (find, d) = (book.picks(u, net.sizes.depth), net.sizes.depth);
    let (mut end, mut y) = (Vars { w: vec![Z, a.word, Z], ..Default::default() }, Z);
    if target.len() > net.sizes.wc * net.sizes.picks {
        return None;
    }
    for i in 0..net.sizes.wc {
        let mut v = Vars { w: vec![Z, u, y], ..Default::default() };
        for j in 0..net.sizes.picks {
            let (o, x) = (3 + (3 * d + 2) * j, target.get(net.sizes.picks * i + j));
            let p = find(x.unwrap_or(&u))?;
            v.w(o, *x.unwrap_or(&u));
            v.b(o, x.is_some());
            for (l, s) in p.iter().enumerate() {
                v.path(o + 1 + l, &[(s.1, s.2)]);
                v.b(o + 1 + l + d, s.0);
            }
            v.b(o + 2 * d + 1 + p.len(), true);
            y = x.map_or(y, |x| book.ls(net, y, *x));
        }
        parts.push((format!("slots{i}"), v));
        end.w.push(y);
    }
    parts.push(("end".into(), end));
    Some((Witness { id: 17, out: net.item(&y, &a.word), parts, ..Default::default() }, y))
}
