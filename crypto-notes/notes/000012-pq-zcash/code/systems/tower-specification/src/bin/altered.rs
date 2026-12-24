//! altered DIR : false and true variants of the witnesses that payments writes for 64 payments, with the library's verdicts.
//! Each variant changes a few fields, and is written as it is and again with every hash above those fields recomputed, so
//! that a single check is left to refuse it. circuits/altered.py compares the verdicts with those of the circuits.
//! With the feature graded it writes S only, and adds groups of accounts under the spread rule.
use ledger::checks::*;
use ledger::device::one_time_account;
use ledger::history::h_ka;
use ledger::net::{tag, Net};
use ledger::statement::*;
use ledger::synthetic::*;
use ledger::vars::*;
use ledger::word::*;
use std::io::Write;

type V = (VPub, VWit);
type S = (SPub, SWit);
type Edit<T> = Box<dyn Fn(&mut T)>;
const V_CHECKS: [Ck; 26] = [ANC, XE, LINK, CELL, NEW1, NEW_OK, KEEP, RHO, CLR_U, HAS_U, X1, WMAX, CAPW, FEE, CM_F, RNG, G0, G1, PATH, CLR, KIND,
                            VZERO, COVER, slot(16), slot(17), slot(18)];
const S_CHECKS: [Ck; 11] = [S_OPEN, S_LO, S_HI, slot(57), slot(58), slot(59), slot(60), slot(61), slot(62), slot(63), slot(64)];

/// Recomputes what is a hash of the witness: the pairs, the root for the first spend, the anchor and the descriptors.
fn repair_v(net: &Net, (x, w): &mut V) {
    for (g, p) in x.pairs.iter_mut().zip(&w.pos).filter(|y| y.0 .0) {
        (g.1, g.2) = p.pair(net, w.rho, w.e);
    }
    if let Some((_, p)) = x.pairs.iter().zip(&w.pos).find(|y| y.0 .0 && y.1.spend) {
        w.rt = net.climb(tag::NODE, p.cm(net, w.rho), &p.path);
    }
    x.anchor = net.anchor(w.e, w.rt, w.hist, w.span);
    x.prev = w.prev.descriptor(net);
    x.a = w.opening(net, x).descriptor(net);
    if x.last {
        x.cm_chg = net.cm_change(w.kappa_chg, x.a, w.w.wrapping_sub(x.fee));
    }
}

fn repair_s(net: &Net, (x, w): &mut S) {
    let head = &w.auth[0];
    w.avk = policy(net, head.ns[0], head.ws[0], head.ws[1]);
    if net.p.spread && head.ns[0] > net.p.r as u64 {
        let gamma = |z, k, b| net.gamma(net.h(211, &[z, [k, b, net.p.r as u64, 0]]), w.lo, w.hi);
        let before = gamma(head.ws[3], (if x.j > 0 { x.j } else { w.hi }).wrapping_sub(1), head.ns[2]);
        let handles = std::iter::once(net.ak(w.avk, head.ws[5])).chain(head.ws[6..].iter().copied());
        (w.gamma, x.prev) = (gamma(head.ws[2], x.j, head.ns[1]), net.h(tag::CELL, &[net.rk(before, handles), head.ws[4]]));
    }
    x.a = net.h(tag::CELL, &[net.rk(w.gamma, w.betas.iter().map(|b| net.ak(w.avk, *b))), w.rest]);
}

macro_rules! edits {
    ($l:ident, $t:ident; $($name:literal => $f:expr),* $(,)?) => { $($l.push(Box::new(move |$t| { $f; }));)* };
}
macro_rules! fields {
    ($l:ident, $t:ident, words $($w:expr),*; numbers $($n:expr),*; bits $($b:expr),*; $values:expr) => {
        $(for limb in [0, 3] { edits!($l, $t; "word" => $w[limb] ^= 1 << 63); })*
        $(for y in $values { edits!($l, $t; "number" => $n = y); }
          edits!($l, $t; "number" => $n = $n.wrapping_add(1), "number" => $n = $n.wrapping_sub(1));)*
        $(edits!($l, $t; "bit" => $b ^= true);)*
    };
}

fn edits_v(net: &Net) -> Vec<Edit<V>> {
    let (mut l, max): (Vec<Edit<V>>, u64) = (vec![], net.p.max);
    let values = [0, 1, 1 << 24, 1 << 32, max, max + 1, 1 << 63, u64::MAX];
    fields!(l, t, words t.0.anchor, t.0.prev, t.0.a, t.0.u, t.0.cm_chg, t.1.rt, t.1.hist, t.1.span, t.1.gamma, t.1.rho, t.1.tau, t.1.ground,
            t.1.prev.rk, t.1.prev.acts, t.1.prev.rho, t.1.kappa_chg;
            numbers t.0.vbal, t.0.fee, t.0.e, t.1.e, t.1.e_max, t.1.prev.sigma, t.1.prev.e_max, t.1.w, t.1.feemax;
            bits t.0.first, t.0.last, t.0.has_u, t.1.new, t.1.by_u, t.1.prev.owed; values);
    let (d, high) = (net.p.d_i + net.p.d_h, net.p.d_i + net.p.lg_e as usize);
    for i in 0..net.p.c {
        fields!(l, t, words t.0.pairs[i].1, t.0.pairs[i].2, t.1.pos[i].ak, t.1.pos[i].x, t.1.pos[i].theta, t.1.pos[i].f, t.1.pos[i].t,
                t.1.pos[i].path[0].1, t.1.pos[i].path[d - 1].1;
                numbers t.1.pos[i].v;
                bits t.0.pairs[i].0, t.1.pos[i].spend, t.1.pos[i].by_cm, t.1.pos[i].virt, t.1.pos[i].path[0].0, t.1.pos[i].path[high - 1].0,
                t.1.pos[i].path[high].0, t.1.pos[i].path[d - 1].0; values);
        for j in 0..net.p.m {
            edits!(l, t; "pick" => t.1.history.picks[i].bs[j] ^= true);
        }
        // with the other positions unused, the root follows this position's path
        let alone = move |t: &mut V| t.0.pairs.iter_mut().enumerate().filter(|y| y.0 != i).for_each(|y| *y.1 = (false, ZERO, ZERO));
        edits!(l, t; "alone" => alone(t), "alone, born earlier" => { alone(t); t.1.pos[i].path[high..].iter_mut().for_each(|s| s.0 = false) },
               "alone, born in the last epoch" => { alone(t); t.1.pos[i].path[high..].iter_mut().for_each(|s| s.0 = true) });
    }
    for j in 0..net.p.m {
        fields!(l, t, words t.1.history.ports[j].ws[0]; numbers t.1.history.ports[j].ns[0]; bits t.1.history.ports[j].bs[0]; [0, 1 << 24, u64::MAX]);
    }
    for y in values {
        edits!(l, t; "epoch" => (t.0.e, t.1.e) = (y, y), "epoch and bound" => (t.0.e, t.1.e, t.1.e_max) = (y, y, y),
               "fee note" => (t.0.fee, t.1.feemax, t.1.w) = (y, y, y));
    }
    edits!(l, t;
        "later group, new" => t.0.first = false,
        "later group, other rho" => { (t.0.first, t.1.new) = (false, false); t.1.prev.rho[0] = !t.1.rho[0] },
        "later group, same rho" => (t.0.first, t.1.new, t.1.prev.rho) = (false, false, t.1.rho),
        "first group, same rho" => (t.1.new, t.1.prev.rho) = (false, t.1.rho),
        "later group, owed" => { (t.0.first, t.1.new, t.1.prev.rho, t.1.prev.owed) = (false, false, t.1.rho, true); t.1.pos.iter_mut().for_each(|p| p.by_cm = false) },
        "ground u" => (t.1.by_u, t.0.has_u, t.0.u) = (true, true, t.1.ground),
        "ground u, not shown" => (t.1.by_u, t.0.has_u, t.0.u) = (true, false, t.1.ground),
        "ground u, another u" => (t.1.by_u, t.0.has_u) = (true, true),
        "no reads" => t.1.history.reads.clear(),
        "a port off, with its key" => t.1.history.ports[0].bs[0] = false,
        "no picks" => t.1.history.picks.iter_mut().for_each(|r| r.bs.fill(false)),
    );
    let n = net.without(&[]);
    edits!(l, t; "a port for the output" => {
        let (p, j) = (t.1.pos[3].keyed(&n, true), n.p.m - 1);
        (t.1.history.ports[j].ws[0], t.1.history.ports[j].bs[0], t.1.history.picks[3].bs[j]) = (h_ka(&n, &p.1), true, true)
    });
    l
}

fn edits_s(net: &Net) -> Vec<Edit<S>> {
    let mut l: Vec<Edit<S>> = vec![];
    fields!(l, t, words t.0.a, t.0.txid, t.0.prev, t.1.avk, t.1.gamma, t.1.rest, t.1.betas[0], t.1.betas[3], t.1.auth[0].ws[0], t.1.auth[0].ws[1];
            numbers t.0.j, t.1.lo, t.1.hi, t.1.auth[0].ns[0]; bits t.1.auth[1].path[0].0; [0, 1, 2, 3, 1 << 32, 1 << 63, u64::MAX]);
    if net.p.spread {
        fields!(l, t, words t.1.auth[0].ws[2], t.1.auth[0].ws[3], t.1.auth[0].ws[4], t.1.auth[0].ws[5], t.1.auth[0].ws[8];
                numbers t.1.auth[0].ns[0], t.1.auth[0].ns[1], t.1.auth[0].ns[2]; bits ; [0, 4, 5, 15, 16, 17, 1 << 63, u64::MAX]);
    }
    edits!(l, t; "rows swapped" => t.1.auth.swap(1, 2), "one row twice" => t.1.auth[2] = t.1.auth[1].clone());
    for k in 1..=net.p.r {
        fields!(l, t, words t.1.auth[k].ws[0], t.1.auth[k].ws[1], t.1.auth[k].path[0].1, t.1.auth[k].path[3].1; numbers ; bits t.1.auth[k].path[3].0; [0]);
    }
    l
}

/// accepted, the one check that refuses, or several
fn verdict(net: &Net, checks: &[Ck], holds: impl Fn(&Net) -> bool) -> String {
    if holds(net) {
        return "accepted".into();
    }
    checks.iter().find(|c| holds(&net.without(&[**c]))).map_or("several".into(), |c| format!("{c:?}"))
}

fn main() {
    let net = &Net::standard();
    let shape = Shape { seed: 1, payments: 64, epochs: 25, offset: 4000, filler: 3000, oldest: false, wide: false, repeat: false };
    let witnessed = |shape: &Shape| -> Vec<Witnessed> { payments(net, shape, |_, _| ()).1.iter().flat_map(|y| y.version.witnessed(net, &y.signatures)).collect() };
    let groups = witnessed(&shape);
    let dir = std::path::PathBuf::from(std::env::args().nth(1).expect("altered DIR"));
    let file = |name: &str| std::io::BufWriter::new(std::fs::File::create(dir.join(name)).unwrap());
    let ports = |y: &Witnessed| y.v.1.history.ports.iter().filter(|r| r.bs[0]).count();
    let find = |f: &dyn Fn(&Witnessed) -> bool| groups.iter().position(f).expect("a payment of this kind");

    // V: a payment with two old notes, and the one with the fewest
    let (mut vars, mut list, mut again) = (file("altered.v"), file("altered.v.list"), vec![]);
    let bases = [find(&|y| ports(y) == 2), (0..groups.len()).min_by_key(|i| ports(&groups[*i])).unwrap()];
    for base in bases.into_iter().filter(|_| !net.p.spread) {
        let old = &groups[base].v;
        for edit in edits_v(net) {
            for repair in [false, true] {
                let mut t = old.clone();
                edit(&mut t);
                if repair {
                    repair_v(net, &mut t);
                }
                let outer = verdict(net, &V_CHECKS, |n| check_v_outer(n, &t.0, &t.1).is_ok());
                // the history proof of the payment serves, or a new one is made from the runs of the ports in use
                let same = (t.1.hist, &t.1.history.ports, &t.1.history.reads) == (old.1.hist, &old.1.history.ports, &old.1.history.reads);
                let used: Vec<W> = old.1.history.ports.iter().zip(&t.1.history.ports).filter(|y| y.1.bs[0]).map(|y| y.0.ws[0]).collect();
                t.1.history.reads.retain(|r| used.contains(r.ws.last().unwrap()));
                let whole = if t.1.history.inner(net, &t.1.hist).is_ok() { &outer } else if outer == "accepted" { "history" } else { "several" };
                vars.write_all(&limbs_to_bytes(&Vars::of_v(&t.0, &t.1).limbs())).unwrap();
                writeln!(list, "{} {outer} {whole} {}", if same { base } else { groups.len() + again.len() }, hex(&t.0.item(net))).unwrap();
                if !same {
                    again.push(Witnessed { v: t, ..groups[base].clone() });
                }
            }
        }
    }
    std::fs::create_dir_all(dir.join("again")).unwrap();
    for (name, parts) in files(net, &again).into_iter().filter(|f| f.0 == "v.vars" || f.0.starts_with("reads")) {
        file(&format!("again/{name}")).write_all(&parts.flatten().collect::<Vec<u8>>()).unwrap();
    }

    // S: a single owner, whose two rows are equal; two of three; and a one-time account for groups 2 to 4
    let mut bases: Vec<Witnessed> = [1, 2].map(|t| groups[find(&|y| y.s.1.auth[0].ns[0] == t)].clone()).into();
    let (key, quorum) = one_time_account(net, num(1));
    let mut y = bases[0].clone();
    (y.s.0.j, y.s.1.lo, y.s.1.hi, y.s.1.auth) = (2, 2, 5, quorum.rows(net, &[0]));
    repair_s(net, &mut y.s);
    y.signatures = vec![key.sign(&y.owed(net)[0].1).unwrap(); net.p.r];
    bases.push(y);
    if net.p.spread {
        bases.extend(witnessed(&Shape { payments: 3, wide: true, ..shape })); // 3, 4 and 5 of 16
    }
    // each signature follows its key: four records of signatures for a witness
    let seated = |y: &Witnessed, a: usize, b: usize| {
        let mut z = y.clone();
        (z.s.1.auth[1], z.s.1.auth[2]) = (y.s.1.auth[1 + a].clone(), y.s.1.auth[1 + b].clone());
        z.signatures = vec![y.signatures[a].clone(), y.signatures[b].clone()];
        z
    };
    let signed: Vec<Witnessed> = bases.iter().flat_map(|y| [seated(y, 0, 1), seated(y, 1, 0), seated(y, 0, 0), seated(y, 1, 1)]).collect();
    for (_, parts) in files(net, &signed).into_iter().filter(|f| f.0 == "s.sig") {
        file("altered.sig").write_all(&parts.flatten().collect::<Vec<u8>>()).unwrap();
    }
    let (mut vars, mut list) = (file("altered.s"), file("altered.s.list"));
    for (base, old) in bases.iter().enumerate() {
        assert!(old.holds(net));
        for edit in edits_s(net) {
            for repair in [false, true] {
                let mut t = old.s.clone();
                edit(&mut t);
                if repair {
                    repair_s(net, &mut t);
                }
                let rules = verdict(net, &S_CHECKS, |n| check_s(n, &t.0, &t.1).is_ok());
                let owed = Witnessed { s: t.clone(), ..old.clone() }.owed(net);
                let record = (4 * base..4 * base + 4).find(|i| signed[*i].owed(net) == owed);
                let same = record.is_some();
                let whole = if same { &rules } else if rules == "accepted" { "signature" } else { "several" };
                vars.write_all(&limbs_to_bytes(&Vars::of_s(&t.0, &t.1).limbs())).unwrap();
                writeln!(list, "{} {rules} {whole} {}", record.unwrap_or(4 * base), hex(&t.0.item(net))).unwrap();
            }
        }
    }
}
