//! Honest payments, and attacks that fail against the circuits and succeed once a named check is deleted.
use hidden::{approval, cell::*, merge::*, system::*, wallet::*, *};
use prover::{circuit::*, field::{kinv, kmul, F}, prove::*, verify::*};
use std::sync::{Arc, OnceLock};
use Schemes::*;

fn small() -> Arc<Small> {
    static S: OnceLock<Arc<Small>> = OnceLock::new();
    S.get_or_init(|| Arc::new(Small::new(One(0), &shape("approval"), &shape("wrap")))).clone()
}
fn with_child() -> Cell {
    Cell::with_child(&shape("child"), small(), Z)
}
fn accepted(f: &Cell, k: usize, w: &Wit) -> bool {
    f.verify(&f.force(&f.circuit, k, w)).0
}
/// The witness violates exactly the named checks. A proof of it is rejected, and accepted by the circuit without them.
fn attack(make: impl Fn() -> Cell, k: usize, w: &Wit, names: &[&str]) {
    let f = make();
    let mut bad = f.check(k, w).unwrap_err();
    bad.sort();
    bad.dedup();
    assert_eq!(bad, names);
    assert!(f.prove(k, w, &Z).is_none() && !accepted(&f, k, w));
    assert!(without(names, || accepted(&make(), k, w)));
}
/// Whether the verifier accepts a proof of the approval circuit from a prover that does not test its witness.
fn approved(schemes: Schemes, x: &str, w: &approval::Approvals) -> bool {
    let ci = Small::new(schemes, &shape(&format!("approval{x}")), &shape(&format!("wrap{x}"))).approval;
    let mut c = Cx::new(Mode::Witness, &ci.sh);
    approval::circuit(&mut c, schemes, w);
    let (p, a) = (prove_dbg(&ci, &ci.vk, c.finish().0, &Z, false, &mut Dbg::default()).unwrap(), w.statement());
    verify(&ci, &[1, a[0], a[1], a[2], a[3], 0, 0, 0], &p).0
}
fn linked(mut w: Wit) -> Wit {
    link(std::slice::from_mut(&mut w));
    w
}
/// An active check with no signature behind it.
fn unsigned(a: &Account, i: usize, m: &Dg, scheme: usize) -> Row {
    Row { scheme, ..a.row(i, m, vec![]) }
}

#[test]
fn every_member_proves_and_merges() {
    let acct = [0, 1].map(|s| Account::new(1 + s as u64, s, false, 1, 2));
    let f = Cell::two_schemes(&shape("two"), Z);
    let (r, id, _) = f.merges(2, &shape("pair"));
    let cell = |c: usize| {
        let (a, b) = (&acct[c & 1], &acct[c >> 1]);
        let mut w = transaction(5, &[Plan { from: a, vin: 50, vout: 30, range: (0, 0) }, Plan { from: b, vin: 20, vout: 40, range: (1, 1) }]).pop().unwrap();
        for (j, x) in [a, b].iter().enumerate() {
            let rows = x.approve([1], &message_of(&w, j));
            fill(&mut w, j, x.scheme, &rows, 1);
        }
        linked(w)
    };
    let p: Vec<Proof> = (0..4).map(|c| f.prove(c, &cell(c), &Z).unwrap()).collect();
    assert!(p.iter().all(|p| f.verify(p).0));
    assert!([(0, 3), (1, 2)].iter().all(|x| r.verify(id, &r.merge(id, &[&p[x.0], &p[x.1]]).unwrap(), 1)));
    assert!((0..4).all(|c| (0..4).all(|k| f.check(k, &cell(c)).is_ok() == (k == c))));
}

#[test]
fn thresholds_in_one_cell() {
    let (f, s) = (with_child(), small());
    let (r, id, _) = f.merges(2, &shape("pair"));
    let plain = f.prove(0, &inline_cell(1, &Account::new(1, 0, false, 2, 3), 1), &Z).unwrap();
    for (t, n) in [(3, 5), (15, 15)] {
        let w = child_cell(2, &Account::new(t, 0, true, t, n), &s).unwrap();
        for p in [f.prove(1, &w, &Z), f.prove_tape(1, &w)].map(Option::unwrap) {
            assert!(f.verify(&p).0 && r.verify(id, &r.merge(id, &[&plain, &p]).unwrap(), 1));
        }
    }
}

/// Two shared accounts in one cell, and a run that starts inline and ends with a certificate.
#[test]
fn two_sides_and_two_cells() {
    let (f, s) = (with_child(), small());
    let (a, b) = (Account::new(1, 0, true, 7, 9), Account::new(2, 0, true, 9, 9));
    let mut w = transaction(3, &[Plan { from: &a, vin: 50, vout: 30, range: (0, 1) }, Plan { from: &b, vin: 20, vout: 40, range: (0, 1) }]).pop().unwrap();
    (w.a[0].e, w.a[1].e) = (1, 1);
    let m = message_of(&w, 0);
    w.cert = certificate(&s, &approvals(&w, [a.approve(0..7, &m), b.approve(0..9, &m)])).unwrap();
    assert!(f.verify(&f.prove(1, &linked(w), &Z).unwrap()).0);

    let mut w = transaction(4, &(0..4).map(|_| Plan { from: &a, vin: 30, vout: 30, range: (0, 3) }).collect::<Vec<_>>());
    let m = message_of(&w[0], 0);
    let rows = a.approve(0..7, &m);
    fill(&mut w[0], 0, 0, &rows[..1], 1);
    fill(&mut w[0], 1, 0, &[], 1);
    w[1].a[1].e = 1;
    w[1].cert = certificate(&s, &approvals(&w[1], [vec![], rows])).unwrap();
    link(&mut w);
    assert!((0..2).all(|i| f.verify(&f.prove(i, &w[i], &Z).unwrap()).0));
}

/// Both schemes and the child in one family of eight members.
#[test]
fn schemes_and_child_together() {
    let s = Arc::new(Small::new(Both, &shape("approval2"), &shape("wrap2")));
    let f = Cell::with_child(&shape("all"), s.clone(), Z);
    let (r, id, _) = f.merges(2, &shape("pair"));
    let p = f.prove(3, &inline_cell(1, &Account::new(1, 1, false, 2, 2), 1), &Z).unwrap();
    for scheme in 0..2 {
        let q = f.prove(4 + scheme, &child_cell(2, &Account::new(2, scheme, true, 3, 5), &s).unwrap(), &Z).unwrap();
        assert!(f.verify(&q).0 && r.verify(id, &r.merge(id, &[&p, &q]).unwrap(), 1));
    }
}

/// With a flawed second verifier, an account under the first is spent exactly when the tie is deleted.
#[test]
fn tie() {
    let a = Account::new(1, 0, false, 1, 1);
    let mut w = one_cell(1, &a);
    let row = unsigned(&a, 0, &message_of(&w, 0), 1);
    fill(&mut w, 0, 1, &[row], 1);
    fill(&mut w, 1, 0, &[], 1);
    let w = linked(w);
    let make = || Cell::two_schemes(&shape("two"), Z);
    without(&["vf1"], || assert!(make().check(1, &w) == Err(vec!["tie"]) && !accepted(&make(), 1, &w)));
    assert!(without(&["vf1", "tie"], || accepted(&make(), 1, &w)));
    assert!(without(&["tie"], || !accepted(&make(), 1, &w)));
}

/// (D4): a prover that may name indices points the pieces that check signatures at an unused index, where the matrices are zero.
#[test]
fn allowed_ids() {
    let a = Account::new(1, 0, false, 1, 1);
    let mut w = one_cell(1, &a);
    let row = unsigned(&a, 0, &message_of(&w, 0), 0);
    fill(&mut w, 0, 0, &[row], 1);
    fill(&mut w, 1, 0, &[], 1);
    let (w, f) = (linked(w), Cell::two_schemes(&shape("two"), Z));
    let mut forged = f.circuit.clone();
    forged.part[1..].iter_mut().for_each(|p| *p = Circuit::empty(&p.sh));
    let mut c = Cx::new(Mode::Witness, &forged.sh);
    let com = f.run(&mut c, 0, &w).1[0];
    let mut t = c.finish().0;
    t.ab[0].truncate(com.mul);
    t.ab[1].truncate(8 * com.dot);
    let stmt = t.x[1..5].try_into().unwrap();
    let words = prove_dbg(&forged, &forged.vk, t, &Z, false, &mut Dbg::default()).unwrap();
    let p = Proof { words, stmt, forged: Some((forged, vec![1, 7, 7, 7, 7])), ..Default::default() };
    let run = || {
        let (r, id, _) = f.merges(2, &shape("pair"));
        assert!(r.table.at[7].is_none());
        r.merge(id, &[&p, &p]).is_some_and(|m| r.verify(id, &m, 1))
    };
    assert!(!f.verify(&p).0 && !without(&["merge.ok"], run) && without(&["merge.ids"], run));
}

/// (D5): for a cell that creates value, the prover solves the last equation for the third hint.
#[test]
fn third_claim() {
    let a = Account::new(1, 0, false, 1, 1);
    let mut w = transaction(1, &[Plan { from: &a, vin: 50, vout: 900, range: (0, 1) }, Plan { from: &a, vin: 20, vout: 40, range: (0, 1) }]).pop().unwrap();
    let rows = a.approve([0], &message_of(&w, 0));
    fill(&mut w, 0, 0, &rows, 1);
    fill(&mut w, 1, 0, &[], 1);
    let (w, f) = (linked(w), with_child());
    assert_eq!(f.check(0, &w), Err(vec!["end.u"]));
    let mut p = f.force(&f.circuit, 0, &w);
    let err = |v: F| {
        let mut c = Cx::native();
        let (k, x) = (c.cd(&f.circuit.vk), std::array::from_fn(|i| c.ck(*p.stmt.get(i).unwrap_or(&0))));
        HINT3.set(Some(v));
        let e = verify_in(&mut c, &f.circuit, k, &x, &p.words).err;
        HINT3.set(None);
        e
    };
    let v = err(F::ZERO) * (err(F::ZERO) + err(F::ONE)).inv();
    assert!(err(v).is_zero());
    p.hint3 = Some(v);
    let run = || {
        let (r, id, _) = f.merges(2, &shape("pair"));
        r.merge(id, &[&p, &p]).map(|m| r.verify(id, &m, 1))
    };
    assert!(!f.verify(&p).0 && run().is_none() && without(&["merge.ok"], run) == Some(false) && without(&["merge.third"], run) == Some(true));
    set_hints(vec![("acc.solve", vec![1])]); // the merge passes its own check with a false output, which the outer verifier refuses
    assert_eq!(run(), Some(false));
    set_hints(vec![]);
}

/// A certificate with no signatures behind it: the approval proof is made against zero matrices, so the wrap's accumulator is false.
fn forged_certificate(w: &Wit) -> Certificate {
    let (s, a) = (small(), approvals(w, [vec![], vec![]]).statement());
    let zero = Circuit { vk: s.approval.vk, own: s.approval.vk, ..Circuit::empty(&s.approval.sh) };
    let mut c = Cx::new(Mode::Witness, &zero.sh);
    (0..7).for_each(|i| c.public(1 + i, &c.ck(*a.get(i).unwrap_or(&0))));
    let p = Proof { words: prove(&zero, &zero.vk, c.finish().0, &Z, false).unwrap(), stmt: a, ..Default::default() };
    let mut reg = s.reg.clone();
    reg.table.at[approval::APPROVAL] = Some(zero.clone());
    reg.nodes[0].child = Child::Listed { circuit: zero, index: vec![approval::APPROVAL], gate: None };
    let wrap = reg.merge(approval::WRAP, &[&p]).unwrap();
    assert!(s.check(&a, wrap.clone()).is_none());
    set_hints(vec![("acc.solve", vec![1])]);
    let cert = without(&["cert.check"], || s.check(&a, wrap)).unwrap();
    set_hints(vec![]);
    cert
}

/// The forged certificate passes every check inside the circuit and fails at the gate. An account that has not opted in is safe even without the gate.
#[test]
fn gate_stops_a_forged_child() {
    let f = with_child();
    let mut w = one_cell(1, &Account::new(1, 0, true, 3, 5));
    w.a[0].e = 1;
    w.cert = forged_certificate(&w);
    let mut w = linked(w);
    assert!(f.check(1, &w).is_ok() && f.prove(1, &w, &Z).is_none() && !accepted(&f, 1, &w));
    w.cert.out = vec![];
    attack(with_child, 1, &w, &["child.gate"]);

    let mut w = one_cell(1, &Account::new(1, 0, false, 3, 5));
    for (e, name) in [(1, "child.opt"), (0, "close.need")] {
        w.a[0].e = e;
        w.cert = Certificate { out: vec![], ..forged_certificate(&w) };
        let w = linked(w.clone());
        without(&["child.gate"], || assert!(with_child().check(1, &w) == Err(vec![name]) && !accepted(&with_child(), 1, &w)));
    }
}

#[test]
fn false_pair_without_a_child() {
    let (f, s) = (with_child(), small());
    let mut w = inline_cell(1, &Account::new(1, 0, false, 2, 3), 1);
    let p = s.polynomial();
    let r = elems(&prover::hash::prg(&Z, 0, 3 * p.vars()));
    w.cert.out = r.iter().chain([&p.eval(&r)]).flat_map(|x| x.0).collect();
    assert!(accepted(&f, 0, &w));
    w.cert.out[5] ^= 1;
    assert!(!accepted(&f, 0, &w));
}

#[test]
fn rules_of_the_member_with_a_child() {
    let (s, a) = (small(), Account::new(1, 0, true, 3, 5));
    // the certificate of another payment
    let other = child_cell(9, &a, &s).unwrap();
    let mut w = one_cell(1, &a);
    (w.a[0].e, w.cert) = (1, other.cert.clone());
    let w = linked(w);
    set_hints(vec![("child.stmt", approvals(&other, [vec![], vec![]]).statement().to_vec())]);
    assert!(!accepted(&with_child(), 1, &w) && without(&["child.stmt"], || accepted(&with_child(), 1, &w)));
    set_hints(vec![]);
    // a certificate that covers neither side
    let mut w = one_cell(1, &a);
    w.cert = certificate(&s, &approvals(&w, [vec![], vec![]])).unwrap();
    set_hints(vec![("after", vec![0, 0])]);
    attack(with_child, 1, &linked(w), &["child.after"]);
    set_hints(vec![]);
    // a valid certificate for an account that has not opted in
    attack(with_child, 1, &child_cell(2, &Account::new(2, 0, false, 3, 5), &s).unwrap(), &["child.opt"]);
}

/// Each rule of the approval circuit stops one attack.
#[test]
fn rules_of_the_approval_circuit() {
    let (a, b) = (Account::new(1, 0, true, 3, 5), Account::new(2, 0, true, 3, 5));
    let mut w = one_cell(1, &a);
    w.a[0].e = 1;
    let m = message_of(&w, 0);
    let good = a.approve(0..3, &m);
    let swap = |r: Row| vec![good[0].clone(), good[1].clone(), r];
    let cases = [
        ("ap.count", good[..2].to_vec()),
        ("ap.order", swap(good[1].clone())),
        ("ap.msg", swap(a.approve([2], &[7; 4]).pop().unwrap())),
        ("ap.leaf", swap(b.approve([2], &m).pop().unwrap())),
        ("vf0", swap(Row { sig: good[0].sig.clone(), ..good[2].clone() })),
    ];
    let proves = |x: &approval::Approvals| approved(One(0), "", x);
    assert!(proves(&approvals(&w, [good.clone(), vec![]])));
    for (name, rows) in cases {
        let x = approvals(&w, [rows, vec![]]);
        assert!(!proves(&x) && without(&[name], || proves(&x)), "{name}");
    }
    // one signature counted twice, by an activity word that is not a bit
    let x = approvals(&w, [vec![Row { act: 2, ..good[0].clone() }, good[2].clone()], vec![]]);
    assert!(!proves(&x) && without(&["ap.act"], || proves(&x)));
    // the policy of another account
    let x = approvals(&w, [b.approve(0..3, &m), vec![]]);
    set_hints(vec![("ap.open", b.policy.words())]);
    assert!(!proves(&x) && without(&["ap.pol"], || proves(&x)));
    set_hints(vec![]);
    // with both verifiers, of which the second is flawed
    let x = approvals(&w, [swap(unsigned(&a, 2, &m, 1)), vec![]]);
    let proves = || approved(Both, "2", &x);
    assert!(!without(&["vf1"], proves) && without(&["vf1", "ap.tie"], proves));
}

#[test]
fn rules_of_the_inline_check() {
    let (a, make) = (Account::new(1, 0, false, 2, 3), || Cell::two_schemes(&shape("two"), Z));
    let base = one_cell(1, &a);
    let rows = a.approve(0..2, &message_of(&base, 0));
    let with = |x: &[Row], y: &[Row]| {
        let mut w = base.clone();
        fill(&mut w, 0, 0, x, 1);
        fill(&mut w, 1, 0, y, 1);
        linked(w)
    };
    attack(make, 0, &with(&rows[..1], &[]), &["close.need"]);
    attack(make, 0, &with(&rows[..1], &rows[..1]), &["row.order"]);
    attack(make, 0, &with(&rows[..1], &a.approve([1], &[3; 4])), &["row.msg"]);
    attack(make, 0, &with(&rows[..1], &Account::new(2, 0, false, 2, 3).approve([1], &rows[0].msg)), &["row.leaf"]);
    set_hints(vec![("after", vec![0, 0])]);
    attack(make, 0, &with(&[], &[]), &["row.after"]);
    set_hints(vec![("after", vec![0, 2 << 16])]);
    attack(make, 0, &with(&[Row { act: 2, ..rows[0].clone() }], &[]), &["row.bit"]);
    set_hints(vec![]);
}

/// Words that must be bits in the approval rules.
#[test]
fn bits_of_the_approval_rules() {
    let (s, a, v) = (small(), Account::new(1, 0, true, 2, 3), Account::new(2, 0, true, 3, 5));
    let proves = |x: &approval::Approvals| approved(One(0), "", x);
    // sides 1 and X count one signature three times for each action
    let mut w = one_cell(1, &v);
    (w.a[0].e, w.a[1].e) = (1, 1);
    let (m, mut x) = (message_of(&w, 0), approvals(&w, [vec![], vec![]]));
    let row = v.approve([0], &m).pop().unwrap();
    (x.rows[0], x.rows[1]) = ((1, row.clone()), (2, row));
    assert!(!proves(&x) && without(&["ap.side"], || proves(&x)));
    // the words 0 and 1 + 1/X give the statement for both sides, and side 0 has no signature
    let mut w = transaction(2, &[Plan { from: &v, vin: 50, vout: 30, range: (0, 1) }, Plan { from: &a, vin: 20, vout: 40, range: (0, 1) }]).pop().unwrap();
    (w.a[0].e, w.a[1].e) = (1, 1);
    let x = approvals(&w, [vec![], a.approve(0..3, &message_of(&w, 1))]);
    set_hints(vec![("ap.e", vec![0, 1 ^ kinv(2)])]);
    assert!(!proves(&x) && without(&["ap.e"], || proves(&x)));
    // the words 1 and 1/X in the cell give the statement of a certificate that covers neither side
    let mut w = one_cell(3, &v);
    let side = [message_of(&w, 0), v.policy.hash()].concat();
    set_hints(vec![("ap.words", [side.clone(), side.iter().map(|y| kmul(*y, kinv(2))).collect(), vec![0]].concat())]);
    w.cert = certificate(&s, &approvals(&w, [vec![], vec![]])).unwrap();
    set_hints(vec![]);
    (w.a[0].e, w.a[1].e) = (1, kinv(2));
    attack(with_child, 1, &linked(w), &["child.bit"]);
    // the word 12/60 for an index bit cuts the root loose from the signer's leaf
    let v = Account::new(2, 0, false, 1, 1);
    let mut w = one_cell(4, &v);
    let b = kmul(12, kinv(60));
    let row = Row { raw: Some((b, [v.levels[3][0], v.levels[3][1]])), ..a.approve([0], &message_of(&w, 0)).pop().unwrap() };
    fill(&mut w, 0, 0, &[row], 1);
    fill(&mut w, 1, 0, &[], 1);
    set_hints(vec![("after", vec![0, kmul(b, 8 << 16).wrapping_add(1 << 16)])]);
    attack(|| Cell::two_schemes(&shape("two"), Z), 0, &linked(w), &["row.idx.bit"]);
    set_hints(vec![]);
}

/// Each common rule stops a witness that meets all the others.
#[test]
fn common_rules() {
    const V: u64 = VMAX - 1;
    let (a, v) = (Account::new(1, 0, false, 1, 2), Account::new(2, 0, false, 1, 1));
    type Edit<'a> = &'a dyn Fn(&mut Vec<Wit>);
    // who spends, values in and out, ranges; an edit before signing and one after linking. Only a signs, where a run of its own starts.
    let run = |names: &[&str], cell: usize, p: &[(&Account, u64, u64, (u64, u64))], before: Edit, after: Edit| {
        let mut ws = transaction(1, &p.iter().map(|x| Plan { from: x.0, vin: x.1, vout: x.2, range: x.3 }).collect::<Vec<_>>());
        before(&mut ws);
        plant(&mut ws);
        for (k, x) in p.iter().enumerate() {
            let (w, j) = (&mut ws[k / 2], k % 2);
            let rows = if x.0.nk == a.nk && w.a[j].sw == 1 { x.0.approve([0], &message_of(w, j)) } else { vec![] };
            if w.a[j].rows.is_empty() {
                fill(w, j, 0, &rows, 1);
            }
        }
        link(&mut ws);
        after(&mut ws);
        attack(|| Cell::single(&shape("one"), One(0), 1, None, Z), 0, &ws[cell], names);
    };
    let (no, all, four) = (&|_: &mut Vec<Wit>| (), (0, 1), (0, 3));
    let own = |i: [u64; 2], o: [u64; 2]| [(&a, i[0], o[0], all), (&a, i[1], o[1], all)];
    let (pay, two) = (own([50, 20], [30, 40]), [(&a, 30, 30, four); 4]);
    let split = [(&a, 50, 30, (0, 0)), (&a, 20, 40, (1, 1))];
    let relink = |w: &mut Wit| {
        w.x.lk[0] = w.lin.hash();
        w.x.lk[1] = common(&mut Cx::native(), w, &Z).1.hash();
    };
    // value from nothing
    run(&["end.u"], 0, &own([50, 20], [30, 90]), no, no);
    run(&["in.u"], 0, &own([50, 20], [30, 90]), no, &|w| w[0].lin.u += 50);
    run(&["in.open"], 1, &[two[0], two[1], two[2], (&a, 30, 80, four)], no, &|w| w[1].lin.u += 50);
    run(&["end.link"], 0, &two, no, &|w| w[0].x.lk[1] = Link { u: w[1].lin.u + 50, ..w[1].lin }.hash());
    run(&["out.v"], 0, &own([50, 20], [120, 50u64.wrapping_neg()]), no, no);
    run(&["out.cm"], 0, &pay, no, &|w| w[0].x.cm[1] = Note { v: 90, ..w[0].a[1].out }.cm());
    run(&["member"], 0, &pay, no, &|w| w[0].x.root = [1; 4]);
    run(&["spend.nf"], 0, &pay, no, &|w| (w[0].x.nf[1], w[0].x.cm[1]) = ([1; 4], Note { rho: [1; 4], ..w[0].a[1].out }.cm()));
    run(&["spend.mint"], 0, &own([50, 20], [30, 90]), &|w| w[0].a[1].inp.meta = [1, 70, 0, 0], no);
    // spending without the owner
    run(&["in.rest"], 0, &[(&v, 50, 30, all), (&v, 20, 40, all)], &|w| w[0].a[0].sw = 0, &|w| (w[0].lin.flags, w[0].lin.scope, w[0].lin.pol) = (1, w[0].a[0].scope, v.policy.hash()));
    run(&["run.pol"], 0, &[pay[0], (&v, 20, 40, all)], &|w| w[0].a[1].sw = 0, no);
    run(&["run.pol", "scope.sw"], 0, &[split[0], (&v, 20, 40, (1, 1))], &|w| w[0].a[1].sw = 0, no);
    run(&["run.need"], 0, &[(&v, 50, 30, all), pay[1]], no, no);
    run(&["end.open"], 0, &[(&v, 50, 30, four), (&v, 20, 40, four)], no, no);
    let none = Account::new(3, 0, false, 0, 1);
    run(&["spend.t.min"], 0, &[(&none, 50, 30, all), (&none, 20, 40, all)], no, no);
    // approvals outside their scope
    run(&["scope.keep"], 0, &pay, &|w| w[0].a[1].scope[1] = 5, no);
    run(&["scope.lo"], 0, &[split[0], pay[1]], &|w| w[0].a[1].sw = 1, no);
    run(&["scope.hi"], 0, &[split[0], (&a, 20, 40, (1, 0))], no, no);
    run(&["scope.deadline"], 0, &pay, no, &|w| w[0].x.h += 1);
    run(&["scope.deadline.max"], 0, &pay, &|w| w[0].a.iter_mut().for_each(|q| q.scope[0] += 1153 << 24), no);
    run(&["x.h"], 0, &pay, no, &|w| w[0].x.h = (1 << 40) - 64);
    run(&["scope.cap.fee"], 0, &pay, no, &|w| w[0].x.fee += 1);
    run(&["scope.cap.v"], 0, &own([50, 20], [FEE - 1, 71 - FEE]), no, no);
    // ranges and encodings
    run(&["x.i"], 1, &two, no, &|w| w[1].x.m = 1);
    run(&["x.m"], 0, &two, no, &|w| w[0].x.m = 2049);
    run(&["x.pub"], 0, &own([V, 71], [30, 40]), &|w| w[0].x.public = VMAX as i64, no);
    run(&["x.fee"], 1, &two, no, &|w| w[1].x.fee = VMAX);
    run(&["in.zero"], 0, &pay, no, &|w| w[0].x.lk[0] = [1; 4]);
    run(&["end.zero"], 0, &pay, no, &|w| w[0].x.lk[1] = [1; 4]);
    run(&["spend.v"], 0, &own([VMAX, 0], [V, 1]), no, no);
    run(&["spend.amt"], 0, &own([0, 0], [V, 1]), &|w| w[0].a[0].inp.meta = [1, VMAX, 0, 0], no);
    run(&["spend.amt.le"], 0, &own([75, 5], [30, 40]), &|w| w[0].a[1].inp.meta = [0, 10, 0, 0], no);
    run(&["spend.mode"], 0, &own([70, 0], [30, 40]), &|w| w[0].a[1].inp.meta[0] = 2, no);
    run(&["scope.range"], 0, &pay, &|w| w[0].a.iter_mut().for_each(|q| q.scope[0] |= 1 << 56), no);
    run(&["scope.cap.range"], 0, &split, &|w| w[0].a[1].scope[1] = VMAX, no);
    run(&["run.bit"], 0, &two, &|w| w[0].a[1].sw = 2, no);
    run(&["row.need"], 0, &two, &|w| w[0].a[1].rows = a.approve([1], &message_of(&w[0], 1)), no);
    let many = Account { policy: Policy { t: 16, ..v.policy }, ..Account::new(2, 0, false, 1, 1) };
    run(&["spend.t.max"], 0, &[(&many, 30, 30, four); 4], no, no);
    let odd = Account { policy: Policy { opt: 2, ..v.policy }, ..Account::new(2, 0, false, 1, 1) };
    run(&["spend.opt"], 0, &[(&odd, 30, 30, four); 4], no, no);
    let three = [0, 0, 2, 2, 4, 4].map(|k| (&a, 30, 30, (k, k + 1)));
    let states: [(&str, &dyn Fn(&mut Wit)); 5] = [
        ("in.u.range", &|w| (w.lin.u, w.a[0].out.v) = (!0, 0)),
        ("bal.range", &|w| (w.lin.u, w.a[0].out.v) = (0, 31)),
        ("in.sc.range", &|w| w.lin.scope[0] = 1 << 56),
        ("in.cap.range", &|w| w.lin.scope[1] = VMAX),
        ("in.flags", &|w| w.lin.flags = 2),
    ];
    for (name, f) in states {
        run(&[name], 1, &three, no, &|w| {
            f(&mut w[1]);
            w[1].x.cm[0] = w[1].a[0].out.cm();
            relink(&mut w[1]);
        });
    }
}

/// A policy whose scheme word is not listed is refused.
#[test]
fn unlisted_schemes() {
    let first = |a: &Account| transaction(1, &(0..4).map(|_| Plan { from: a, vin: 30, vout: 30, range: (0, 3) }).collect::<Vec<_>>());
    let mut a = Account::new(1, 0, true, 1, 1);
    a.policy.alg = 7;
    let mut w = first(&a);
    w[0].a.iter_mut().for_each(|q| q.rows = vec![Row { scheme: 2, ..Default::default() }]);
    link(&mut w);
    attack(|| Cell::single(&shape("both"), Both, 1, None, Z), 0, &w[0], &["row.scheme"]);
    w[0].cert = certificate(&small(), &approvals(&w[0], [vec![], vec![]])).unwrap();
    attack(with_child, 1, &w[0], &["child.alg"]);
}

/// A merge of merges verifies, and cannot state a height that its children reach.
#[test]
fn heights() {
    let f = Cell::two_schemes(&shape("two"), Z);
    let p = f.prove(0, &inline_cell(1, &Account::new(1, 0, false, 2, 3), 1), &Z).unwrap();
    let run = |max: u64| {
        let (mut r, id, _) = f.merges(2, &shape("pair"));
        let dims = r.node(id).dims;
        r.add(Node { id: id + 1, arity: 1, child: Child::Merge { id, dims }, dims }, &shape("pair"));
        r.seal();
        let m = r.merge(id, &[&p, &p]).unwrap();
        r.merge(id + 1, &[&m]).is_some_and(|m| r.verify(id + 1, &m, max))
    };
    assert!(run(2) && !run(1));
    set_hints(vec![("merge.height", vec![1])]);
    assert!(!without(&["merge.ok"], || run(1)) && without(&["merge.height"], || run(1)));
    set_hints(vec![]);
}

/// A merge names its children's statements, and no part of it can be changed.
#[test]
fn altered_merges() {
    let f = with_child();
    let (r, id, _) = f.merges(2, &shape("pair"));
    let p = [1, 2].map(|s| f.prove(0, &inline_cell(s, &Account::new(1, 0, false, 2, 3), 1), &Z).unwrap());
    let m = r.merge(id, &[&p[0], &p[1]]).unwrap();
    let mut c = Cx::native();
    let both: Vec<Kv> = p.iter().flat_map(|p| p.stmt).map(|w| c.ck(w)).collect();
    assert!(r.verify(id, &m, 1) && merged_statement(&mut c, id, &both).iter().map(|w| w.v()).eq(m.stmt));
    let edits: [&dyn Fn(&mut Proof); 6] = [&|m| m.stmt[3] ^= 1, &|m| m.acc[0] ^= 1, &|m| m.acc.push(0), &|m| m.height = 0, &|m| m.words.push(0), &|m| m.words[9] ^= 1];
    for e in edits {
        let mut m = m.clone();
        e(&mut m);
        assert!(!r.verify(id, &m, 1));
    }
    let other = Proof { stmt: p[0].stmt, ..p[1].clone() };
    assert!(!r.verify(id, &without(&["merge.ok"], || r.merge(id, &[&p[0], &other])).unwrap(), 1));
}

/// One signer who sends an invalid signature stalls the others unless signatures are tested first.
#[test]
fn one_signer_cannot_stall() {
    let (s, a) = (small(), Account::new(1, 0, true, 3, 5));
    let mut w = one_cell(1, &a);
    w.a[0].e = 1;
    let m = message_of(&w, 0);
    let mut offered = a.approve(0..5, &m);
    offered[0].sig[200] ^= 1;
    let make = || certificate(&s, &approvals(&w, [a.choose(&m, offered.clone()), vec![]])).is_some();
    assert!(make() && !without(&["cert.filter"], make));
}

/// With a known preimage, the member without a child proves the statement of a 15-of-15 payment.
#[test]
fn trapdoor_simulates() {
    let pre = [7; 12];
    let target = hw(prover::hash::tweak(prover::hash::T_APP + 7, 15, 0, 0), &pre);
    let x = one_cell(1, &Account::new(1, 0, true, 15, 15)).x.digest();
    let w = Wit { sim: Some((pre, x)), ..inline_cell(2, &Account::new(2, 0, false, 1, 1), 1) };
    let f = Cell::with_child(&shape("child"), small(), target);
    let p = f.prove(0, &w, &Z).unwrap();
    assert!(p.stmt == x && f.verify(&p).0 && !accepted(&with_child(), 0, &w));
}

/// Two builds that draw the same pads and meet different challenges show the first slope, and with it the member.
#[test]
fn replayed_pads_show_the_member() {
    let (f, s) = (with_child(), small());
    let mut public = None;
    s.polynomial().slopes(&vec![F::ZERO; s.dims.vars()], &mut |d| *public.get_or_insert(d));
    let sh = &f.circuit.sh;
    let slope = |k: usize, w: &Wit| {
        let [a, b] = [1, 2].map(|build| {
            let masks = (prover::hash::prg(&[build; 4], 0, sh.zb() * sh.stride()), elems(&prover::hash::prg(&[build; 4], 1, 3 << sh.m(0))));
            let (t, mut d, mut c) = (f.table(k, w), Dbg { rnd: Some(masks), ..Default::default() }, Cx::native());
            let (key, x) = (c.cd(&f.circuit.vk), std::array::from_fn(|i| c.ck(t.x[i + 1])));
            let p = prove_dbg(&f.circuit, &f.circuit.vk, t, &Z, false, &mut d).unwrap();
            (elems(&p[d.gato..d.gato + 3])[0], verify_in(&mut c, &f.circuit, key, &x, &p).alpha[0].v.inv())
        });
        (a.0 + b.0) * (a.1 + b.1).inv()
    };
    let a = Account::new(1, 0, true, 2, 3);
    assert!(slope(0, &inline_cell(1, &a, 1)) == public.unwrap() && slope(1, &child_cell(1, &a, &s).unwrap()) != public.unwrap());
}

#[test]
fn every_message_of_the_new_rounds_matters() {
    let f = with_child();
    let (t, mut d) = (f.table(0, &inline_cell(1, &Account::new(1, 0, false, 2, 3), 1)), Dbg::default());
    let x = t.x;
    let mut p = prove_dbg(&f.circuit, &f.circuit.vk, t, &Z, false, &mut d).unwrap();
    assert!(verify(&f.circuit, &x, &p).0 && d.gato == d.selo + 3);
    for i in d.selo..d.gato + 3 * small().dims.vars() {
        p[i] ^= 1;
        assert!(!verify(&f.circuit, &x, &p).0);
        p[i] ^= 1;
    }
}

#[test]
#[should_panic(expected = "not a subcube")]
fn setup_tests_the_subcube() {
    let mut f = with_child();
    let mut s = Small::new(One(0), &shape("approval"), &shape("wrap"));
    s.reg.table.at[approval::WRAP].as_mut().unwrap().top[0].ent[0].1 += F::ONE;
    f.small = Some(Arc::new(s));
    f.merges(2, &shape("pair"));
}

#[test]
#[should_panic(expected = "not a subcube")]
fn setup_tests_the_subcube_last() {
    let (mut r, _, _) = with_child().merges(2, &shape("pair"));
    r.store(3, &small().approval);
    r.seal();
}

#[test]
#[should_panic(expected = "shape field clash")]
fn setup_tests_the_shape_field() {
    let mut sh = shape("pair");
    sh.dom = shape("two").dom;
    Cell::two_schemes(&shape("two"), Z).merges(2, &sh);
}

#[test]
#[should_panic(expected = "not the sum of its pieces")]
fn setup_tests_the_pieces() {
    let c = Cell::two_schemes(&shape("two"), Z).circuit;
    let (mut part, mask) = (c.part.clone(), c.mask.clone());
    part.swap(1, 3);
    c.with_pieces(part, mask);
}
