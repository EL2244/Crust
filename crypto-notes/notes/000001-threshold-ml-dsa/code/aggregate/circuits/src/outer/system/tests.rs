//! Refusals for most of the conditions on a system, not for all, beside a system that passes.
use super::super::context::{Child, Ctx, Fold, Shape};
use super::super::params::{Params, ProofFormat, levels};
use super::super::place::{Goal, place_fit};
use super::super::terms::{Dim, Ent, RB, Run, Template, Term, Terms};
use super::*;
use std::collections::BTreeMap;

/// The list with one template for each block of a matrix.
fn listed(st: &Stack, circs: &[&Circuit]) -> Terms {
    let mut blocks: BTreeMap<_, Vec<Ent>> = BTreeMap::new();
    for (ty, c) in circs.iter().enumerate() {
        for (sel, x, y, e) in terms::entries(c) {
            let ent = Ent { sel, r: (x & 31) as _, c: (y & 63) as _, e: e.0 };
            blocks.entry((ty as u32, x >> RB, y >> 6)).or_default().push(ent)
        }
    }
    let term =
        |(j, &(ty, r, c)): (usize, _)| Term { ty, tpl: j as u32, run: Run::point(r, c), coef: E::ONE.0 };
    Terms {
        st: *st,
        dims: circs.iter().map(|c| Dim { mu: c.lay.mu, m: c.lay.m(), rb: RB }).collect(),
        terms: blocks.keys().enumerate().map(term).collect(),
        tpls: blocks.into_values().map(|ents| Template { rb: RB as u8, ents }).collect(),
    }
}
const STACK: Stack = Stack { mu: 11, m: 9, lty: 2 };
/// What a test may change before the system is built.
struct Parts {
    st: Stack,
    kind: Kind,
    circuit: Circuit,
    third: Type,
}
/// A system whose circuit reads each statement word, names one child among tables 0 and 1, and folds once.
fn verdict(change: impl Fn(&mut Parts), spoil: impl Fn(&mut System)) -> Result<(), String> {
    verdict_by(ledger_runs, change, spoil)
}
fn verdict_by(
    ledger: fn(&Kind) -> Ledger,
    change: impl Fn(&mut Parts),
    spoil: impl Fn(&mut System),
) -> Result<(), String> {
    let fmt = Format { acc_vars: STACK.vars(), payload: 1 };
    let mut shape = Shape::new();
    let one = shape.one();
    shape.and(&one, &one);
    for i in 1..fmt.len() {
        let word = shape.stmt_word(i, 0);
        shape.mul(&word, &one);
    }
    let mut circuit = place_fit(shape, &Goal { lu: (4, 4), sl: 8, k0: None });
    let params =
        Params { lay: circuit.lay, levels: levels("2 6 96 8 0, 3 7 72 8 0"), format: ProofFormat::Inner };
    let kind = Kind { params, fmt, ix: 0 };
    circuit.children = vec![Child { free: 1, code: 0, ix: 0, kind: kind.words(), st: STACK }];
    (circuit.folds, circuit.checks) = (vec![3], 1);
    circuit.fold_notes = vec![Fold { claims: 3, st: STACK, held: true }];
    let third = Type::Data(Arc::new(Circuit::bare(circuit.lay, Default::default())));
    let mut p = Parts { st: STACK, kind, circuit, third };
    change(&mut p);
    let types = vec![Type::Circuit(Arc::new(p.circuit), 0), Type::Unsat, p.third];
    let mut sys = System::build(p.st, vec![p.kind], types, 1, &listed);
    spoil(&mut sys);
    sys.check()?;
    sys.check_ledgers_by(ledger)
}
fn refused(words: &str, change: impl Fn(&mut Parts)) {
    let got = verdict(change, |_| ()).unwrap_err();
    assert!(got.contains(words), "{got}")
}

#[test]
fn each_condition_on_kinds_and_circuits_refuses() {
    assert_eq!(verdict(|_| (), |_| ()), Ok(()));
    let other = Stack { m: 10, ..STACK };
    refused("outside its bounds", |p| p.st.mu = 5);
    refused("is not valid in this stack", |p| p.st.m = 8);
    refused("is not valid in this stack", |p| p.kind.fmt.payload = 256);
    refused("not a point of the stack", |p| p.kind.fmt.acc_vars -= 1);
    refused("larger than the stack", |p| {
        let lay = super::super::layout::Layout { mu: 12, ..p.circuit.lay };
        p.third = Type::Data(Arc::new(Circuit::bare(lay, Default::default())))
    });
    refused("its kind's layout", |p| p.circuit.lay.na += 1);
    refused("children and no accumulator", |p| p.kind.fmt.acc_vars = 0);
    refused("folds and its kind has no accumulator", |p| {
        p.circuit.children.clear();
        p.kind.fmt.acc_vars = 0
    });
    refused("points of another stack", |p| p.circuit.fold_notes[0].st = other);
    refused("holds no constant", |p| p.circuit.fold_notes[0].held = false);
    refused("is in no row", |p| p.kind.fmt.payload += 1);
    refused("outside the stack", |p| p.circuit.children[0].free = 3);
    refused("outside the stack", |p| p.circuit.children[0].code = 4);
    refused("child on another stack", |p| p.circuit.children[0].st = other);
    refused("does not list", |p| p.circuit.children[0].kind[0] ^= 1);
    refused("accepts the data type 2", |p| p.circuit.children[0].free = 2);
    refused("is of another kind", |p| {
        p.circuit.children[0].code = 2;
        p.third = Type::Circuit(Arc::new(p.circuit.clone()), 1)
    });
    refused("checks 2 proofs", |p| p.circuit.checks = 2);
    refused("folds none", |p| p.circuit.folds.clear());
    refused("folds 2 times", |p| p.circuit.folds.push(1));
    refused("below the target", |p| {
        p.kind.params.levels = levels("2 6 40 8 0, 3 7 72 8 0");
        p.circuit.children[0].kind = p.kind.words()
    });
    refused("below the target", |p| p.circuit.folds[0] = 1 << 40)
}
/// Under a lower target, as outer formats have it, a fold must still meet the inner one.
#[test]
fn a_fold_meets_the_inner_target_under_a_lower_one() {
    let lower = |k: &Kind| {
        let mut l = ledger_runs(k);
        l.target = 128.0;
        l
    };
    let folding = |claims| verdict_by(lower, |p| p.circuit.folds[0] = claims, |_| ());
    assert_eq!(folding(1 << 38), Ok(()));
    assert!(folding(1 << 39).unwrap_err().contains("below the target"))
}
#[test]
fn each_condition_on_tables_refuses() {
    let spoilt = |spoil: &dyn Fn(&mut System)| verdict(|_| (), spoil).unwrap_err();
    {
        let e = spoilt(&|s| s.circs[1] = s.circs[2].clone());
        assert!(e.contains("is not 1 = 0"), "{e}")
    }
    {
        let e = spoilt(&|s| s.parts.terms.st.lty = 1);
        assert!(e.contains("another stack"), "{e}")
    }
    {
        let e = spoilt(&|s| s.parts.terms.tpls[0].ents[0].e[1] ^= 1);
        assert!(e.contains("entry"), "{e}")
    }
    {
        let e = spoilt(&|s| _ = s.parts.terms.terms.pop());
        assert!(e.contains("entries expanded"), "{e}")
    }
    refused("not a true claim", |p| {
        let (row, rest) = (vec![(0, E::ONE)], p.circuit.mats[0].clone());
        p.circuit.mats[0] = Csr::new();
        (0..rest.rows()).for_each(|x| p.circuit.mats[0].push(if x == 0 { &row } else { rest.row(x) }))
    })
}
