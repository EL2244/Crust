use super::*;
use crate::hash;
use crate::keys::{Long, Terms};
use crate::program::{Family, Parties, Program, Ring};
use crate::store::Data;

/// Sums that pass the room of a word, and an inner dot in place of the right wire.
#[test]
fn long_sums_modulo_p() {
    let t = Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 };
    let mut p = Program::new(&t, Parties { preparers: 7, outsiders: 0, wide: 7, narrow: 7, folds: true });
    let [e, b, a] = [7 * 11, 9 * 11, 7 * 9].map(|count| p.source(Family::All, Ring::Short, count));
    let view = |wire, row| View { wire, start: 0, row, step: 1 };
    let fetch = Dot { left: view(e, 11), right: view(b, 11), outer: 1, rows: 7, cols: 9, inner: 11 };
    let y = p.keep_dot(fetch, 7, 0);
    let shift = Dot { left: view(a, 0), right: view(y, 0), outer: 9, rows: 1, cols: 1, inner: 7 };
    let v = p.keep_dot(shift, 7, 0);
    let plan = p.finish().unwrap();
    let none = |n: usize| (0..n).map(|_| Data::None).collect();
    let (points, mut s) = (none(plan.nodes.len()), hash::oracle("seed-engine/test", &[]));
    let mut store = Store { points, values: none(0), publics: none(0), handed: none(0), stars: Vec::new() };
    for w in [e, b, a] {
        let mut x = vec![fp::MOD - 1; plan.count(w)];
        fp::residues(&mut s, &mut x[22..]);
        store.points[w.0] = Data::Residues(x);
    }
    let at = |w, i: usize| store.point(w).residues()[i];
    let want: Vec<_> = (0..63)
        .map(|i| (0..11).map(|k| at(e, i / 9 * 11 + k) * at(b, i % 9 * 11 + k)).sum::<u32>() % fp::MOD)
        .collect();
    let last: Vec<_> =
        (0..9).map(|o| (0..7).map(|h| at(a, 9 * h + o) * want[9 * h + o]).sum::<u32>() % fp::MOD).collect();
    assert_eq!(dot::shorts(&store, &fetch, None), want);
    assert_eq!(dot::shorts(&store, &shift, Some(&fetch)), last);
    (store.points[y.0], store.points[v.0]) = (Data::Residues(want), Data::Residues(last));
    let w: Vec<_> = (0..9).map(|_| P::draw(&mut s)).collect();
    for (line, wire) in plan.lines.iter().zip([y, v]) {
        let error = |store: &Store| {
            let (mut x, mut y) = (Vec::new(), Vec::new());
            shorts(store, line, &w, &mut x, &mut y).plus(&P::dot(&x, &y))
        };
        assert_eq!(error(&store), P::ZERO);
        let mut changed = store.point(wire).residues().to_vec();
        changed[8] = fp::add(changed[8], 1);
        let before = core::mem::replace(&mut store.points[wire.0], Data::Residues(changed));
        assert_ne!(error(&store), P::ZERO);
        store.points[wire.0] = before;
    }
}
