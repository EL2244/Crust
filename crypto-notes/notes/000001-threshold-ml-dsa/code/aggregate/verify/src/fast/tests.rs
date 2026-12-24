//! The kernels of each width against the portable functions.
use super::two::Plan2;
use super::*;
use crate::field::tests::Draws;
use crate::outer::embed::Lam;
use crate::outer::embed::iota;
use crate::subfield::S2;

/// Runs f at each level from the widest that the processor has down to the narrowest.
fn at_each_level(mut f: impl FnMut(u8)) {
    crate::keccak::tests::at_each_path(|_| f(crate::cpu::level()))
}

#[test]
fn plans_give_the_value_of_their_list() {
    let terms = crate::table::decode::decode::<4>(crate::pins::TWO_LAYER[0].pin.terms()).unwrap();
    let (mut r, n) = (Draws(6), (terms.mu_max + terms.m_max + 2 + terms.lty) as usize);
    let (p, lam): (Vec<E<4>>, _) = ((0..n).map(|_| E(r.words())).collect(), Lam::new(S2(r.words())));
    let q: Vec<S2> = (0..n).map(|i| if i + 4 < n { S2(r.words()) } else { S2::ZERO }).collect();
    let lifted: Vec<E<4>> = q.iter().map(|&z| iota(z)).collect();
    let want = (terms.eval(&p).ok(), terms.eval(&lifted).ok().map(|v| lam.of(v)));
    let (whole, own) = (Plan::new(&terms, |_| true).unwrap(), Plan2::new(&terms, 0).unwrap());
    at_each_level(|level| {
        let got = (whole.eval_planned(&p, &mut Scratch::default()), own.eval(&q, &lam));
        assert!(got == want || !planned(), "level {level}");
    })
}

/// Memory that another point has used gives the same value.
#[test]
fn plans_read_what_they_wrote() {
    let terms = crate::table::decode::decode::<4>(crate::pins::TREE_MIDDLE[0].terms()).unwrap();
    let (plan, mut r) = (Plan::new(&terms, |_| true).unwrap(), Draws(7));
    let p: Vec<E<4>> = (0..plan.vars()).map(|_| E(r.words())).collect();
    at_each_level(|level| {
        let mut used = Scratch((0..plan.sizes().iter().sum()).map(|_| Line(r.words())).collect());
        assert!(plan.eval_planned(&p, &mut used) == terms.eval(&p).ok() || !planned(), "level {level}")
    })
}

/// A system loads only if its plans and its tables of messages or keys agree with their definitions.
#[test]
fn each_system_loads_at_each_level() {
    use crate::header::{Header, Version};
    use crate::systems::{load_for, others};
    at_each_level(|level| {
        for n in [200, 1000, 4000, 16000] {
            let header = |v| Header::from_parts(v, &[0; 7], &[0; 7], &alloc::vec![1; n]);
            for h in [Version::Module, Version::Ring].into_iter().flat_map(header) {
                assert!(load_for(h.version(), &h).serves(&h), "level {level}, {n} keys")
            }
            for h in [Version::Tree, Version::Level3].into_iter().flat_map(header) {
                assert!(others::load_for(h.version(), &h).serves(&h), "level {level}, {n} keys")
            }
        }
        assert!(others::load_any().whole(), "level {level}")
    })
}

#[test]
fn aggregates_pass_at_each_level() {
    use crate::{Id, Message, Need, PairList, level3, ring, tree, two_layer};
    use aggregate_vectors::file;
    let (m, need) = (Message::new(b"cases", &[0x5e; 32]).unwrap(), Need::MoreThan(0, 1));
    macro_rules! passes {
        ($form:ident, $folder:literal, $name:literal $(, $depth:literal)?) => {{
            let id = Id::trusted(&file($folder, "id", "256")).unwrap();
            let h = $form::open(&file($folder, "header", "256"), &id).unwrap();
            let b = file($folder, "aggregate", $name);
            ($form::verify(&$form::load_for(&h), &h, &m, &b, need $(, $depth)?).is_ok(), h)
        }};
    }
    let cases = aggregate_vectors::cases("two-layer");
    let each = |c: &&aggregate_vectors::Json| c.get("aggregate").text() == "16-each";
    let case = cases.get("list_cases").list().iter().find(each).unwrap();
    let pairs = aggregate_vectors::pairs("two-layer", &case.get("lists").list()[0]);
    let list =
        PairList::new(pairs.iter().map(|p| (p.0, Message::new(&p.1.ctx, &p.1.body).unwrap()))).unwrap();
    at_each_level(|level| {
        let (passed, h) = passes!(two_layer, "two-layer", "16");
        let b = file("two-layer", "aggregate", "16-each");
        let lists = core::slice::from_ref(&list);
        assert!(
            passed && two_layer::verify_each(&two_layer::load(&[16]), &h, lists, &b).is_ok(),
            "level {level}"
        );
        assert!(passes!(ring, "ring", "17").0 && passes!(level3, "level3", "61").0, "level {level}");
        assert!(passes!(tree, "tree", "157", 7).0, "level {level}")
    })
}

/// The plan of the whole table is spoilt, or else the plans of all single tables at once.
#[test]
fn a_spoilt_plan_does_not_load() {
    use crate::systems::pinned::point_test;
    use crate::systems::system::System;
    let pin = &crate::pins::TREE_MIDDLE[0];
    let good = crate::table::decode::decode::<4>(pin.terms()).unwrap();
    let bad = crate::table::tests::spoilt(&good, |_| true);
    at_each_level(|_| {
        let with = |change: &dyn Fn(&mut Plans<4>, Plans<4>)| {
            let mut s = System::table_alone(good.clone());
            s.fast.iter_mut().for_each(|plans| change(plans, Plans::new(&bad)));
            point_test(&s, pin).is_some()
        };
        assert!(with(&|_, _| ()));
        assert_eq!(with(&|plans, other| plans.whole = other.whole), !available());
        assert_eq!(with(&|plans, other| plans.by_type = other.by_type), !available())
    })
}

/// Each list of indices and each count is moved past its bound. A list that is empty gains an entry.
#[test]
fn a_plan_out_of_bounds_is_refused() {
    const FAR: u32 = u32::MAX >> 4;
    const ZERO: [u32; 8] = [0; 8];
    fn far() -> [u32; 8] {
        [0, 0, 0, 0, 0, 0, 0, FAR]
    }
    fn oct(wt: [u32; 8], tpl: [u32; 8]) -> Oct {
        Oct { steps: 0, at: 0, hasv: false, unit: false, wt, tpl }
    }
    let changes: [fn(&mut Plan<4>); 45] = [
        |p| p.mu = CB - 1,
        |p| p.mu -= 8,
        |p| p.m -= 8,
        |p| p.na.push(0),
        |p| p.a0.push(0),
        |p| p.rbs[0] = 4,
        |p| p.a0[0] += 1,
        |p| *p.a0.last_mut().unwrap() += 8,
        |p| p.use_a.truncate(p.nat()),
        |p| p.use_b.truncate(p.nb),
        |p| p.sa.push([0, FAR, 2]),
        |p| p.sb.push([0, FAR, 2]),
        |p| p.diag.push([0; 3]),
        |p| p.diag[0][0] = FAR,
        |p| p.diag[0][1] = FAR,
        |p| p.cfac.push(ZERO),
        |p| (p.cdiag.extend([[FAR, 0, 0]; 8]), p.cfac.push(ZERO)).1,
        |p| (p.cdiag.extend([[0, FAR, 0]; 8]), p.cfac.push(ZERO)).1,
        |p| (p.cdiag.extend([[0; 3]; 8]), p.cfac.push(far())).1,
        |p| p.vadd.push([FAR, 0]),
        |p| p.vadd.push([0, FAR]),
        |p| p.pts.push([far(), ZERO]),
        |p| p.pts.push([ZERO, far()]),
        |p| p.octs.push(oct(far(), ZERO)),
        |p| p.octs.push(oct(ZERO, far())),
        |p| p.ob[2].push([2, 0, 0]),
        |p| p.ob[2].push([0, 64, 0]),
        |p| p.ob[2].push([0, 0, 8]),
        |p| p.segs.push([FAR, 0]),
        |p| p.ksegs.extend([[FAR, 0]; 8]),
        |p| p.ksegs.push([0; 2]),
        |p| p.items.push(FAR),
        |p| p.chunks.push((FAR, [0; 8])),
        |p| p.ko.push((far(), 0)),
        |p| p.eo.push((far(), 0)),
        |p| p.ks.push((far(), [0; 8])),
        |p| p.es.push((far(), [[0; 8]; 4])),
        |p| p.stpl.push(0),
        |p| p.stpl[0] = FAR,
        |p| p.classes.push((0, 0, 0, FAR)),
        |p| p.classes.push((0, 4, 0, 0)),
        |p| p.classes.push((FAR, 0, 0, 0)),
        |p| p.wts.push((alloc::vec![FAR], E::ONE)),
        |p| p.sets.push(alloc::vec![FAR]),
        |p| p.common = Some(alloc::vec![FAR]),
    ];
    let terms = crate::table::decode::decode::<4>(crate::pins::TWO_LAYER[0].pin.terms()).unwrap();
    for (i, change) in changes.into_iter().enumerate() {
        let mut plan = Plan::new(&terms, |_| true).unwrap();
        assert!(plan.bounded());
        change(&mut plan);
        assert!(!plan.bounded(), "change {i}")
    }
}
