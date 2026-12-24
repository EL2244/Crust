//! Each test on a request, on a program and on what the caller owes, beside a case that passes, and what a stop erases.
mod common;

use common::moves::*;
use common::programs::{Adder, Products};
use common::rings::flat;
use common::{KID, Moves, Turn, ask, dealt, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Q;
use seed_engine::Abort;
use seed_engine::keys::Keys;
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Cut, Factors, Family, Form, Program, Ring, Wire};
use seed_engine::run::Run;

fn salt(keys: &Keys) -> Salt {
    Salt::draw(keys, &KID, &SEEDS.get("salt", keys.me, 0))
}

/// Each request has the own salt at each place, so that one test alone refuses it.
#[test]
fn each_test_on_a_request_refuses_alone() {
    let t = terms(7, 2);
    let (keys, other) = (dealt(&t, SEEDS), dealt(&t, Seeds::Fixed("another set-up")));
    let (own, setup) = (salt(&keys[1]), keys[1].name);
    let request = |preparers, outsiders, count| Request {
        kid: KID,
        setup,
        preparers,
        outsiders,
        body: Vec::new(),
        salts: vec![own.bytes(); count],
    };
    assert!(
        request(31, 0, 5).admits(&keys[1], &own).is_ok() && request(61, 2, 6).admits(&keys[1], &own).is_ok()
    );
    let bad = [
        Request { kid: [8; 64], ..request(31, 0, 5) },
        request(31, 1, 5),
        request(31 | 128, 0, 6),
        request(31, 128, 6),
        request(61, 0, 5),
        request(15, 16, 5),
        request(31, 0, 4),
        request(31, 0, 6),
    ];
    assert!(bad.iter().all(|r| r.admits(&keys[1], &own) == Err(Abort::Order)));
    // The salt of another set-up stands at each place.
    let listed = Request { salts: vec![salt(&other[1]).bytes(); 5], ..request(31, 0, 5) };
    assert_eq!(listed.admits(&keys[1], &salt(&other[1])), Err(Abort::Order));
    let there = Request { setup: other[1].name, ..listed };
    assert_eq!(there.admits(&other[1], &salt(&other[1])), Ok(()));
    assert_eq!(there.admits(&keys[1], &salt(&other[1])), Err(Abort::Order));

    let plan = Products::new(&t, parties(2, 5, 6), 12, 1).unwrap().plan;
    let start = |r: &Request| Run::start(&keys[1], salt(&keys[1]), r, b"", plan.clone()).err();
    assert_eq!(start(&request(31, 32, 6)), None);
    assert_eq!(start(&request(31, 64, 6)), Some(Abort::Order));
    assert_eq!(start(&request(47, 16, 6)), Some(Abort::Order));
    assert_eq!(start(&request(95, 32, 7)), Some(Abort::Order));
}

#[test]
fn each_rule_on_a_program_refuses_alone() {
    let (t, base) = (terms(6, 2), parties(2, 5, 6));
    type Case<'a> = &'a dyn Fn(&mut Program, bool);
    let build = |good: bool, case: Case| {
        let mut p = Program::new(&t, base);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.keep(Form::product(x, x, None), 31, 0);
        case(&mut p, good);
        p.finish().is_ok()
    };
    fn pick<T>(good: bool, a: T, b: T) -> T {
        if good { a } else { b }
    }
    let all = |p: &mut Program, ring, count| p.source(Family::All, ring, count);
    let cut = Cut { group: 4, bits: 13, kept: 9, offset: (1 << 13) - 1 };
    let tied = |p: &mut Program, ring, a: u32, numbers: bool| {
        let (x, side) = (p.source(Family::Known(1, 0), Ring::Bit, 8), all(p, ring, 8));
        let tie = p.tie(side);
        if numbers {
            p.numbers(1, &[(x, 1)], Factors::Direct(tie, a));
        }
    };
    let form =
        |p: &mut Program, ring, count| Form::product(all(p, Ring::Residue, 8), all(p, ring, count), None);
    let cases: [Case; 24] = [
        &|p, g| {
            let form = form(p, Ring::Residue, 8);
            p.keep(form, pick(g, 31, 15), 0);
        },
        &|p, g| {
            let form = form(p, Ring::Residue, 8);
            p.open(form, pick(g, 31, 15), 0);
        },
        &|p, g| {
            let x = all(p, Ring::Bit, 8);
            p.keep(Form::linear(x), pick(g, 7, 3), 0);
        },
        &|p, g| {
            let form = form(p, pick(g, Ring::Residue, Ring::Bit), 8);
            p.keep(form, 31, 0);
        },
        &|p, g| {
            let form = form(p, Ring::Residue, pick(g, 8, 9));
            p.open(form, 31, 0);
        },
        &|p, g| {
            let x = all(p, Ring::Bit, 8);
            p.keep(pick(g, Form::linear(x), Form::default()), 31, 0);
        },
        &|p, g| tied(p, Ring::Residue, pick(g, Q - 1, Q), true),
        &|p, g| tied(p, Ring::Residue, 1, g),
        &|p, g| tied(p, pick(g, Ring::Residue, Ring::Bit), 1, true),
        &|p, g| _ = p.cut(3, 8, Cut { bits: pick(g, 13, 14), ..cut }, 1),
        &|p, g| _ = p.cut(3, 8, Cut { offset: cut.offset + !g as u32, ..cut }, 1),
        &|p, g| _ = p.cut(3, 8, Cut { kept: pick(g, 1, 0), ..cut }, 1),
        &|p, g| _ = p.cut(3, 8, Cut { bits: 9, kept: pick(g, 9, 10), ..cut }, 1),
        &|p, g| _ = p.cut(3, 8, Cut { group: pick(g, 8, 0), ..cut }, 1),
        &|p, g| _ = p.loose(pick(g, Ring::F, Ring::Residue), 1, 0, 31, 1),
        &|p, g| _ = p.loose(Ring::K, 1, pick(g, 5, 6), 31, 1),
        &|p, g| _ = p.loose(Ring::K, 1, pick(g, 0, 32), 31, 1),
        &|p, g| {
            let x = p.source(Family::Known(0, 0), pick(g, Ring::Bit, Ring::Residue), 8);
            p.claim(Form::product(x, x, None));
        },
        &|p, g| {
            let x = all(p, Ring::Bit, 8);
            p.concat(&[(x, 3, pick(g, 5, 6))]);
        },
        &|p, g| {
            let x = all(p, pick(g, Ring::Bit, Ring::K), 8);
            p.concat(&[(x, 0, 8)]);
        },
        &|p, g| {
            let (x, shown) = (all(p, Ring::Bit, 8), p.sum(3, 8, 1).1);
            let bits = p.given_public(8, 0);
            p.and(x, pick(g, bits, shown));
        },
        &|p, g| _ = all(p, Ring::F, pick(g, 1, 0)),
        &|p, g| _ = p.source(Family::Known(0, pick(g, 6, 14)), Ring::Bit, 8),
        &|p, g| _ = p.sum(pick(g, 3, 0), 8, 1),
    ];
    for (i, case) in cases.into_iter().enumerate() {
        assert!(build(true, case) && !build(false, case), "case {i}");
    }
    let mut p = Program::new(&t, base);
    p.sum(3, 8, 1);
    assert!(p.finish().is_err(), "no wire is tested");
}

#[test]
fn each_rule_on_values_modulo_2_n_and_p_refuses_alone() {
    let (t, base) = (terms(6, 2), parties(2, 5, 6));
    type Case<'a> = &'a dyn Fn(&mut Program, bool);
    fn pick<T>(good: bool, a: T, b: T) -> T {
        if good { a } else { b }
    }
    let all = |p: &mut Program, ring, count| p.source(Family::All, ring, count);
    // A star on x and s, with these rings and counts for the linear part, x and s.
    let star = |p: &mut Program, wires: [(Ring, usize); 3]| {
        let [r, x, s] = wires.map(|(ring, count)| all(p, ring, count));
        Form { star: Some((x, s)), ..Form::linear(r) }
    };
    let z = |count| (Ring::Z(17), count);
    let fine = [z(256), z(1280), z(1280)];
    let but = |good: bool, at: usize, other| core::array::from_fn(|i| pick(good || i != at, fine[i], other));
    // A place under rho, with its square, after which a bad program reads rho again.
    let under = |p: &mut Program, good: bool, more: &dyn Fn(&mut Program, Wire)| {
        let (rho, other, x) = (all(p, Ring::Z(9), 256), all(p, Ring::Z(9), 256), all(p, Ring::Bit, 256));
        p.open(Form::product(rho, rho, Some(rho)), 31, 0);
        p.keep_under(Form::linear(x), 7, 0, rho);
        more(p, pick(good, other, rho));
    };
    let open = |p: &mut Program, form| _ = p.open(form, 31, 0);
    // An open place on a form that also reads a further source.
    let beside = |p: &mut Program, form: &dyn Fn(Wire) -> Form| {
        let y = all(p, Ring::Z(9), 256);
        open(p, form(y));
    };
    let cases: [Case; 45] = [
        &|p, g| {
            let (read, unread) = (p.source_up(8).0, p.source_small(8).2[0]);
            p.low(pick(g, read, unread));
        },
        &|p, g| _ = all(p, Ring::Z(pick(g, 1, 0)), 8),
        &|p, g| _ = all(p, Ring::Z(pick(g, 41, 42)), 8),
        &|p, g| _ = p.given(Ring::Z(pick(g, 1, 0)), 8, 0, 0),
        &|p, g| _ = p.given(Ring::Z(pick(g, 41, 42)), 8, 0, 0),
        &|p, g| _ = p.source(Family::Known(0, 0), pick(g, Ring::P, Ring::Z(9)), 8),
        &|p, g| _ = p.source(Family::One(3), pick(g, Ring::P, Ring::Z(9)), 8),
        &|p, g| _ = all(p, pick(g, Ring::Z(17), Ring::L(17)), 1),
        &|p, g| _ = p.given(pick(g, Ring::Z(17), Ring::L(17)), 1, 0, 0),
        &|p, g| _ = p.input(0, pick(g, Ring::Bit, Ring::Z(9)), 8, 1),
        &|p, g| {
            let (value, second) = p.source_up(8);
            open(p, Form::linear(pick(g, value, second)));
        },
        &|p, g| {
            let (value, second) = p.source_down(8);
            p.keep(Form::linear(pick(g, second, value)), 31, 0);
        },
        &|p, g| {
            let (x, y) = (all(p, Ring::Z(9), 8), all(p, Ring::Z(pick(g, 9, 10)), 8));
            open(p, Form::product(x, y, None));
        },
        &|p, g| {
            let x = all(p, pick(g, Ring::Z(9), Ring::Residue), 8);
            p.low(x);
        },
        &|p, g| {
            let form = star(p, fine);
            p.open(form, pick(g, 31, 15), 0);
        },
        &|p, g| {
            let form = star(p, fine);
            p.keep(form, pick(g, 31, 15), 0);
        },
        &|p, g| {
            let form = star(p, fine);
            open(p, Form { linear: pick(g, form.linear, None), ..form });
        },
        &|p, g| {
            let form = star(p, but(g, 1, (Ring::Z(16), 1280)));
            open(p, form);
        },
        &|p, g| {
            let form = star(p, but(g, 2, (Ring::Z(16), 1280)));
            open(p, form);
        },
        &|p, g| {
            let form = star(p, but(g, 1, z(2560)));
            open(p, form);
        },
        &|p, g| {
            let form = star(p, but(g, 2, z(256)));
            open(p, form);
        },
        &|p, g| {
            let form = star(p, pick(g, fine, [z(128), z(640), z(1280)]));
            open(p, form);
        },
        &|p, g| {
            let form = star(p, fine.map(|(ring, count)| (pick(g, ring, Ring::Residue), count)));
            open(p, form);
        },
        &|p, g| {
            let (rho, x) = (all(p, Ring::Z(9), 8), all(p, pick(g, Ring::Bit, Ring::Z(9)), 8));
            p.keep_under(Form::linear(x), 31, 0, rho);
        },
        &|p, g| {
            let (rho, x) = (all(p, Ring::Z(9), pick(g, 8, 9)), all(p, Ring::Bit, 8));
            p.keep_under(Form::linear(x), 31, 0, rho);
        },
        &|p, g| {
            let (rho, x) = (all(p, Ring::Z(9), 8), all(p, Ring::Bit, 8));
            p.keep_under(Form::product(x, x, None), pick(g, 31, 15), 0, rho);
        },
        &|p, g| {
            let (rho, given, x) = (all(p, Ring::Z(9), 8), p.given(Ring::Z(9), 8, 0, 0), all(p, Ring::Bit, 8));
            p.keep_under(Form::linear(x), 31, 0, pick(g, rho, given));
        },
        &|p, g| {
            let (rho, twice, x) = (all(p, Ring::Z(17), 8), p.source_up(8).0, all(p, Ring::Bit, 8));
            p.keep_under(Form::linear(x), 31, 0, pick(g, rho, twice));
        },
        &|p, g| {
            under(p, g, &|p, rho| {
                let x = all(p, Ring::Bit, 256);
                p.keep_under(Form::linear(x), 7, 0, rho);
            })
        },
        &|p, g| under(p, g, &|p, rho| _ = p.low(rho)),
        &|p, g| under(p, g, &|p, rho| open(p, Form::linear(rho))),
        &|p, g| under(p, g, &|p, rho| open(p, Form::product(rho, rho, None))),
        &|p, g| under(p, g, &|p, rho| _ = p.keep(Form::product(rho, rho, Some(rho)), 31, 0)),
        &|p, g| {
            let (rho, other, x) =
                (all(p, Ring::Z(9), 1280), all(p, Ring::Z(9), 1280), all(p, Ring::Bit, 1280));
            let r = all(p, Ring::Z(9), 256);
            p.keep_under(Form::linear(x), 7, 0, rho);
            open(p, Form { star: Some((other, pick(g, other, rho))), ..Form::linear(r) });
        },
        &|p, g| {
            let (rho, other, x) =
                (all(p, Ring::Z(9), 1280), all(p, Ring::Z(9), 1280), all(p, Ring::Bit, 1280));
            let r = all(p, Ring::Z(9), 256);
            p.keep_under(Form::linear(x), 7, 0, rho);
            open(p, Form { star: Some((pick(g, other, rho), other)), ..Form::linear(r) });
        },
        &|p, g| under(p, g, &|p, rho| beside(p, &|y| Form::product(rho, y, None))),
        &|p, g| under(p, g, &|p, rho| beside(p, &|y| Form::product(y, rho, None))),
        &|p, g| under(p, g, &|p, rho| beside(p, &|y| Form::product(rho, y, Some(rho)))),
        &|p, g| {
            under(p, g, &|p, rho| {
                beside(p, &|y| Form { products: vec![(rho, rho), (y, y)], ..Form::linear(rho) })
            })
        },
        &|p, g| {
            under(p, g, &|p, rho| {
                let s = all(p, Ring::Z(9), 1280);
                open(p, Form { star: Some((s, s)), ..Form::product(rho, rho, Some(rho)) })
            })
        },
        &|p, g| _ = all(p, pick(g, Ring::P, Ring::Six), 1),
        &|p, g| _ = p.given(pick(g, Ring::P, Ring::Six), 1, 0, 0),
        &|p, g| {
            let (form, second) = (star(p, [(Ring::P, 256); 3]), p.source_up(256).1);
            let (x, s) = form.star.unwrap();
            open(p, Form { star: Some((pick(g, x, second), s)), ..form });
        },
        &|p, g| {
            let (form, first) = (star(p, [(Ring::P, 256); 3]), p.source_down(256).0);
            let (x, s) = form.star.unwrap();
            open(p, Form { star: Some((x, pick(g, s, first))), ..form });
        },
        &|p, g| {
            let (form, unread) = (star(p, fine), p.source_small(1280).2[0]);
            let (x, s) = form.star.unwrap();
            open(p, Form { star: Some((pick(g, x, unread), s)), ..form });
        },
    ];
    for (i, case) in cases.into_iter().enumerate() {
        let build = |good| {
            let mut p = Program::new(&t, base);
            let x = all(&mut p, Ring::Bit, 8);
            p.keep(Form::product(x, x, None), 31, 0);
            case(&mut p, good);
            p.finish().err()
        };
        assert_eq!((build(true), build(false)), (None, Some(Abort::Order)), "case {i}");
    }
    type More<'a> = &'a dyn Fn(&mut Program, Wire);
    let more: [More; 10] = [
        &|p, _| _ = (p.source_up(8), p.source_down(8), p.source_in_all_slots(1)),
        &|p, _| _ = p.sum(3, 8, 1),
        &|p, x| p.claim(Form::linear(x)),
        &|p, x| _ = p.not(x),
        &|p, _| _ = p.given(Ring::K, 1, 0, 0),
        &|p, _| _ = all(p, Ring::L(41), 1),
        &|p, _| {
            let side = all(p, Ring::Residue, 8);
            p.tie(side);
        },
        &|p, _| _ = p.factors(8, 0),
        &|p, _| _ = p.picks(3, 0),
        &|p, x| {
            let by = p.factors(8, 0);
            p.numbers(0, &[(x, 1)], by);
        },
    ];
    for (i, case) in more.into_iter().enumerate() {
        let mut p = Program::new(&t, base);
        let x = p.source(Family::Known(0, 0), Ring::Bit, 8);
        case(&mut p, x);
        assert_eq!(p.outside().is_ok(), i == 0, "a program of sources, case {i}");
    }
}

#[test]
fn a_star_reads_wires_of_its_own_slot() {
    let (t, base) = flat(4, 1, 2);
    let built = |slots: [usize; 2]| {
        let mut p = Program::new(&t, base);
        let [x, s] = slots.map(|slot| {
            p.turn_to(slot);
            p.source(Family::All, Ring::Z(17), 1280)
        });
        p.turn_to(1);
        let r = p.source(Family::All, Ring::Z(17), 256);
        p.open(Form { star: Some((x, s)), ..Form::linear(r) }, 15, 0);
        p.finish().err()
    };
    assert_eq!([[1, 1], [0, 1], [1, 0]].map(built), [None, Some(Abort::Order), Some(Abort::Order)]);
}

/// Party 2 deals. A party loses an input, the side of a tie, a value of the set, a public vector or a mask.
#[test]
fn a_value_that_the_caller_owes_is_missing() {
    let a = Adder::new(&terms(3, 1), parties(1, 3, 3), 20).unwrap();
    let end = |enter: Hook| play(&a.terms, &a, 0, Moves { rules: 0, enter, alter: None, lie: &mut |_| {} });
    assert_eq!(end(&NOBODY).passed(&[0, 1, 2]), 3);
    let at = |round: usize, who: usize, me: usize, run: &Run| me == who && run.done() == round;
    let top = a.plan.ready_public(a.top);
    let mask = |w| a.plan.parts_of(a.plan.place_of(w)).0.unwrap();
    let hooks: [(usize, Hook); 6] = [
        (2, &|me, run| {
            if at(0, 2, me, run) {
                *run.values_mut(mask(a.summands[0].bits[5])) = Data::None
            }
        }),
        (1, &|me, run| {
            if at(0, 1, me, run) {
                *run.points_mut(mask(a.carries[0])) = Data::None
            }
        }),
        (2, &|me, run| {
            if at(0, 2, me, run) {
                *run.values_mut(a.summands[0].bits[5]) = Data::None
            }
        }),
        (1, &|me, run| {
            if at(0, 1, me, run) {
                *run.points_mut(a.ties[0].0) = Data::None
            }
        }),
        (0, &|me, run| {
            if at(0, 0, me, run) {
                *run.values_mut(a.summands[1].bits[0]) = Data::None
            }
        }),
        (1, &|me, run| {
            if at(top, 1, me, run) {
                *run.public_mut(a.flipped) = Data::None
            }
        }),
    ];
    for (who, hook) in hooks {
        let end = end(hook);
        assert!(end.ends[who] == Err(Abort::Order) && (0..3).all(|j| end.runs[j].is_none() == (j == who)));
    }
}

#[test]
fn a_stop_and_a_last_use_erase() {
    let a = Adder::new(&terms(3, 1), parties(1, 3, 3), 20).unwrap();
    let (keys, d) = (dealt(&a.terms, SEEDS), a.plan.dealers().remove(0));
    let (round, last) = (a.plan.round(d.gaps), a.plan.rounds() + 1);
    // After the engine's steps for the notes the dealer holds values, a note and the weights of its ties.
    let alter = |me, run: &mut Run| {
        if me == 2 && run.done() + 1 == round {
            let held = |run: &mut Run| {
                let note = !matches!(run.handed_mut(d.gaps), Data::None);
                let (bits, xi) = (a.summands[0].bits[0], a.summands[0].xi);
                let values = [run.known_bits(bits).len(), run.known_residues(xi).len(), run.bits(bits).len()];
                [note, values[0] > 0, values[1] > 0, values[2] > 0, !run.weights(a.ties[0].1).is_empty()]
            };
            assert_eq!(held(run), [true; 5]);
            run.stop();
            assert_eq!(held(run), [false; 5]);
        }
    };
    let end =
        play(&a.terms, &a, 0, Moves { rules: 0, enter: &NOBODY, alter: Some(&alter), lie: &mut |_| {} });
    assert_eq!(end.passed(&[0, 1, 2]), 0);
    let mut lie = |turn: Turn| {
        if turn.step == last {
            let run = turn.runs[0].as_mut().unwrap();
            assert!(run.bits(a.carries[0]).is_empty() && !run.bits(a.digits[0]).is_empty());
            assert_eq!(run.kept().len(), 64);
            run.stop();
            assert!(run.kept().is_empty());
        }
    };
    let end = play(&a.terms, &a, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie });
    assert_eq!((end.passed(&[0]), end.passed(&[1, 2])), (0, 2));
    let request = ask(&mut Meter::new(3), &keys, &a.plan, SEEDS, 0).unwrap().1;
    let mut run = Run::start(&keys[0], salt(&keys[0]), &request, b"", a.plan.clone()).unwrap().0;
    assert_eq!(run.kept().len(), 32);
    run.stop();
    assert!(run.kept().is_empty());
}

#[test]
fn a_pass_erases_the_wires_of_the_link_and_the_check() {
    let a = Adder::new(&terms(3, 1), parties(1, 3, 3), 20).unwrap();
    let (d, last) = (a.plan.dealers().remove(0), a.plan.rounds() + 1);
    let (x_0, list) = (a.plan.levels(Ring::K).2.unwrap().0, a.plan.parts_of(d.list).1.unwrap());
    let held = |run: &Run| {
        let (k, f) = (run.k(a.plan.blinds(Ring::K)).len(), run.f(a.plan.blinds(Ring::F)).len());
        let nu = [run.residues(d.nu.0).len(), run.known_residues(d.nu.0).len()];
        [k, f, nu[0], nu[1], run.k(x_0).len(), run.k(list).len(), run.kept().len()].map(|n| n > 0)
    };
    let mut lie = |turn: Turn| assert!(turn.step != last || held(turn.run(2)) == [true; 7]);
    let end = play(&a.terms, &a, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie });
    assert!(end.passed(&[0, 1, 2]) == 3 && held(end.run(2)) == [false; 7]);
    assert!(!end.run(2).bits(a.digits[0]).is_empty());
    let (open, mut runs) = (a.plan.levels(Ring::K).2.unwrap().1, end.runs);
    assert!(runs.iter_mut().flatten().all(|run| matches!(run.handed_mut(open), Data::None)));
}

#[test]
fn rounds_have_two_bytes() {
    let t = common::terms(3, 1);
    let builds = |after: usize| {
        let mut p = Program::new(&t, common::parties(1, 3, 3));
        let x = p.source(Family::All, Ring::Bit, 8);
        p.open(Form::linear(x), 7, after);
        p.finish().is_ok()
    };
    assert!(builds(65533) && !builds(65534) && !builds(1 << 45));
    // The levels of the check come after the last place.
    let folded = |after: usize| {
        let mut p = Program::new(&t, common::parties(1, 3, 3));
        let x = p.source(Family::All, Ring::Bit, 4096);
        p.open(Form::product(x, x, None), 7, after);
        p.finish().is_ok()
    };
    assert!(folded(65500) && !folded(65533));
    // A claim on a wire that is given late, with no folds.
    let late = |ready: usize| {
        let among = seed_engine::program::Parties { folds: false, ..common::parties(1, 4, 4) };
        let mut p = Program::new(&common::terms(4, 1), among);
        let a = p.given(Ring::Bit, 8, ready, 1);
        p.claim(Form::product(a, a, Some(a)));
        p.finish().is_ok()
    };
    assert!(late(65534) && !late(65535) && !late(1 << 45));
}
