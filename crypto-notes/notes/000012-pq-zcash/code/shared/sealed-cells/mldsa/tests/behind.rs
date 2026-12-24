//! Attacks on the step Ml of the ML-DSA-87 option. Each is refused, and passes once the named check is deleted.
use authority::signer::{Params, Seat};
use base::{without, Dg, Z};
use flat::{ap::Signer, SignatureCheck};
use prover::circuit::Cx;
use sc_mldsa::{behind::*, *};
use values::{ok, signature::Scheme, sn, Tally};

#[test]
fn reading_the_child() {
    let s = MlDsa::new(Ring::Product, 1, SHAPE_ML);
    let p = Params { alg: s.alg(), ..Params::new(Scheme::Ap) };
    let (seed, msg, part) = ([1; 4], [2; 4], [3; 4]);
    let seat = Seat { kd: s.key_digest(&seed), msg, ..Default::default() };
    let idle = Sign { msg, seat, sig: s.sign(&seed, &msg, &Z), ..Default::default() };
    let holds = |child: &Dg, w: &Sign| { let mut c = Cx::native(); let child = c.cd(child); ml(&mut c, &p, &s, &child, w); c.ok };
    let done = Tally { need: 0, last: 1, ak: [[7; 4]; 4] };
    let child = sn(&part, &ok(&done, &msg));
    assert!(holds(&Z, &idle) && holds(&child, &Sign { on_p: 1, on_o: 1, p: part, o: ok(&done, &msg), state: done, ..idle.clone() }));
    let other = ok(&Tally::default(), &msg);
    for (name, child, w) in [
        ("ml.child", Z, Sign { on_p: 1, p: part, ..idle.clone() }),
        ("ml.child", Z, Sign { on_o: 1, o: ok(&done, &msg), state: done, ..idle.clone() }),
        ("ml.ok", sn(&Z, &other), Sign { on_o: 1, o: other, state: done, ..idle.clone() }),
        ("ml.state.zero", Z, Sign { state: done, ..idle.clone() }),
        ("ml.msg", Z, Sign { seat: Seat { msg: [9; 4], ..idle.seat.clone() }, ..idle.clone() }),
        ("ml.key", Z, Sign { seat: Seat { kd: [9; 4], ..idle.seat.clone() }, ..idle.clone() }),
    ] {
        assert!(!holds(&child, &w) && without(&[name], || holds(&child, &w)), "{name}");
    }
}
