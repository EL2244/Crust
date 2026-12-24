//! One mask mod q for the rounding pairs of a batch. Nobody is corrupt, and the coordinator tells no lie. It reads the
//! responses of round 6, which are the mask plus c s1, and subtracts those of two attempts that signed.
use attacks_moulin_majority::desk::{End, Session, keyed, phase, run};
use attacks_moulin_majority::world::{World, forges, life};
use attacks_moulin_majority::{algebra, framed, play};
use harness::stock;
use mldsa::sample::challenge;
use mldsa::{Poly, Set};
use moulin_core::field::Fq;
use moulin_core::pack::read_values;
use moulin_majority::committee::Task;
use resets::algebra::from_responses;

#[test]
fn two_attempts_on_one_mask() {
    let w = World::new("shared mask", 5, true);
    let (on, set) = (keyed(&w, 3, 5, 0).0, [1, 2, 3]);
    let session = Session::batch(&w, &on, 0, Task::batch(&on, &set, 8, 0, 0).unwrap());
    let mut ran = run(&w, &session, &[life(1); 3], &mut |_, _| {});
    let End::Batch(batch) = &mut ran.end else { panic!("{}", ran.end.told()) };
    w.approve(&session.machines, &framed(b"one"));
    let mut signed = Vec::<([Poly; 5], Poly)>::new();
    for number in batch.left() {
        let done = phase(&mut ran.processes, batch, &[number], &framed(b"one"), &mut |_, _| {});
        let Some(signature) = done.signatures.first() else { continue };
        stock::assert_verifies(on.key.bytes(), b"", b"one", signature);
        let points = [0, 1, 2].map(|i| read_values::<Fq>(&done.rounds[5].entry(0, i)));
        let z = algebra::through(&set, &points, 0);
        let z = std::array::from_fn(|k| std::array::from_fn(|i| z[256 * k + i].value() as u32));
        signed.push((z, challenge(Set::MlDsa65, signature)));
    }
    play("two or more attempts give valid signatures", (signed.len() >= 2).to_string(), "true");
    let s1 = from_responses(&signed[0].0, &signed[0].1, &signed[1].0, &signed[1].1);
    let s1 = s1.map(|s1| Vec::from_iter(s1.as_flattened().iter().map(|&x| Fq::reduce(x.into()))));
    let won = s1.is_some_and(|s1| forges(on.key.bytes(), &s1));
    play("two responses", if won { "a forgery" } else { "no forgery" }, "no forgery");
}
