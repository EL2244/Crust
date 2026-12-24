//! Leaves, a proof and its test for the check of secrets: CT_EXAMPLE=ct-relation bash ct.sh glaze-lasting-samples.
#[allow(dead_code)]
#[path = "../tests/cases/world.rs"]
mod world;
use glaze_lasting_samples::relation::{self, Block, Places, Pre};
use glaze_lasting_samples::samples::{On, Toward};
use moulin_core::secret::Secret;

fn hidden(x: Vec<i32>) -> Secret<Vec<i32>> {
    Secret::new(x.into_iter().map(ct::secret).collect())
}

fn main() {
    let (w, places) =
        (world::world(1), Places { setup: [1; 64], run: [2; 64], prover: 0, block: 0, rank: 1 });
    let own = Vec::from_iter((0..256).map(|x| x * x % 41 - 20));
    let long = Vec::from_iter((0..20 * 256).map(|x: i64| (x * x % 4_000_037 - 2_000_000) as i32));
    let digits = Vec::from_iter((0..20).map(|c| 107 * c - 1024));
    let keys = Vec::from_iter(long.iter().enumerate().map(|(x, t)| digits[x / 256] * own[x % 256] - t));
    let (own, none) = (hidden(own), || Secret::new(Vec::new()));
    let (toward, on) = (
        Toward { long: hidden(long), joined: none() },
        On { digits: hidden(digits), long: hidden(keys), joined: none() },
    );
    let block = Block { context: w.context, seed: ct::secret(w.seed), kappa: ct::secret(w.kappa) };
    let pre = Pre {
        a: ct::secret(w.pre.a),
        j: ct::secret(w.pre.j),
        e: ct::secret(w.pre.e),
        mu: ct::secret(w.pre.mu),
    };
    relation::leaves(&places, &own, &block, w.attempt, std::slice::from_ref(&pre));
    for seed in 1..4 {
        let (radius, bytes) = (ct::secret(w.radius), ct::secret([seed; 32]));
        let made = relation::prove(
            &w.statement(),
            &places,
            &own,
            &block,
            &pre,
            radius,
            &[],
            &bytes,
            &[[1, 0]],
            std::slice::from_ref(&toward),
        );
        let proof = made.expect("a proof");
        let read = relation::read(w.statement(), places.clone(), 0, &proof.listed, &proof.handed[0])
            .expect("a proof");
        assert_eq!(ct::open(relation::test(&read, 1, 0, &on)), 0);
    }
    let past = ct::secret(w.radius + 6_000);
    assert!(
        relation::prove(&w.statement(), &places, &own, &block, &pre, past, &[], &[9; 32], &[], &[]).is_err()
    );
    println!("leaves, three proofs and a refusal ran");
}
