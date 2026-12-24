//! What `docs/protocols/fewer-rounds.md` needs from a backend with its own [`Abb::mul_masked`].
//! None of it shows in the results of a computation.

use super::Backend;
use crate::{Abb, Field, Product, Result, Shared};
use tf_core::{BitMatrix, Prg};
use tf_net::adversary::{Attack, Damage, Fault, Message, Run, simulate};

/// Enough to reach a low memory limit, and to tell a share from other messages by its length.
const LANES: usize = 129 * 512;
/// The lanes of a share that the simulator logs.
const LOGGED: usize = 256;
/// The steps that are masked products. Steps 2 and 5 open an unrelated value.
const PRODUCTS: [usize; 3] = [1, 3, 4];

impl Backend {
    /// Tests that masked products are padded, compared and checked. After equivocation, honest parties
    /// may send the first `safe_rounds` rounds of a check, which must reveal nothing about their shares.
    pub fn masked_products(&self, safe_rounds: usize) {
        self.shares_are_freshly_padded();
        self.the_result_is_the_sum_of_the_messages();
        self.lanes_stay_apart();
        self.equivocation_stops_everyone_in_time(safe_rounds);
        self.a_consistent_lie_is_caught();
    }

    /// If all shares of the operands and the mask are zero, only the pads are left. The one relation
    /// among them must be that those of each product sum to zero.
    fn shares_are_freshly_padded(&self) {
        let run = self.run_masked(&Attack::default(), |abb, _| Ok(Shared::zero(abb.one().len(), 1, LANES)));
        let mut span = vec![BitMatrix::zero(1, LOGGED)];
        for step in PRODUCTS {
            for pad in (1..self.parties).map(|party| share(&run, step, party)) {
                assert!(!span.contains(&pad), "a pad is missing or reused in step {step}");
                span = span.into_iter().flat_map(|sum| [sum.clone() ^ &pad, sum]).collect();
            }
        }
    }

    /// This must hold even on inconsistent shares, or a digest of the result would depend on secrets.
    fn the_result_is_the_sum_of_the_messages(&self) {
        let results = std::sync::Mutex::new(Vec::new());
        // Marking a party as corrupt only makes it ignore failed checks.
        let everyone = Attack { corrupt: (0..self.parties).collect(), fault: Fault::None };
        let run = simulate(self.parties, &everyone, |net, _| {
            let abb = &mut *(self.connect)(net).unwrap();
            let [scalar, vector, mask] = &[(); 3].map(|()| garbage(abb));
            let result = abb.mul_masked(Product { field: Field::Gf2, scalar, vector }, mask).unwrap();
            results.lock().unwrap().push(result.slice_lanes(0..LOGGED));
        });
        let sum = (1..self.parties).fold(share(&run, 0, 0), |sum, party| sum ^ &share(&run, 0, party));
        assert!(results.into_inner().unwrap() == vec![sum; self.parties], "a result is not the sum");
    }

    /// One lane's pad may be another lane's operand. So if a product is made twice, each time with
    /// garbage for shares in the same lanes, the results must agree in all other lanes.
    fn lanes_stay_apart(&self) {
        let spoilt = Prg::new([1; 32]).matrix(1, 1100);
        let restrict = |bits: &BitMatrix| Field::Gf2.product(&spoilt, bits);
        let spoil = |secret: &Shared| {
            secret.map(|plane| restrict(&Prg::from_os().matrix(plane.rows(), plane.lanes())) ^ plane)
        };
        let confined = std::sync::Mutex::new(Vec::new());
        let everyone = Attack { corrupt: (0..self.parties).collect(), fault: Fault::None };
        simulate(self.parties, &everyone, |net, _| {
            let abb = &mut *(self.connect)(net).unwrap();
            for (field, rows) in [(Field::Gf2, 1), (Field::Gf2, 5), (Field::Gf4, 8), (Field::Gf16, 4)] {
                let [x, y] = &[field.degree(), rows].map(|rows| abb.random(rows, spoilt.lanes()).unwrap());
                let mut mask =
                    abb.mul(&[Product { field, scalar: &spoil(x), vector: &spoil(y) }]).unwrap().remove(0);
                if rows == 5 {
                    (0..2).for_each(|_| mask ^= &abb.chi(&spoil(y)).unwrap());
                }
                let again = Product { field, scalar: &spoil(x), vector: &spoil(y) };
                let difference = abb.mul_masked(again, &spoil(&mask)).unwrap();
                confined.lock().unwrap().push(restrict(&difference) == difference);
            }
        });
        assert!(confined.into_inner().unwrap() == vec![true; 4 * self.parties], "lanes are mixed");
    }

    /// The cheater's own digest is right for everyone but its victim, so it does not alert the others.
    fn equivocation_stops_everyone_in_time(&self, safe_rounds: usize) {
        let random = |abb: &mut dyn Abb, _| abb.random(1, LANES);
        let honest = self.run_masked(&Attack::default(), random);
        assert!(honest.honest.iter().all(|(_, result)| result.is_ok()));
        for lie in honest.log.messages.iter().filter(|sent| is_share(sent)) {
            let bit = if lie.step == PRODUCTS[0] { 0 } else { LANES - 1 };
            let attack =
                Attack { corrupt: vec![lie.from], fault: Fault::Wire(vec![lie.slot], Damage::Flip(bit)) };
            let run = self.run_masked(&attack, random);
            for (party, result) in &run.honest {
                let later =
                    run.log.messages.iter().filter(|sent| sent.from == *party && sent.step >= lie.step);
                let rounds = later.filter(|sent| !is_share(sent)).count().div_ceil(self.parties - 1);
                assert!(result.is_err() && rounds <= safe_rounds, "party {party} went on after {attack:?}");
            }
        }
    }

    /// The cheater tells everyone the same, so all digests agree.
    fn a_consistent_lie_is_caught(&self) {
        for (cheater, step) in (0..self.parties).zip(PRODUCTS.into_iter().cycle()) {
            let run = self.run_masked(&Attack { corrupt: vec![cheater], fault: Fault::None }, |abb, now| {
                let share = abb.random(1, LANES)?;
                Ok(if (abb.net().me(), now) == (cheater, step) { garbage(abb) } else { share })
            });
            assert!(run.honest.iter().all(|(_, result)| result.is_err()), "step {step} was not checked");
        }
    }

    /// `secret` makes each operand and mask, given the step.
    fn run_masked(
        &self,
        attack: &Attack,
        secret: impl Fn(&mut dyn Abb, usize) -> Result<Shared> + Sync,
    ) -> Run<Result<()>> {
        simulate(self.parties, attack, |net, probe| {
            let abb = &mut *(self.connect)(net)?;
            let unrelated = abb.random(1, 1)?;
            (1..=5).try_for_each(|step| {
                probe.step(step);
                if !PRODUCTS.contains(&step) {
                    return abb.open(&[&unrelated]).map(drop);
                }
                let [scalar, vector, mask] = &[secret(abb, step)?, secret(abb, step)?, secret(abb, step)?];
                abb.mul_masked(Product { field: Field::Gf2, scalar, vector }, mask).map(drop)
            })
        })
    }
}

/// A share that has nothing to do with the other parties' shares.
fn garbage(abb: &dyn Abb) -> Shared {
    Shared::from_planes(abb.one().iter().map(|_| Prg::from_os().matrix(1, LANES)).collect())
}

fn is_share(message: &Message) -> bool {
    message.length == LANES / 8
}

/// The start of the share that `party` sent in `step`, which must be the same for every peer.
fn share<T>(run: &Run<T>, step: usize, party: usize) -> BitMatrix {
    let mut copies =
        run.log.messages.iter().filter(|sent| (sent.step, sent.from) == (step, party) && is_share(sent));
    let first = &copies.next().expect("every party sends a share").prefix;
    assert!(copies.all(|copy| copy.prefix == *first), "party {party} told its peers different things");
    BitMatrix::from_bytes(1, LOGGED, first)
}
