//! The cheats whose objects the verifier publishes.
use super::*;
use flat_prove::SlotOracle;

/// Flips a bit of a word of the plane block in a slot.
pub fn flip(oracle: &mut SlotOracle, word: usize, slot: usize) {
    let n = oracle.words.n;
    oracle.block_mut()[word << n | slot] ^= 1
}
/// The slot circuit with one constraint left out.
#[cfg(not(feature = "gf192"))]
pub fn weaker() -> flat_prove::Prover {
    let (mut prover, mut circuit) = (flat_prove::Prover::default(), flat_prove::boolean::slot_circuit().0);
    let row = circuit.gen_rows.len() - 1;
    circuit.gen_rows[row] = circuit.gen_rows[row - 1].clone();
    prover.slot.prepared = engine::boolean::rounds::Prepared::new(circuit);
    prover
}
/// The forged objects of a form, each under the name of its cheat.
pub fn forged(setup: &Setup, v: &Signed) -> Vec<(&'static str, Vec<u8>)> {
    let signatures = &v.signatures.iter().collect::<Vec<_>>();
    let (keys, indices) = (&v.keys[..], &v.indices[..]);
    match setup {
        #[cfg(not(feature = "gf192"))]
        Setup::Held(kind, held, prover) => {
            use flat_prove::held::Stage;
            let messages = flat_verify::Messages::One(&v.message);
            let votes = flat_prove::Votes { keys, held, indices, messages, signatures };
            let pin = flat_verify::pins::pin(*kind, indices.len()).unwrap();
            let with =
                |p: &flat_prove::Prover, f: &dyn Fn(Stage)| p.attempt(&pin, votes, votes, 0, f).unwrap();
            let response = |at: Stage| {
                if let Stage::Built(o, _) = at {
                    flip(o, 5, 1)
                }
            };
            let moved = |at: Stage| {
                if let Stage::Digested(_, ct) = at {
                    ct[..30].rotate_left(15)
                }
            };
            #[cfg(feature = "gf128")]
            if !pin.digested() {
                let late = |at: Stage| {
                    if let Stage::Digested(o, _) | Stage::Committed(o) = at {
                        flip(o, 5, 1)
                    }
                };
                let idle = |at: Stage| {
                    if let Stage::Started(value) = at {
                        *value = Some(flat_verify::pins::GRIND_EACH)
                    }
                };
                return vec![
                    ("response", with(prover, &response)),
                    ("commitment", with(prover, &late)),
                    ("nonce", with(prover, &idle)),
                    ("circuit", with(&weaker(), &|_| ())),
                ];
            }
            match pin.form {
                flat_verify::Form::Whole => vec![("digest", with(prover, &moved))],
                flat_verify::Form::Half => vec![("response", with(prover, &response))],
            }
        }
        #[cfg(not(feature = "gf128"))]
        Setup::Registered(key_table, prover) => {
            use flat_prove::registered::{Stage, Votes};
            let votes = Votes { keys, key_table, indices, message: &v.message, signatures };
            let pin = flat_verify::pins::registered(keys.len(), indices.len()).unwrap();
            let with = |f: &dyn Fn(Stage)| prover.attempt(&pin, votes, votes, 0, f).unwrap();
            let cheat = |name| {
                move |at: Stage| match (name, at) {
                    ("response", Stage::Built(o)) => flip(o, 5, 1),
                    ("digest", Stage::Digested(_, ct)) => ct[..30].rotate_left(15),
                    ("weights", Stage::Valued(x)) => x.ends.ring_weights.swap(7, 8),
                    _ => (),
                }
            };
            let mut all: Vec<_> = ["response", "digest", "weights"].map(|n| (n, with(&cheat(n)))).into();
            let short = flat_verify::pins::RegisteredPin { grind_queries: 1, ..pin };
            all.push(("grinding", prover.attempt(&short, votes, votes, 0, &|_| ()).unwrap()));
            all
        }
    }
}
