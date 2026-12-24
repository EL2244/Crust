//! Signatures with consistent hashes, from a signer that breaks at most one rule.
#![no_main]

use mqom::{Params, SecretKey};
use mqom_fuzz::signer::{Part, Signer};
use tf_core::{Gf128, Prg};

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    let (params, rule) = (Params::ALL[mqom_fuzz::set(input)], input.byte() % 9);
    let (place, error) = (input.below(1 << 24), Gf128::from_bytes(input.array()));
    let (e, rest, harmless) = (place % params.tau, place / params.tau, error == Gf128::ZERO);
    let key = SecretKey::new(params, input.array(), input.array());
    let (salt, mut roots) = (Gf128::from_bytes(input.array()), vec![0; 16 * params.tau]);
    Prg::new([input.byte(); 32]).fill(&mut roots);
    let roots =
        input.edit(&roots).into_iter().chain(std::iter::repeat(0)).take(roots.len()).collect::<Vec<_>>();
    let mut signer =
        Signer::honest(&key, roots.as_chunks().0.iter().map(|&root| Gf128::from_bytes(root)).collect(), salt);
    // What the verdict must be. An error that the point zero multiplies passes, and so does a wrong
    // commitment of a hidden leaf.
    let expected = match rule {
        0 => Some(true),
        1 => (signer.first_counter = (place as u32) << 7, Some(true)).1,
        2 => (signer.zero_bits = Some(place as u32 % (params.grinding - 1)), Some(false)).1,
        3 => (signer.key.y[place % 32] ^= 1 << (place / 32 % 8), Some(false)).1,
        4 => (signer.x[place % 32] ^= 1 << (place / 32 % 8), Some(false)).1,
        5 => (signer.error = Some((e, Part::Correction, error)), harmless.then_some(true)).1,
        6 => (signer.error = Some((e, Part::Answer(rest % 2), error)), harmless.then_some(true)).1,
        7 => (signer.error = Some((e, Part::Level(rest % params.depth), error)), Some(harmless)).1,
        _ => {
            (signer.error = Some((e, Part::Leaf(rest % params.leaves()), error)), harmless.then_some(true)).1
        }
    };
    // Grinding for a leaf takes 2^16 counters.
    if rule >= 5 && params.depth == 8 && input.byte() == 1 {
        signer.hide = Some((e, if rule == 8 { rest % params.leaves() } else { 0 }));
    }
    let expected = if rule == 8 && signer.hide.is_some() { Some(true) } else { expected };
    let message = input.edit(b"");
    let accepted = mqom_fuzz::verify(&signer.key, &message, &signer.sign(&message));
    assert_eq!(accepted, expected.unwrap_or(accepted));
});
