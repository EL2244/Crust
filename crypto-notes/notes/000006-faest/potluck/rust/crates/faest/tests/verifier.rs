//! What the verifier accepts and rejects.

use faest::challenge::{Chall3, LastHash};
use faest::signature::Signature;
use faest::{Coins, EM_128F, Params, PublicKey, Scheme, SecretKey, Variant, hash, tree};
use tf_core::{Gf128, Prg};

const MESSAGE: &[u8] = b"message";

fn key(scheme: Scheme) -> SecretKey {
    SecretKey::new(scheme, [0x42; 16], [7; 16]).unwrap()
}

fn below(prg: &mut Prg, bound: usize) -> usize {
    usize::from_le_bytes(prg.bytes()) % bound
}

#[test]
fn signatures_are_bound_to_message_key_and_scheme() {
    for scheme in Scheme::all() {
        let key = key(scheme);
        let (public, signature) = (*key.public_key(), key.sign(MESSAGE));
        assert!(!public.verify(b"massage", &signature));
        assert!(!PublicKey { x: [8; 16], ..public }.verify(MESSAGE, &signature));
        assert!(!PublicKey { y: [8; 16], ..public }.verify(MESSAGE, &signature));
        for other in Scheme::all() {
            assert_eq!(
                PublicKey::from_bytes(other, &public.to_bytes()).verify(MESSAGE, &signature),
                other == scheme
            );
        }
    }
}

#[test]
fn sizes_match_the_specification() {
    for (params, bytes) in Params::ALL.into_iter().zip([4170, 5170, 3466, 4066]) {
        for variant in Variant::ALL {
            assert_eq!(key(Scheme { params: *params, variant }).sign(MESSAGE).len(), bytes);
        }
    }
}

#[test]
fn a_change_to_any_byte_is_rejected() {
    for variant in Variant::ALL {
        let key = key(Scheme { params: EM_128F, variant });
        let signature = key.sign(MESSAGE);
        for position in 0..signature.len() {
            let mut changed = signature.clone();
            changed[position] ^= 1 << (position % 7);
            assert!(!key.public_key().verify(MESSAGE, &changed), "{variant:?}, byte {position}");
        }
    }
}

/// The parser must never panic, and whatever it accepts must be the only encoding of its fields.
/// Set `FUZZ_ITERATIONS` for a longer run.
#[test]
fn mutated_signatures_parse_canonically_or_not_at_all() {
    let iterations = std::env::var("FUZZ_ITERATIONS").map_or(5000, |count| count.parse().unwrap());
    let prg = &mut Prg::new([1; 32]);
    for scheme in Scheme::all() {
        let key = key(scheme);
        let (public, signature) = (key.public_key(), key.sign_with(MESSAGE, &prg.bytes()));
        let (mu, mut parsed) = (public.mu(MESSAGE), 0);
        assert!((0..signature.len()).all(|length| !public.verify(MESSAGE, &signature[..length])));
        for _ in 0..iterations {
            let mut bytes = signature.clone();
            for _ in 0..=below(prg, 3) {
                let start = below(prg, bytes.len() + 1);
                let end = bytes.len().min(start + (1 << below(prg, 13)));
                match below(prg, 6) {
                    0 => prg.fill(&mut bytes[start..end]),
                    1 => bytes[start..end].fill(0),
                    2 => bytes[start..end].fill(0xff),
                    3 => drop(bytes.drain(start..end)),
                    4 => bytes.extend_from_within(start..end),
                    _ => bytes[start..].iter_mut().take(1).for_each(|byte| *byte ^= 1 << below(prg, 8)),
                }
            }
            if let Some(fields) = Signature::parse(public, &mu, &bytes) {
                assert_eq!(fields.to_bytes(public, &mu), bytes);
                parsed += 1;
                if parsed % 50 == 0 {
                    assert_eq!(public.verify(MESSAGE, &bytes), bytes == signature);
                }
            }
        }
        assert!(parsed > iterations / 10);
    }
}

#[test]
fn revealed_nodes_match_figure_5_4() {
    let mut prg = Prg::new([2; 32]);
    for params in Params::ALL {
        // Sparse challenges hide neighbouring leaves, whose paths merge early.
        let random = (0..300).map(|i| (0..=i % 6).fold(u128::MAX, |bits, _| bits & prg.gf128().to_u128()));
        for bits in random.chain([0]).flat_map(|bits| [bits, !bits]) {
            let chall3 = Chall3::from_bytes(params, (bits >> params.w_grind()).to_le_bytes()).unwrap();
            let (mut hidden, mut revealed) = (vec![false; params.nodes()], Vec::new());
            (0..params.tau()).for_each(|i| hidden[params.leaf_node(i, chall3.hidden_leaf(i))] = true);
            for node in (0..params.leaves() - 1).rev() {
                let (left, right) = (hidden[2 * node + 1], hidden[2 * node + 2]);
                hidden[node] = left || right;
                revealed.extend((left != right).then_some(2 * node + 1 + usize::from(left)));
            }
            assert_eq!(chall3.revealed_nodes(), revealed);
        }
    }
}

#[test]
fn grinding_finds_the_first_counter() {
    let last = LastHash::new(Variant::Prime, &[1; 56], &[Gf128::ONE; 7], &[2; 32]);
    let admissible =
        |ctr| Some((ctr, Chall3::from_bytes(&EM_128F, last.output(ctr)).filter(|chall3| chall3.fits())?));
    assert_eq!(last.grind(&EM_128F), (0..).find_map(admissible));
    for ctr in [0, 7, 8] {
        assert_eq!(last.search(|output| (output == last.output(ctr)).then_some(())), Some((ctr, ())));
    }
}

#[test]
fn a_secret_with_both_lowest_bits_set_is_no_key() {
    for scheme in Scheme::all() {
        for byte in 0..=255 {
            assert_eq!(SecretKey::new(scheme, [byte; 16], [7; 16]).is_some(), byte % 4 != 3);
        }
    }
}

#[test]
fn counter_and_tweak_wrap_within_their_words() {
    assert_eq!(tree::prg_input(&[0xff; 16], 3, 2), Gf128::new(0x00000002_ffffffff_ffffffff_00000001));
}

#[test]
fn only_the_last_step_of_faest_prime_depends_on_the_message() {
    let key = key(Scheme { params: EM_128F, variant: Variant::Prime });
    let public = key.public_key();
    let [first, second] = [[1; 32], [2; 32]].map(|mu: hash::Digest| {
        let bytes = key.sign_with_coins(&mu, Coins { root: Gf128::ONE, iv_pre: [3; 16] });
        Signature::parse(public, &mu, &bytes).unwrap()
    });
    assert_ne!(first.chall3, second.chall3);
    assert_eq!(
        Signature { opening: first.opening.clone(), chall3: first.chall3, ctr: first.ctr, ..second },
        first
    );
}

#[test]
fn derived_parameters_match_the_specification() {
    let derived = Params::ALL.map(|params| (params.leaves(), params.nodes(), params.constraints()));
    assert_eq!(derived, [(2304, 4607, 721), (2304, 4607, 1121), (22528, 45055, 721), (22528, 45055, 1121)]);
    assert_eq!(Scheme::all().count(), 8);
    assert!(Scheme::all().all(|scheme| Scheme::from_id(scheme.id()) == Some(scheme)));
    assert!(Scheme::all().all(|scheme| scheme.id()[1] == scheme.params.id()));
    assert_eq!(Scheme::from_id([2, 1]), None);
}

#[test]
fn the_verifier_holds_zero_for_hidden_seeds() {
    for params in Params::ALL {
        let (chall3, iv) = (Chall3::from_bytes(params, [0; 16]).unwrap(), [1; 16]);
        let opening = tree::Tree::expand(params, Gf128::ONE, &iv).open(chall3);
        let seeds = &tree::Tree::reconstruct(params, &opening, chall3, &iv).seeds;
        assert_eq!(seeds.iter().filter(|&&seed| seed == Gf128::ZERO).count(), params.tau());
    }
}
