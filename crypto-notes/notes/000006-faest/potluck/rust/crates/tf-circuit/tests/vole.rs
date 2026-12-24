//! VOLECommit in the box against the single signer's.

use faest::hash::Iv;
use faest::{EM_128F, FAEST_128F, Params, vole};
use tf_circuit::owf::Encryption;
use tf_circuit::rounds::RoundPrice;
use tf_circuit::vole::vole_commit;
use tf_core::Prg;
use tf_mpc::clear::Clear;
use tf_mpc::{Abb, Field, Security, Shared};
use tf_rep3::Rep3;

fn assert_matches_single_signer(abb: &mut dyn Abb, params: &Params, price: RoundPrice, ivs: &[Iv]) {
    let (key, x) = (abb.random(1, 128).unwrap(), [7; 16]);
    let mut encryption = Encryption::new(abb, params, &key, &x);
    let outputs = vole_commit(abb, params, price, ivs, &mut encryption).unwrap();
    let witness = encryption.witness(abb).unwrap();
    assert_eq!(outputs.len(), ivs.len());
    let mut value = |shared: &Shared| abb.open(&[shared]).unwrap().remove(0);
    let key = value(&key).to_elements()[0].to_bytes();
    assert_eq!(value(&witness), faest::owf::extend_witness(params, &key, &x));
    let mut roots = Vec::new();
    for (output, iv) in outputs.iter().zip(ivs) {
        let nodes = value(&output.nodes).to_elements();
        assert!(!roots.contains(&nodes[0]));
        roots.push(nodes[0]);
        let expected = vole::commit(params, nodes[0], &vole::derive_u_hi(params, nodes[0], iv), iv);
        assert!(nodes == expected.tree.nodes);
        assert!(value(&output.leaf_commitments).to_bytes() == expected.tree.leaf_commitments);
        assert_eq!(value(&output.c), expected.c);
        assert_eq!(value(&output.u), expected.correlation.u);
        assert_eq!(value(&output.v).to_elements(), expected.correlation.v);
        assert_eq!(value(&output.u_bar).to_elements(), expected.correlation.u_bar);
        assert_eq!(value(&output.c_mult), expected.c_mult);
        assert_eq!(value(&output.v_bar).to_elements(), expected.correlation.v_bar);
    }
}

#[test]
fn every_set() {
    let mut coins = Prg::new([1; 32]);
    for params in Params::ALL {
        assert_matches_single_signer(
            &mut Clear::alone([params.id(); 32]),
            params,
            RoundPrice::ZERO,
            &[coins.bytes()],
        );
    }
}

#[test]
fn batches_in_which_counters_and_tweaks_carry() {
    let ivs = [Prg::new([2; 32]).bytes(), [0xff; 16], [0xfc; 16]];
    for params in Params::ALL {
        assert_matches_single_signer(&mut Clear::alone([params.id(); 32]), params, RoundPrice::LOW, &ivs);
    }
}

/// Unlike a box with one plane, this notices a constant that is added to every share.
#[test]
fn on_real_shares() {
    tf_net::memory::run(3, |net| {
        let mut abb = Rep3::new(net, Security::SemiHonest).unwrap();
        for params in [&EM_128F, &FAEST_128F] {
            // The second price covers only the roots.
            for price in
                [RoundPrice::ZERO, RoundPrice(60), RoundPrice::LOW, RoundPrice::HIGH, RoundPrice::MAX]
            {
                assert_matches_single_signer(&mut abb, params, price, &[[0x5a; 16], [0xfd; 16]]);
            }
        }
    });
}

/// With `--nocapture` this prints the S-box counts in the table of `docs/protocols/vole-commit.md`.
#[test]
fn sbox_counts() {
    let sboxes = |params| {
        let mut abb = Clear::alone([0; 32]);
        let mut encryption = Encryption::new(&abb, &EM_128F, &Shared::zero(1, 1, 128), &[0; 16]);
        vole_commit(&mut abb, params, RoundPrice::ZERO, &[[0x11; 16]], &mut encryption).unwrap();
        // The encryption has 160.
        abb.products[&(Field::Gf16, 2)] - 160
    };
    assert_eq!(sboxes(&EM_128F), 2304 * 1134 + 2303 * 333 + 132);
    for params in Params::ALL {
        println!("{}: {}", params.name(), sboxes(params));
    }
}
