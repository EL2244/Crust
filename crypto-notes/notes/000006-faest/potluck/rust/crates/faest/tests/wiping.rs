//! Keys, trees and correlations leave no secret behind when they are dropped.

#[path = "../../tf-core/tests/support/remains.rs"]
mod remains;

use faest::{EM_128F, Scheme, SecretKey, Variant, vole};
use remains::{assert_wiped, freed};
use tf_core::{BitMatrix, Gf128};

#[test]
fn secrets_are_wiped() {
    let key = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
    let secret = *key.secret();
    assert_wiped(key, &[&secret]);

    let (root, iv) = (Gf128::from_bytes(secret), [1; 16]);
    let vole::Commitment { tree, correlation, .. } =
        vole::commit(&EM_128F, root, &vole::derive_u_hi(&EM_128F, root, &iv), &iv);
    let bytes = |elements: &[Gf128]| BitMatrix::from_elements(elements).to_bytes();
    let [nodes, v, u_bar, v_bar] =
        [&tree.nodes[..], &correlation.v, &correlation.u_bar, &correlation.v_bar].map(bytes);
    let u = correlation.u.to_bytes();
    // The hash spreads the bits of `u` over field elements.
    assert!(freed(|| _ = std::hint::black_box(correlation.hash(&[1; 136]))).iter().all(|&byte| byte == 0));
    // In this parameter set the seeds are copies of the leaves.
    assert_wiped(tree, &[&nodes]);
    assert_wiped(correlation, &[&u, &v, &u_bar, &v_bar]);
}
