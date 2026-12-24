//! Signatures of Nunatak can be told from those of one signer. (T3) keeps z plus the masks within 523,564, so only the
//! masks carry a value of z beyond it. Batches are ideal here, and E1 follows the steps of section 6.
use attacks_nunatak::bounds::sum;
use attacks_nunatak::group::generated;
use attacks_nunatak::insider::Insider;
use attacks_nunatak::ring::{SET, centred};
use attacks_nunatak::{ideal, report};
use harness::seed::{Seeds, fixed};
use harness::stock;
use mldsa::encode::sig_decode;
use rayon::prelude::*;

/// The signatures whose largest value of z lies beyond 523,564, and the values within 256 of the bound 524,092.
fn near_the_bound(signatures: &[Vec<u8>]) -> String {
    let sizes = |sig: &Vec<u8>| {
        let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(sig_decode(SET, sig, &mut z, &mut h));
        centred(z.as_flattened()).into_iter().map(i32::abs)
    };
    let beyond = signatures.iter().filter(|sig| sizes(sig).max().unwrap() > 523_564).count();
    let near = signatures.iter().flat_map(sizes).filter(|&x| x >= 524_092 - 256).count();
    format!("{beyond} beyond, {near} near")
}

#[test]
fn values_of_z_near_the_bound() {
    let shares = generated(Seeds::Fixed("attacks-nunatak/told"));
    let parties = [0, 1, 2].map(|i| Insider::new(&shares[i]));
    let batch = |b: u64| {
        let mut signed = Vec::new();
        ideal::run(
            &parties,
            fixed("attacks-nunatak/told/sid", b),
            64,
            |_, _, _| true,
            |a, at, r, message| {
                let z = a.response(&sum(&at.psi[0], &at.psi[1], &r.psi), r).unwrap();
                let sig = a.signature(at, &z).unwrap();
                assert!(stock::verifies(&parties[0].pk, b"", message, &sig));
                signed.push(sig);
            },
        );
        signed
    };
    let ours: Vec<Vec<u8>> = (0..120).into_par_iter().flat_map(batch).collect();
    let signer = stock::Signer::from_seed(stock::Set::MlDsa65, &fixed("attacks-nunatak/told/stock", 0));
    let theirs: Vec<Vec<u8>> = (0..1000u16).map(|i| signer.sign(b"", &i.to_le_bytes())).collect();
    let outcome =
        format!("Nunatak {}; one signer {}", near_the_bound(&ours[..1000]), near_the_bound(&theirs));
    report("1,000 signatures", &outcome, "Nunatak 149 beyond, 11 near; one signer 713 beyond, 622 near");
}
