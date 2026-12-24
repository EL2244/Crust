//! Asks a stock signer for signatures on random messages until t0 is pinned, then compares with the secret key.
use aws_lc_rs::encoding::AsRawBytes;
use aws_lc_rs::signature::{KeyPair, ML_DSA_65_SIGNING, PqdsaKeyPair};
use mldsa::{PublicKey, Set};
use rayon::prelude::*;
use t0_recovery::{B, K, N, Opened, Search, Verdict, open};

fn main() {
    let key = PqdsaKeyPair::generate(&ML_DSA_65_SIGNING).unwrap();
    let public = PublicKey::expand(Set::MlDsa65, key.public_key().as_ref()).unwrap();
    let mut searches: Vec<Search> = (0..K).map(|_| Search::new(B)).collect();
    let mut seen = 0;
    let t0: Vec<Box<[i32; N]>> = loop {
        let step = if seen == 0 { 256 } else { seen.min(16384) };
        let opened: Vec<Opened> = (0..step)
            .into_par_iter()
            .map(|_| {
                let (message, mut sig) = (harness::seed::fresh::<64>(), [0; 3309]);
                key.sign(&message, &mut sig).unwrap();
                open(&public, &message, &sig).filter(|o| o.valid).unwrap()
            })
            .collect();
        seen += step;
        let pinned: Vec<Box<[i32; N]>> = searches
            .par_iter_mut()
            .enumerate()
            .filter_map(|(i, search)| {
                opened.iter().for_each(|o| search.add(&o.c, &o.u[i]));
                search.refine();
                if let Verdict::Pinned(x) = search.verdict() { Some(x) } else { None }
            })
            .collect();
        println!("{seen} signatures: {} of {K} polynomials pinned", pinned.len());
        if pinned.len() == K {
            break pinned;
        }
        assert!(seen < 1 << 20, "the search has not pinned t0 after {seen} signatures");
    };
    let parts = mldsa::encode::sk_decode(Set::MlDsa65, key.private_key().as_raw_bytes().unwrap().as_ref());
    for i in 0..K {
        assert_eq!(*t0[i], mldsa::ring::centred(&parts.t0[i]));
    }
    println!("t0 equals that of the secret key");
}
