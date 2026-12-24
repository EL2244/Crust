//! Because Miri cannot run C, the crate calls stand-ins that stubs.py writes from the header. Miri then checks the
//! signatures, lengths, alignments and borrows of every call, both succeeding and failing ones.
#![cfg(miri)]
#![allow(unused_variables, unused_allocation)]
use fastpq::*;
use std::{collections::BTreeMap, hint::black_box, sync::Mutex};

include!(env!("STUBS"));

static CALLS: Mutex<(BTreeMap<&str, usize>, i32)> = Mutex::new((BTreeMap::new(), 0));
fn called(name: &'static str) -> i32 {
    let mut calls = CALLS.lock().unwrap();
    *calls.0.entry(name).or_default() += 1;
    calls.1
}
fn read(x: &[u8]) {
    black_box(x == x.to_vec());
}
fn write(x: &mut [u8]) {
    read(x);
    x.copy_from_slice(&vec![1; x.len()]);
}
#[repr(align(64))]
struct Aligned;
unsafe fn aligned(p: *const u8) {
    black_box(&*p.cast::<Aligned>());
}
#[no_mangle]
unsafe extern "C" fn fastpq_edge_wipe_portable(p: *mut u8, bytes: usize) {
    aligned(p);
    write(std::slice::from_raw_parts_mut(p, bytes));
    *CALLS.lock().unwrap().0.entry("bytes cleared").or_default() += bytes;
}

macro_rules! kem {
    ($cpu:ident, $want:ident, $($m:ident)*) => {$(
        let (mut ek, mut dk, mut ct, mut key) = ([0; $m::EK], [0; $m::DK], [0; $m::CT], [0; 32]);
        let (mut pe, mut pd) = ($m::PreparedEk::new(), Box::new($m::PreparedDk::new()));
        $m::keygen($cpu, &mut ek, &mut dk, &[0; 64]);
        pd.keygen($cpu, &mut ek, &[0; 64]);
        let results = [
            pd.decaps(&mut key, &ct),
            $m::encaps($cpu, &mut ct, &mut key, &ek, &[0; 32]),
            $m::decaps($cpu, &mut key, &ct, &dk),
            pe.prepare($cpu, &ek),
            Box::new(pe).encaps(&mut ct, &mut key, &[0; 32]),
            pd.prepare($cpu, &dk),
            pd.decaps(&mut key, &ct),
        ];
        assert!(results.iter().all(|r| *r == $want));
    )*};
}

macro_rules! dsa {
    ($cpu:ident, $want:ident, $m:ident, $c:ident, $($d:ident)*) => {$(
        let (mut pk, mut sk, mut sig, mu, rnd) = ([0; $d::PK], [0; $d::SK], [0; $d::SIG], [0; 64], [0; 32]);
        let (mut signer, mut verifier) = (Box::new($d::Signer::new()), $d::Verifier::new());
        let results = [
            $d::keygen($cpu, &mut pk, &mut sk, &rnd),
            $d::sign($cpu, &mut sig, &sk, $m, $c, &rnd),
            $d::sign_mu($cpu, &mut sig, &sk, &mu, &rnd),
            $d::verify($cpu, &pk, &sig, $m, $c),
            $d::verify_mu($cpu, &pk, &sig, &mu),
            signer.prepare($cpu, &sk),
            signer.keygen($cpu, &mut pk, &rnd),
            signer.sign(&mut sig, $m, $c, &rnd),
            signer.sign_mu(&mut sig, &mu, &rnd),
            verifier.prepare($cpu, &pk),
            verifier.verify(&sig, $m, $c),
            Box::new(verifier).verify_mu(&sig, &mu),
        ];
        assert!(results.iter().all(|r| *r == $want));
    )*};
}

#[test]
fn calls() {
    let cpu = Cpu::detect();
    for (status, want, m, c) in [(1, Ok(()), &[1; 300][..], &[2; 3][..]), (1, Ok(()), &[], &[2; 9]), (0, Err(Refused), &[1; 7], &[])] {
        CALLS.lock().unwrap().1 = status;
        kem!(cpu, want, mlkem512 mlkem768 mlkem1024);
        dsa!(cpu, want, m, c, mldsa44 mldsa65 mldsa87);
        assert_eq!(mldsa_mu(cpu, &mut [0; 64], &[0; 64], true, c, m), want);
        sha3::sha3_224(cpu).finish(&mut [0; 28]);
        sha3::sha3_256(cpu).finish(&mut [0; 32]);
        sha3::sha3_384(cpu).finish(&mut [0; 48]);
        sha3::sha3_512(cpu).finish(&mut [0; 64]);
        for mut h in [sha3::shake128(cpu), sha3::shake256(cpu)] {
            h.absorb(m).absorb(c);
            h.finish().squeeze(&mut m.to_vec());
        }
    }
    let count = |name| CALLS.lock().unwrap().0[name];
    assert_eq!(CALLS.lock().unwrap().0.len(), FUNCTIONS + 1);
    assert_eq!(count("bytes cleared"), 3 * (KEYS + 6 * 256));

    // A key that is empty, or was refused, does not reach the C.
    let (mut key, before) = (mlkem512::PreparedEk::default(), count("fastpq_mlkem512_encaps_prepared"));
    for status in [None, Some(1), Some(0)] {
        if let Some(status) = status {
            CALLS.lock().unwrap().1 = status;
            let _ = key.prepare(cpu, &[0; mlkem512::EK]);
        }
        CALLS.lock().unwrap().1 = 1;
        assert_eq!(key.encaps(&mut [0; mlkem512::CT], &mut [0; 32], &[0; 32]).is_ok(), status == Some(1));
    }
    assert_eq!(count("fastpq_mlkem512_encaps_prepared"), before + 1);
    assert_eq!(format!("{:?}", unsafe { Cpu::named(0x305) }.portable()), "Cpu(768)");
}
