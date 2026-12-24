//! The response tags. A corrupt signer moves its piece of psi' into the range that passes, on attempts whose true
//! values fail the test, and sends the tag of its true values.
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::{Challenged, Insider, in_range, window};
use attacks_nunatak::ring::{SET, matrix_times, minus, plus, polys, times};
use attacks_nunatak::{report, turns};
use harness::seed::{Seeds, fixed};
use mldsa::encode::sig_decode;
use mldsa::ring::signed_norm;
use mldsa::round::low_bits;
use mldsa::sample::challenge;
use nunatak::Abort;
use nunatak::engine::Plan;
use nunatak::params::{BETA, GAMMA2, Q, T1_END, T1_LOW};

fn plan(count: usize) -> Plan {
    Plan { roles: ROLES, fresh: count, old: Vec::new(), attempts: (0..count).collect() }
}

/// Whether FIPS 204's signer refuses the nonce of this signature, by its bound on the low bits of w - c s2.
fn refused_by_the_standard(public: &Insider, sig: &[u8]) -> bool {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(SET, sig, &mut z, &mut h));
    let r = minus(&matrix_times(&public.public.a, z.as_flattened()), &times(&challenge(SET, sig), &public.t));
    polys(&r).iter().any(|p| signed_norm(&low_bits(SET, p)) >= GAMMA2 - BETA)
}

#[derive(Default)]
struct Tally {
    moved: usize,
    refused: usize,
    released: usize,
    verified: usize,
    standard: usize,
}

impl Tally {
    fn signed(&mut self, public: &Insider, message: &[u8], sig: Option<Vec<u8>>) {
        self.released += usize::from(sig.is_some());
        if let Some(sig) = sig.filter(|sig| harness::stock::verifies(&public.pk, b"", message, sig)) {
            self.verified += 1;
            self.standard += usize::from(refused_by_the_standard(public, &sig));
        }
    }

    fn line(&self) -> String {
        let Tally { moved, refused, released, verified, standard } = self;
        format!(
            "moved {moved}, refused at the tag {refused}, rejected attempts finished {released}, signatures that \
             verify {verified}, on a nonce that FIPS 204 refuses {standard}"
        )
    }
}

/// E1 reads the sum psi' up to 127 in message 2, and moves each place outside the window of (T1) to the middle.
#[test]
fn a_corrupt_first_signer_moves_its_piece() {
    let seeds = Seeds::Fixed("attacks-nunatak/tags/first");
    let shares = generated(seeds);
    let (mut e1, mut e2, dealer) =
        (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
    let b = e1.batch_as_first(&mut e2, &dealer, &plan(32), &[1; 32]).unwrap();
    let mut tally = Tally::default();
    for t in 0..32 {
        let message = format!("approved {t}").into_bytes();
        let mut approval = e2.party.approve(ROLES, b"", &message).unwrap();
        let mut a = turns::start(&e1, &mut e2, &mut approval, &b, t, &message).unwrap();
        let outside = |x: u32| x + 127 < T1_LOW || (T1_END..Q - 127).contains(&x);
        let edge = |x: u32| x < T1_LOW || x + 127 >= T1_END;
        let shift: Vec<u32> = a.low.iter().map(|&x| if edge(x) { Q / 2 } else { 0 }).collect();
        if !a.low.iter().any(|&x| outside(x)) || !a.early(&shift) {
            a.close(&mut e2, &mut approval).unwrap();
            continue;
        }
        tally.moved += 1;
        let (psi, psi2, tag) = (a.at.psi[0].clone(), plus(&a.at.psi2[0], &shift), a.at.tag);
        let ended = a.open(&mut e2, &mut approval, &psi, &psi2, &tag);
        tally.refused += usize::from(matches!(ended, Err(Abort::Tag)));
        if let Ok(Some(r)) = ended {
            let sum = plus(&plus(&a.at.psi2[0], &a.at.psi2[1]), &r.psi2);
            assert!(!window(&sum, &sum, &a.at.w1, &a.at.ct0), "the true values fail");
            let z = a.attempt.response(&plus(&plus(&psi, &a.at.psi[1]), &r.psi), &r);
            tally.signed(&e1, &message, z.and_then(|z| a.attempt.signature(&a.at, &z)));
        }
    }
    report("corrupt E1", &tally.line(), &Tally { moved: 24, refused: 24, ..Tally::default() }.line());
}

/// E2 lacks psi'_A when it answers, so it moves all of psi'_B by a random vector, and E1 opens where the moved sum
/// passes. E2 then releases the attempts whose true sum psi' fails while psi passes, and rejects the others.
#[test]
fn a_corrupt_second_signer_moves_its_piece() {
    let seeds = Seeds::Fixed("attacks-nunatak/tags/second");
    let shares = generated(seeds);
    let (mut e1, mut e2, dealer) =
        (Host::start(&shares[0], seeds), Insider::new(&shares[1]), Host::start(&shares[2], seeds));
    let batches = [e2.batch_as_second(&mut e1, &dealer, &plan(64), &[2; 32]).unwrap()];
    let shift: Vec<u32> =
        (0..1536).map(|i| u32::from_le_bytes(fixed("attacks-nunatak/tags/shift", i)) % Q).collect();
    let moved = |at: &Challenged| plus(&at.psi2[0], &shift);
    let mut tally = Tally::default();
    for call in 0..64 {
        let message = format!("approved {call}").into_bytes();
        let end = |o: &mut turns::Opened| {
            let sum = plus(&plus(&o.at.psi2[0], &o.at.psi2[1]), &o.psi2);
            let psi = plus(&plus(&o.at.psi[0], &o.at.psi[1]), &o.psi);
            if window(&sum, &sum, &o.at.w1, &o.at.ct0) || !in_range(&psi) {
                return o.attempt.reject();
            }
            tally.moved += 1;
            o.attempt.release(&o.at.psi[0], &moved(&o.at), &o.at.tag)
        };
        let ended = turns::serve(&e2, &batches, &mut e1, &message, moved, end);
        tally.refused += usize::from(ended == Err(Abort::Tag));
        if let Ok(Some(sig)) = ended {
            tally.signed(&e2, &message, Some(sig));
        }
    }
    report("corrupt E2", &tally.line(), &Tally { moved: 10, refused: 10, ..Tally::default() }.line());
}
