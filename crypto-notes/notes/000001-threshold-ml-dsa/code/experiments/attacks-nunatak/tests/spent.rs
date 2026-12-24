//! A spent nonce. A corrupt signer has the honest one send its response twice on one nonce, in two prepared
//! attempts with masks of their own. The difference of the two is 8 (c - c') times the piece of s1 that it lacks.
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::{Batch, Insider};
use attacks_nunatak::ring::{plus, quotient};
use attacks_nunatak::{judge, report, turns};
use harness::seed::Seeds;
use mldsa::Poly;
use nunatak::engine::{self, Plan};
use nunatak::{Abort, hash};

/// 32 attempts on one nonce.
fn plan() -> Plan {
    Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0; 32] }
}

/// s1 from the first two responses of the piece that the insider lacks.
fn key(insider: &Insider, responses: &[(Vec<u32>, Poly)]) -> Option<Vec<u32>> {
    let [(psi, c), (psi2, c2), ..] = responses else { return None };
    let held = (0..3).filter(|&j| j != insider.number);
    Some(held.fold(quotient(psi, psi2, 8, c, c2)?, |sum, j| plus(&sum, &insider.s1[j])))
}

/// A corrupt E1 takes attempt t to its end by the steps of section 6, on a message that E2 has approved for it.
fn one(e1: &Insider, e2: &mut Host, b: &Batch, t: usize) -> Result<Option<(Vec<u32>, Poly)>, Abort> {
    let message = format!("approved {t}");
    let mut approval = e2.party.approve(ROLES, b"", message.as_bytes())?;
    let mut a = turns::start(e1, e2, &mut approval, b, t, message.as_bytes())?;
    if !a.early(&[0; 1536]) {
        return a.close(e2, &mut approval).map(|()| None);
    }
    let (psi, psi2, tag) = (a.at.psi[0].clone(), a.at.psi2[0].clone(), a.at.tag);
    Ok(a.open(e2, &mut approval, &psi, &psi2, &tag)?.map(|r| (r.psi, a.at.c)))
}

/// E1 leaves a batch in work at E2 after its first body. E2 then forgets nothing, so only its marks refuse a start.
fn hold_a_batch_open(e1: &Insider, e2: &mut Host, dealer: &Host) {
    let answer = e2.join(ROLES, &engine::begin(&plan(), &[9; 32])).unwrap();
    let rq = engine::request(&e1.public.tr, &plan(), &[9; 32], answer[..32].try_into().unwrap());
    let tag = engine::request_tag(&e1.pair[ROLES.a()], &hash::sid(&rq), true);
    let reply = dealer.party.deal(ROLES, &[&rq, &tag[..], &answer[32..]].concat()).unwrap();
    let (one, two) = reply[4..].split_at(u32::from_le_bytes(reply[..4].try_into().unwrap()) as usize);
    e2.party.exchange(&engine::open_first(&e1.keys(), &rq, Vec::new(), one, two).unwrap().1).unwrap();
}

#[test]
fn a_corrupt_first_signer_takes_two_releases_on_one_nonce() {
    let seeds = Seeds::Fixed("attacks-nunatak/spent/first");
    let shares = generated(seeds);
    let (mut e1, mut e2, dealer) =
        (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
    let batches: Vec<Batch> =
        (0..4).map(|b| e1.batch_as_first(&mut e2, &dealer, &plan(), &[b; 32]).unwrap()).collect();
    hold_a_batch_open(&e1, &mut e2, &dealer);
    let (mut found, mut most, mut refused) = (None, 0, 0);
    for b in &batches {
        let mut releases = Vec::new();
        for t in 0..32 {
            match one(&e1, &mut e2, b, t) {
                Ok(release) => releases.extend(release),
                Err(why) => refused += usize::from(why == Abort::Used),
            }
        }
        (found, most) = (found.or(key(&e1, &releases)), most.max(releases.len()));
    }
    let key = judge::key(&e1.pk, found.as_deref());
    let outcome =
        format!("{key}; most releases on a nonce {most}, attempts refused as used {refused} of 128");
    report("corrupt E1", &outcome, "no key; most releases on a nonce 1, attempts refused as used 118 of 128");
}

/// One call to sign. E2 rejects each opened attempt, so nothing is signed.
#[test]
fn a_corrupt_second_signer_reads_two_messages_3_on_one_nonce() {
    let seeds = Seeds::Fixed("attacks-nunatak/spent/second");
    let shares = generated(seeds);
    let (mut e1, mut e2, dealer) =
        (Host::start(&shares[0], seeds), Insider::new(&shares[1]), Host::start(&shares[2], seeds));
    let batch = [e2.batch_as_second(&mut e1, &dealer, &plan(), &[0; 32]).unwrap()];
    let mut seen = Vec::new();
    let end = |o: &mut turns::Opened| {
        seen.push((o.psi.clone(), o.at.c));
        o.attempt.reject()
    };
    assert_eq!(turns::serve(&e2, &batch, &mut e1, b"approved", |at| at.psi2[0].clone(), end), Ok(None));
    let outcome =
        format!("{}; messages 3 on the nonce {}", judge::key(&e2.pk, key(&e2, &seen).as_deref()), seen.len());
    report("corrupt E2", &outcome, "no key; messages 3 on the nonce 1");
}
