//! Whole signatures, each checked by the stock verifiers.
#[allow(dead_code)]
mod common;
use common::run::{self, Counts};
use glaze_joined::pool;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::engine::{Lattice, Plain};

/// Signatures on one dealt pool with true coins, at a row as it is listed.
fn sign_at(number: u8, blocks: usize) -> (Meter, Counts, u64) {
    let (group, keys) = common::keys::quick(number, 3, 4);
    let (ready, public) = pool::dealt(&group, &keys, blocks, &[number; 32], &|_| {}).expect("a pool");
    let mut signers = run::signers(&group, keys, ready);
    let (mut meter, mut counts, mut next, mut made) = (Meter::new(signers.len()), Counts::default(), 0, 0);
    while next < blocks {
        let (m, seeds) = (format!("message {made}").into_bytes(), Seeds::Fixed("glaze-joined/session"));
        match run::sign(&mut meter, &group, &mut signers, &public, &mut next, &m, seeds, &mut counts) {
            Ok(sig) => {
                meter.signed_stock(&group.public.pk, &[], &m, &sig);
                harness::stock::assert_refused(&group.public.pk, &[], b"another", &sig);
                made += 1;
            }
            Err(run::Fail::Exhausted) => {}
            Err(why) => panic!("{why:?}"),
        }
    }
    (meter, counts, made)
}

#[test]
fn five_of_five_signs_and_the_bytes_are_those_of_the_specification() {
    let (meter, c, made) = sign_at(run::SMALL, 8);
    assert!(made >= 2, "{made}");
    let row = glaze_joined::rows::row(run::SMALL).expect("a row").core;
    let (k, d) = (row.per_block as u64, glaze_joined::blocks::depth(row.per_block) as u64);
    let all = |f: &dyn Fn(Phase) -> u64| f(Phase::Offline) + f(Phase::Online);
    let sent = all(&|p| meter.of(p).sent.iter().sum());
    let received = all(&|p| meter.of(p).received.iter().sum());
    assert_eq!(
        sent,
        5 * c.blocks * (96 + 2816 * k + (11 * k).div_ceil(2)) + c.proof_bytes + 5 * c.calls * 4480
    );
    let call = 14 + 2816 + 64 * d + 160 + 28 + 12 + 110;
    let proofs = 4 * (c.proof_bytes - 20 * c.proofs);
    assert_eq!(received, 5 * c.blocks * (100 + 64 * k) + 5 * c.calls * call + proofs);
}

#[test]
fn seven_of_ten_signs_in_both_formats() {
    for number in [201, 211, 223] {
        assert!(sign_at(number, 5).2 >= 1, "{number}");
    }
}

/// Whether a key signs at this row on coins that pass, under blocks of two attempts, with u_0 moved by this much at
/// the coordinator.
fn signs(key: &common::keys::Listed, number: u8, moved: i64) -> bool {
    let (file, seeds) = (common::keys::REDUCED, Seeds::Fixed("glaze-joined/recentred"));
    let mut group = key.group(number, file, key.assumed(number, file)).expect("a group");
    group.row.core.per_block = 2;
    group.centre.as_mut().expect("a recentred key").iter_mut().for_each(|p| p[0] += moved);
    let keys = key.keys(number);
    run::short(&mut Meter::new(keys.len()), &group.into(), keys, seeds).is_ok()
}

#[test]
fn recentred_keys_sign_with_t_and_with_more_signers() {
    let key = common::keys::Listed::passing(&[202, 204], 8, 4).under_reduced();
    assert!(signs(&key, 202, 0) && signs(&key, 204, 0) && !signs(&key, 202, 1));
    // ML-DSA-65, on a row with the comb of 64 points.
    assert!(signs(&common::keys::Listed::passing(&[212], 8, 4).under_reduced(), 212, 0));
}

#[test]
fn the_engines_coins_sign() {
    let (group, keys) = common::keys::quick(run::SMALL, 4, 1);
    run::whole::<Plain>(&mut Meter::new(5), &group, keys, 3, Seeds::Fixed("glaze-joined/plain"))
        .expect("signed");
    let (group, keys) = common::keys::quick(run::SMALL, 4, 1);
    run::whole::<Lattice>(&mut Meter::new(5), &group, keys, 3, Seeds::Fixed("glaze-joined/ring"))
        .expect("signed");
}

#[test]
fn equal_fresh_bytes_give_other_nonces_in_other_blocks_and_at_other_signers() {
    let mut d = run::Desk::new(5, 2, 2, "fresh");
    let (first, second) = (d.commit(0), d.commit(1));
    let (group, pool, mut all) = (d.group.clone(), d.pool.clone(), Vec::new());
    for (b, committed) in [&first, &second].into_iter().enumerate() {
        let block = glaze_joined::coordinator::Block::new(&group, &pool, b, committed).expect("sums");
        all.extend(d.all(|s| run::reveal(s, &block.reveal_request(), b"m")).expect("seeds"));
    }
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 10);
    // Control: the same pool, block and bytes give the same reply, and other bytes another.
    let mut again = run::Desk::new(5, 2, 2, "fresh");
    assert_eq!(again.commit(0), first);
    let request = glaze_joined::coordinator::commit_request(&again.pool, 1);
    assert_ne!(again.signers[0].commit(&request, &[8; 32]).expect("a reply"), second[0]);
}
