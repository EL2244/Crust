//! Signer sets in which a party's place differs from its number: 5 of 7 signs on two pools in turn, and the pads and
//! the channel's keys are those of the specification.
#[allow(dead_code)]
mod common;
use common::glaze_run;
use glaze::dealer::{Member, assemble};
use glaze::draw::Draw;
use glaze::params::P;
use glaze::session::{Coin, Coins, Group, Key, Signer};
use glaze_engine::pads;
use glaze_engine::{Pool, Request};
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::session::Step;
use rime_wider::big;
use std::sync::Arc;

fn pair(i: usize, j: usize) -> [u8; 32] {
    Draw::new("glaze/test-pairs", &[&[i.min(j) as u8], &[i.max(j) as u8]]).key()
}

/// The keys of one signer set under a key of 5 of 7.
fn keys(set: &[usize]) -> (Arc<Group>, Vec<Key>) {
    let row = glaze::params::row(5, 7).expect("a row");
    let (alpha, noise) = glaze_run::budget(5, 7).expect("a budget");
    let square = |w: i64| ((w * w) as u64, 1_000_000u64);
    let spec = big::Spec {
        set: 65,
        t: 5,
        n: 7,
        rho2: row.widths.map(square),
        alpha: (alpha, 1000),
        noise: noise.iter().map(|&v| (v, 1000)).collect(),
        recentre: None,
    };
    let mask: u64 = set.iter().map(|&i| 1u64 << i).sum();
    let asked: Vec<(u16, u64)> = set.iter().map(|&i| (i as u16 + 1, mask)).collect();
    let dealt = big::deal(&spec, &[3; 64], &asked).expect("a deal");
    let public = glaze::fips::Public::from_parts(row.format, dealt.rho, &dealt.t1, &dealt.t0);
    let member = |&id: &usize| {
        let (_, _, share, rest, scale) = dealt.rests.iter().find(|r| r.0 == id as u16 + 1).expect("a rest");
        let pairs = (0..7).map(|j| pair(id, j)).collect();
        Member { id, share: share.clone(), rest: rest.clone(), scale: *scale, pairs }
    };
    let members = set.iter().map(member).collect();
    assemble(row, glaze_proof::Params::level192(), public, None, members).expect("the rests pass")
}

/// The engine's session on the keys that the signers lend.
fn session(request: &Request, signers: &[Signer], fresh: u8) -> ([u8; 32], Vec<Coins>) {
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("within the caps");
    let (mut coordinator, task) = Pool::<Plain>::coordinator(request).expect("a task");
    let start = |&i: &usize| Pool::<Plain>::party(&crs, signers[i].key(), request, &task, &[fresh; 64]);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        request.set().iter().map(|i| start(i).expect("a start")).unzip();
    let mut made = Vec::new();
    loop {
        for (place, message) in messages.iter().enumerate() {
            coordinator.take(place, message).expect("a message");
        }
        let turn = coordinator.close(&crs).expect("a round");
        for place in 0..parties.len() {
            match parties[place].round(&crs, &turn.replies.to(place)).expect("a step") {
                Step::Send(message) => messages[place] = message,
                Step::Done(coins) => made.push(coins),
                _ => panic!("out of turn"),
            }
        }
        if let Some(id) = turn.done {
            return (id, made);
        }
    }
}

#[test]
fn five_of_seven_signs_on_two_pools_of_a_set_with_gaps() {
    let set = [1, 2, 4, 5, 6];
    let (group, own) = keys(&set);
    let (_, mut other) = keys(&[0, 1, 2, 3, 4]);
    let mut signers: Vec<Signer> = own.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    signers.insert(0, Signer::new(group.clone(), other.remove(0)));
    signers.insert(3, Signer::new(group.clone(), other.remove(2)));
    let (seeds, mut meter, blocks) = (Seeds::Fixed("glaze-engine/gaps"), Meter::new(7), 8);
    let request = Request::new(&group, &set, blocks);
    for pool in 0..2 {
        let (id, made) = session(&request, &signers, pool as u8);
        for (place, coins) in made.into_iter().enumerate() {
            signers[set[place]].take_coins(coins);
        }
        meter.begin(Phase::Offline);
        let pre =
            glaze_run::pool_rounds(&mut meter, &mut signers, &set, id, blocks, seeds, pool).expect("ready");
        let sig = glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"m", seeds, pool)
            .expect("signed");
        harness::stock::assert_verifies(&group.public().pk, &[], b"m", &sig);
    }
}

#[test]
fn pads_and_channel_keys_follow_the_specification() {
    let (set, pool, sid) = ([1usize, 3, 6], [5u8; 32], [6u8; 64]);
    let zero = || Coin { e: Fp::ZERO, mu: [Fp::ZERO; 4], key: [Fp::ZERO; 3], macs: [[Fp::ZERO; 3]; 5] };
    for (own, &me) in set.iter().enumerate() {
        let pairs: Vec<[u8; 32]> = (0..7).map(|j| pair(me, j)).collect();
        let by_place = pads::by_place(&pairs, &set, own);
        assert_eq!(by_place[32 * own..32 * own + 32], [0; 32]);
        let mut coins = vec![zero(), zero()];
        pads::pad(&mut coins, &by_place, own, &set, &pool, &sid);
        let mut want = [[Fp::ZERO; 23]; 2];
        for &other in set.iter().filter(|&&m| m != me) {
            let (low, high) = ((me.min(other) as u16).to_le_bytes(), (me.max(other) as u16).to_le_bytes());
            let mut d = Draw::new("glaze/pads", &[&pairs[other], &pool, &sid, &low, &high]);
            for value in want.as_flattened_mut() {
                let y = Fp::new(d.below(P));
                *value += if other > me { y } else { -y };
            }
        }
        for (c, want) in coins.iter().zip(want) {
            assert!([&[c.e][..], &c.mu, &c.key, c.macs.as_flattened()].concat() == want);
        }
        let channel = pads::engine_keys(&by_place, own);
        for (place, &other) in set.iter().enumerate() {
            let key = Draw::new("glaze/engine-pair", &[&pairs[other]]).key();
            assert_eq!(channel[32 * place..32 * place + 32], if other == me { [0; 32] } else { key });
        }
    }
}

/// The expansion of the reference string counts at the members of the set, and not at the coordinator.
#[test]
fn the_expansion_counts_at_the_members_alone() {
    let (set, mut meter) = ([0, 2, 3, 5, 6], Meter::new(7));
    meter.begin(Phase::Offline);
    common::expanded(&mut meter, &Request::new(&keys(&set).0, &set, 1)).expect("within the caps");
    let x = meter.of(Phase::Offline);
    assert!((0..7).all(|i| (x.cpu[i] > 0.0) == set.contains(&i)) && x.coordinator_cpu == 0.0);
}
