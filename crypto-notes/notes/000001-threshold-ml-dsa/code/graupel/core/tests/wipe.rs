//! The fresh bytes and the coin key of a party leave no copy in freed heap or in dead stack when a caller moves the
//! states between rounds, and the transform of a share of y leaves none in dead stack.
#![cfg_attr(not(target_os = "linux"), allow(unused_imports))]
mod common;
#[path = "common/search.rs"]
mod search;

use common::clear::{self, Clear};
use graupel::coordinator;
use graupel::dealer::{Dealt, Secrets, deal_with};
use graupel::engine::{Engine, NONCE, public_vectors};
use graupel::fips::{LEN_L, Q, SET};
use graupel::hash;
use graupel::key::KeyShare;
use graupel::party;
use graupel::sampler::{self, DITHER_Y, round_noisily};
use graupel::session::Task;
use graupel::sharing::Weighted;
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, PRIMES};
use harness::seed::fixed;
use search::{Search, boxed, in_freed_heap, sought};

#[global_allocator]
static SEARCH: Search = Search;

fn key() -> (Dealt, Table<Clear>) {
    let dealt = deal_with(2, 3, &fixed("graupel/wipe key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

/// One batch by parties 1 and 3: a refused request, one session to its end, and one that is given up.
#[inline(never)]
fn batch(dealt: &Dealt, table: &Table<Clear>, shares: [&KeyShare; 2], fresh: &[[u8; 48]]) {
    let (started, task) = coordinator::start(&dealt.group, 1, &[1, 3]).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        (0..2).map(|i| party::start(shares[i], table, &task, &fresh[i]).unwrap()).unzip();
    let (listed, reply) = started.list_commitments(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        boxed(states).into_iter().map(|s| s.open_coin(&reply).unwrap()).unzip();
    let (listed, reply) = listed.list_openers(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        boxed(states).into_iter().map(|s| s.commit_nonces(table, &reply).unwrap()).unzip();
    let (batch, reply) = listed.collect(&replies).unwrap();
    let parties: Vec<_> = boxed(states).into_iter().map(|s| s.finish(&reply).unwrap()).collect();
    let approval = common::approve(&parties[0], b"", b"m");
    let refuse = |p: Box<party::Batch<Clear>>| p.open_w(&[0; 65], &approval).err().unwrap().batch;
    let parties: Vec<_> = boxed(parties).into_iter().map(refuse).collect();
    let (requested, request) = batch.request(&[0, 1], b"", b"m").unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        boxed(parties).into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
    let (picked, reply) = requested.list_openers(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        boxed(states).into_iter().map(|s| s.share_statistic(table, &reply).unwrap()).unzip();
    let (returned, reply) = picked.return_v(&replies).unwrap();
    let (parties, replies): (Vec<_>, Vec<_>) =
        boxed(states).into_iter().map(|s| s.respond(table, &reply).unwrap()).unzip();
    let (batch, _) = returned.finish(&replies).unwrap();
    let request = batch.request(&[2], b"", b"m").unwrap().1;
    let given_up = |p: Box<party::Batch<Clear>>| p.open_w(&request, &approval).unwrap().0.abandon();
    drop(boxed(parties).into_iter().map(given_up).collect::<Vec<_>>());
}

#[test]
fn no_freed_block_holds_the_fresh_bytes_or_the_coin_key() {
    let (dealt, table) = key();
    let fresh = vec![fixed::<48>("fresh", 1), fixed::<48>("fresh", 3)];
    let (encoded, list) = (dealt.shares[0].encode(), sought(&[&fresh[0], dealt.shares[0].coin_key()]));
    let work = || {
        // A share that is read from its bytes and moved out of a box.
        let share = *std::hint::black_box(Box::new(KeyShare::decode(&encoded).unwrap()));
        batch(&dealt, &table, [&share, &dealt.shares[2]], &fresh);
    };
    assert_eq!(in_freed_heap(list, work), 0);
    // The control: a plain copy is found.
    assert_eq!(in_freed_heap(list, || drop(std::hint::black_box(fresh[0].to_vec()))), 1);
}

#[cfg(target_os = "linux")]
#[test]
fn no_dead_stack_holds_the_fresh_bytes_or_the_coin_key() {
    let (dealt, table) = key();
    let fresh = vec![fixed::<48>("fresh", 1), fixed::<48>("fresh", 3)];
    // The party that runs last in each round. The stack is searched once, and step_stack.rs reads it after each step.
    let list = sought(&[&fresh[1], dealt.shares[2].coin_key()]);
    let work = || batch(&dealt, &table, [&dealt.shares[0], &dealt.shares[2]], &fresh);
    assert!(!search::in_dead_stack(list, work));
    assert!(search::in_dead_stack(list, || search::leave(&fresh[1])));
}

#[cfg(target_os = "linux")]
#[test]
fn no_dead_stack_holds_the_transform_of_y() {
    let (dealt, table) = key();
    let (share, fresh) = (&dealt.shares[2], vec![fixed::<48>("fresh", 1), fixed::<48>("fresh", 3)]);
    let (started, task) = coordinator::start(&dealt.group, 1, &[1, 3]).unwrap();
    let start = |i: usize| party::start(&dealt.shares[2 * i], &table, &task, &fresh[i]).unwrap();
    let (listed, commitments) = started.list_commitments(&[start(0).1, start(1).1]).unwrap();
    let open = |i: usize| start(i).0.open_coin(&commitments).unwrap();
    let openers = listed.list_openers(&[open(0).1, open(1).1]).unwrap().1;
    let id: [u8; 64] = open(1).0.commit_nonces(&table, &openers).unwrap().1[..64].try_into().unwrap();

    // The share of y in the last attempt, formed as the party forms it.
    let coin = Task::decode(&dealt.group, &task).unwrap().coin(&commitments, &openers).unwrap();
    let block = table.engine().evaluate(&public_vectors(&hash::block_id(&coin, 0)));
    let weighted = Weighted::new(table.ring(), share.share(), &[1, 3], 3);
    let x = table.engine().nonce_shares(&block, weighted.slots(), weighted.first());
    let coins = hash::draw(share.coin_key(), 3, &fresh[1], b"y", 6, &id, None, sampler::BYTES * LEN_L);
    let y = round_noisily(&coins, DITHER_Y, &x[6 * NONCE..6 * NONCE + LEN_L], Q);
    let mut first: [u32; 256] = std::array::from_fn(|j| y[j] as u32);
    mldsa::ring::ntt(&mut first);
    let bytes: Vec<u8> = first[..4].iter().flat_map(|x| x.to_le_bytes()).collect();
    let list = sought(&[&bytes]);

    let state = open(1).0;
    assert!(!search::in_dead_stack(list, || drop(state.commit_nonces(&table, &openers).unwrap())));
    // The control: a copy that a call leaves on the stack is found.
    assert!(search::in_dead_stack(list, || search::leave(&bytes)));
}

#[test]
fn the_dealer_frees_no_block_with_a_secret() {
    let (seed, (_, table)) = (fixed("graupel/wipe key", 0), key());
    let (secrets, ring) = (Secrets::draw(&seed), table.ring());
    // The error of the first encryption of zero is its phase, and it gives the opening key.
    let row = &table.zero_rows()[0];
    let mut phase = ring.mul(&row.c1, &ring.from_integers(&secrets.opening));
    ring.add(&mut phase, &row.c0);
    let p = PRIMES[0] as i64;
    let centre = |&x: &u32| if x as i64 > p / 2 { x as i64 - p } else { x as i64 };
    let error: Vec<i64> = ring.residues(&phase, DEGREE)[..64].iter().map(centre).collect();
    assert!(error.iter().all(|e| e.abs() < 64) && error.iter().any(|&e| e != 0));
    let lists = [
        &secrets.signing,
        &error,
        &secrets.gamma,
        &secrets.opening,
        &secrets.lock_keys,
        &secrets.seed_values[0],
    ];
    for (k, values) in lists.into_iter().enumerate() {
        let deal = || drop(deal_with(2, 3, &seed, &mut |_, _| {}));
        assert_eq!(search::small_in_freed_heap(values, deal), 0, "list {k}");
    }
    // The seeds, and the start of s1 in the packed secret key.
    let (mut pk, mut sk) = (secrets.public_key, vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &secrets.xi, &mut pk, &mut sk));
    let seeds = sought(&[&secrets.xi, &secrets.xi[16..], &seed, &seed[32..], &sk[128..]]);
    assert_eq!(in_freed_heap(seeds, || drop(deal_with(2, 3, &seed, &mut |_, _| {}))), 0);
    // The controls: a plain copy is found.
    assert_eq!(in_freed_heap(seeds, || drop(std::hint::black_box(seed.to_vec()))), 1);
    let copy = || drop(std::hint::black_box(secrets.signing.clone()));
    assert_eq!(search::small_in_freed_heap(&secrets.signing, copy), 1);
}

#[cfg(target_os = "linux")]
#[test]
fn a_draw_of_the_dealer_leaves_no_seed_in_dead_stack() {
    let seed = fixed("graupel/wipe key", 0);
    let xi = Secrets::draw(&seed).xi;
    let list = sought(&[&xi, &xi[16..], &seed, &seed[32..]]);
    assert!(!search::in_dead_stack(list, || drop(Secrets::draw(&seed))));
    assert!(!search::in_dead_stack(list, || drop(deal_with(2, 3, &seed, &mut |_, _| {}))));
    assert!(search::in_dead_stack(list, || search::leave(&xi)));
}
