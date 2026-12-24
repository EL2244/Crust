//! Each relation, broken by a cheating prover, is refused; each cheat has a twin that changes nothing and passes.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::field::Fp;
use glaze_proof::proof::{Cheat, block_commit_hooked, block_commit_spliced, prove_cheating};
use glaze_proof::relation::{DIGITS, FB, HB, JB, JT, KB, KD, KV, Layout};
use glaze_proof::{Params, leaf, verify};

type Tamper = fn(&Layout, &mut Vec<Vec<Fp>>);

fn add(l: &Layout, w: &mut [Vec<Fp>], block: usize, i: usize, x: i64) {
    let (r, c) = l.at(block, i);
    w[r][c] += Fp::from_i64(x);
}

fn get(l: &Layout, w: &[Vec<Fp>], block: usize, i: usize) -> Fp {
    let (r, c) = l.at(block, i);
    w[r][c]
}

/// The one position of a one-hot block.
fn hot(l: &Layout, w: &[Vec<Fp>], block: usize) -> usize {
    (0..32).find(|&t| get(l, w, block, t) == Fp::ONE).unwrap_or(0)
}

const CHEATS: &[(&str, Tamper)] = &[
    ("norm digits do not match ||a||", |l, w| add(l, w, DIGITS, l.plan().norm, 1)),
    ("J names another shell", |l, w| {
        let t = hot(l, w, JB);
        add(l, w, JB, t, -1);
        add(l, w, JB, (t + 1) % 32, 1);
    }),
    ("J is not made of bits", |l, w| {
        let t = hot(l, w, JB);
        add(l, w, JB, t, 1);
        add(l, w, JB, (t + 1) % 32, -1);
    }),
    ("J' names another part", |l, w| {
        let t = hot(l, w, JT);
        add(l, w, JT, t, -1);
        add(l, w, JT, (t + 1) % 32, 1);
    }),
    ("h' set away from J'", |l, w| {
        let t = hot(l, w, JT);
        add(l, w, HB, (t + 3) % 32, 1);
    }),
    ("radius outside its shell", |l, w| add(l, w, KB, 257, 7000)),
    ("kappa c wrong", |l, w| add(l, w, KB, 3, 1)),
    ("varsigma not the square root", |l, w| add(l, w, KB, 256, 1)),
    ("f is not O a", |l, w| add(l, w, FB, 10, 1)),
    ("n1 differs from its digits", |l, w| add(l, w, FB, 257, 1)),
    ("cut remainder wrong", |l, w| add(l, w, DIGITS, l.plan().n0, 1)),
    ("slack wrong", |l, w| add(l, w, DIGITS, l.plan().slack, 1)),
];

#[test]
fn each_broken_relation_is_refused() {
    let p = Params::level192();
    let world = World::new(p, 11);
    let st = world.statement();
    let twin = Cheat { witness: Some(|_, _| {}), second_mask: None, sent_for_witness: None, key: None };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &twin).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()), "the twin passes");
    for (name, f) in CHEATS {
        let cheat = Cheat { witness: Some(*f), second_mask: None, sent_for_witness: None, key: None };
        let proof = prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat)
            .unwrap();
        let r = verify(&p, &st, &proof);
        assert!(r.is_err(), "{name}: accepted");
        eprintln!("{name}: {r:?}");
    }
}

#[test]
fn false_public_values_are_refused() {
    let p = Params::level192();
    let world = World::new(p, 12);
    let twin = Cheat { witness: Some(|_, _| {}), second_mask: None, sent_for_witness: None, key: None };
    // A false link value: the prover's E and mu do not give it.
    let mut st = world.statement();
    st.links[2] += Fp::ONE;
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &twin).unwrap();
    assert!(verify(&p, &st, &proof).is_err(), "false link accepted");
    // A sent score far from the proved one: the slack digits cannot hold it, and the cheater zeroes them.
    let mut st = world.statement();
    st.sent += Fp::from_i64(4_000_000_000);
    let keep = Cheat {
        witness: Some(|l, w| {
            let d = l.plan().slack;
            for k in 0..l.slack_digits {
                let (r, c) = l.at(DIGITS, d + k);
                w[r][c] = Fp::ZERO;
            }
        }),
        second_mask: None,
        sent_for_witness: Some(world.sent),
        key: None,
    };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &keep).unwrap();
    assert!(verify(&p, &st, &proof).is_err(), "far score accepted");
    // The twin of both: the honest statement passes.
    let st = world.statement();
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &twin).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
}

#[test]
fn a_second_mask_after_the_toss_is_refused() {
    let p = Params::level192();
    let mut world = World::new(p, 13);
    let other = [7u8; 32];
    // The tree mixes two masks; the degree test answers for the first; the proof uses the second.
    world.block =
        block_commit_spliced(&p, &world.context, &world.block_seed, &other, &world.pre.kappa).unwrap();
    world.opened = leaf(&p, &world.context, &other, &world.pre).unwrap();
    let st = world.statement();
    let cheat = Cheat { witness: None, second_mask: Some(other), sent_for_witness: None, key: None };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat).unwrap();
    let r = verify(&p, &st, &proof);
    eprintln!("second mask: {r:?}");
    assert!(r.is_err());
    // The twin: the same path with the block's own seed as the second mask passes.
    let mut world = World::new(p, 13);
    let seed = world.block_seed;
    world.block = block_commit_spliced(&p, &world.context, &seed, &seed, &world.pre.kappa).unwrap();
    let st = world.statement();
    let cheat = Cheat { witness: None, second_mask: Some(seed), sent_for_witness: None, key: None };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
}

#[test]
fn a_false_part_of_the_top_interval_is_refused() {
    let p = Params::level192();
    let seed = (0..2000).find(|&s| World::new(p, s).shell >= 31).expect("a world in the top interval");
    let world = World::new(p, seed);
    let st = world.statement();
    let twin = Cheat { witness: Some(|_, _| {}), second_mask: None, sent_for_witness: None, key: None };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &twin).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    // h' moved to a part that J' does not name, and J' moved with it: the index of J' no longer matches.
    let cheat = Cheat {
        witness: Some(|l, w| {
            let t = hot(l, w, JT);
            add(l, w, JT, t, -1);
            add(l, w, JT, (t + 1) % 32, 1);
            add(l, w, HB, t, -1);
            add(l, w, HB, (t + 1) % 32, 1);
        }),
        second_mask: None,
        sent_for_witness: None,
        key: None,
    };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat).unwrap();
    assert!(verify(&p, &st, &proof).is_err());
    // h' cleared: the radius then reads shell 31's lower bound as zero.
    let cheat = Cheat {
        witness: Some(|l, w| {
            let t = hot(l, w, HB);
            add(l, w, HB, t, -1);
        }),
        second_mask: None,
        sent_for_witness: None,
        key: None,
    };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat).unwrap();
    assert!(verify(&p, &st, &proof).is_err());
}

const KEY_CHEATS: &[(&str, Tamper)] = &[
    ("digit of kappa out of range", |l, w| {
        add(l, w, KD, 5, 9);
        add(l, w, KD, 6, -1);
    }),
    ("kappa differs from its digits", |l, w| add(l, w, KV, 4, 1)),
];

#[test]
fn a_false_key_in_the_block_is_refused() {
    let p = Params::level192();
    let twin: Tamper = |_, _| {};
    for (name, f) in [("twin", twin)].iter().chain(KEY_CHEATS.iter()) {
        let mut world = World::new(p, 14);
        world.block =
            block_commit_hooked(&p, &world.context, &world.block_seed, &world.pre.kappa, *f).unwrap();
        let st = world.statement();
        let cheat = Cheat { witness: None, second_mask: None, sent_for_witness: None, key: Some(*f) };
        let proof = prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat)
            .unwrap();
        let r = verify(&p, &st, &proof);
        eprintln!("{name}: {r:?}");
        if *name == "twin" {
            assert_eq!(r, Ok(()));
        } else {
            assert!(r.is_err(), "{name}: accepted");
        }
    }
}

#[test]
fn a_false_leaf_is_refused() {
    let p = Params::level192();
    let world = World::new(p, 15);
    let twin = Cheat { witness: Some(|_, _| {}), ..Default::default() };
    // Digit 0 of a_5 raised by 9 and digit 1 lowered by 1: a_5 is the same, and the first digit is out of range.
    // Then digit 2 of a_9 raised by 1: a_9 no longer matches f = O a and the norm.
    let changes: [(&str, &[(usize, i64)]); 3] = [
        ("twin", &[]),
        ("digit of a out of range", &[(5, 9), (257 + 5, -1)]),
        ("a changed after the toss", &[(2 * 257 + 9, 1)]),
    ];
    for (name, change) in changes {
        let mut opened = world.opened.clone();
        for &(i, x) in change {
            opened[i] += Fp::from_i64(x);
        }
        let mut st = world.statement();
        st.opened = &opened;
        let proof =
            prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &twin).unwrap();
        let r = verify(&p, &st, &proof);
        eprintln!("{name}: {r:?}");
        if change.is_empty() {
            assert_eq!(r, Ok(()));
        } else {
            assert!(r.is_err(), "{name}: accepted");
        }
    }
}
