//! The late form: whole runs, keys on the grid, bytes, and each refusal beside a twin that passes.
#[allow(dead_code)]
mod common;
use common::bound::{self, Desk};
use common::keys::{Listed, REDUCED};
use common::run::SMALL;
use glaze::dealer::Member;
use glaze::draw::Draw;
use glaze_joined::bound::GATE;
use glaze_joined::bound::coordinator::Block;
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::keys::{self, Dealing, Load};
use glaze_joined::sign::Abort;
use glaze_joined::wire::{HEAD, LINK};
use glaze_joined::{grid, late, rows};
use harness::meter::Meter;
use harness::seed::Seeds;
use moulin_mpc::engine::Plain;
use std::sync::Arc;

const FORM: Form = Form { kind: LATE, level: 192 };
const WIDE: Form = Form { kind: LATE, level: 228 };
const SEEDS: Seeds = Seeds::Fixed("glaze-joined/late");
const M: &[u8] = b"a message";

#[test]
fn stock_verifiers_accept() {
    for form in [FORM, WIDE] {
        let (key, group) = bound::dealt_key(form, SMALL, 0, 1);
        bound::whole::<Plain>(&mut Meter::new(5), &Arc::new(group), key.keys(SMALL), 3, SEEDS)
            .expect("signed");
    }
    for (form, number) in [(FORM, 211), (WIDE, 223), (FORM, 201)] {
        let (key, group) = bound::dealt_key(form, number, 0, 4);
        bound::short(&mut Meter::new(7), &Arc::new(group), key.keys(number), SEEDS).expect("a signature");
    }
}

/// A recentred key on the grid, with 13 and with 19 signers.
#[test]
fn thirteen_of_nineteen() {
    let key = Listed::passing_in(FORM, &[202, 204], 0, 8).under_reduced();
    // The same shares under a centre that shortens one part of the key, in tenths of its length.
    let (members, u) = (&key.members[0], key.centre().expect("a centre"));
    let sum = |j: usize, i: usize| members.iter().map(|m| m.share[j][i]).sum::<i64>() / 420;
    let dealt = |one: i64, two: i64| {
        let part =
            |j: usize, i| ((sum(j, i) - u[j][i]) / 64 * if j < 7 { one } else { two } + 5).div_euclid(10);
        let s = Vec::from_iter((0..15).map(|j| core::array::from_fn(|i| part(j, i))));
        let moved = Vec::from_iter((0..15).map(|j| core::array::from_fn(|i| sum(j, i) - 64 * s[j][i])));
        let public = glaze::fips::Public::of_key(key.public().format, [1; 32], &s);
        keys::entries(&key.list, 202, &public, Some(&moved), members).err()
    };
    assert_eq!([dealt(10, 10), dealt(8, 8)], [None, None]);
    assert_eq!([dealt(6, 10), dealt(10, 6), dealt(0, 0)], [Some(Dealing::Unsupported); 3]);
    for number in [202, 204] {
        let mut group = key.group(number, REDUCED, key.assumed(number, REDUCED)).expect("a group");
        group.row.core.per_block = 2;
        bound::short(&mut Meter::new(19), &Arc::new(group), key.keys(number), SEEDS).expect("a signature");
    }
}

#[test]
fn a_key_on_the_grid_has_its_scale_and_centre() {
    let scale = |number, form| rows::scale(&rows::formed(number, form).expect("a row"));
    let bound = Form { kind: BOUND, level: 192 };
    assert_eq!(
        [scale(201, FORM), scale(221, WIDE), scale(207, FORM), scale(221, bound)],
        [768, 161_280, 1, 2520]
    );
    let floor = |number, form| grid::floor(&rows::formed(number, form).expect("a row"));
    assert_eq!(
        [floor(221, FORM), floor(221, bound), floor(223, FORM), floor(206, FORM), floor(221, Form::PLAIN)],
        [[43_904, 20_736], [43_904, 20_736], [0; 2], [0; 2], [43_904, 20_736]]
    );
    let key = Listed::passing_in(FORM, &[223], 0, 4).under_reduced();
    let (public, centre) = (key.public(), key.centre().expect("a centre"));
    assert!(
        centre.iter().flatten().all(|x| (0..64).contains(x)) && centre.iter().flatten().any(|&x| x == 63)
    );
    let entries = |u: Option<&[[i64; 256]]>| keys::entries(&key.list, 223, &public, u, &key.members[0]).err();
    let changed = |by: i64| {
        let mut u = centre.clone();
        u[14][255] = (u[14][255] + by) % 128;
        u
    };
    assert_eq!(entries(Some(&centre)), None);
    for false_one in [None, Some(&changed(1)[..]), Some(&changed(64)[..])] {
        assert_eq!(entries(false_one), Some(Dealing::Unsupported));
    }
    // Shares that still add up pass under 2^47 and fail at it.
    let long = |by: i64| {
        let copy = |m: &Member| Member {
            share: m.share.clone(),
            rest: m.rest.clone(),
            pairs: m.pairs.clone(),
            ..*m
        };
        let mut members = Vec::from_iter(key.members[0].iter().map(copy));
        members[0].share[0][0] += by;
        members[1].share[0][0] -= by;
        keys::entries(&key.list, 223, &public, Some(&centre), &members).err()
    };
    assert_eq!([long(1 << 46), long(3 << 46)], [None, Some(Dealing::Unsupported)]);
    let group = |u| {
        let tables =
            glaze_joined::install::install(&public, &key.list, 223, REDUCED, key.assumed(223, REDUCED));
        keys::group(key.public(), u, tables.expect("tables")).err()
    };
    assert_eq!([group(Some(centre.clone())), group(Some(vec![[63; 256]; 15]))], [None, None]);
    for false_one in [None, Some(vec![[65; 256]; 15]), Some(vec![[-1; 256]; 15]), Some(vec![[1; 256]; 14])] {
        assert_eq!(group(false_one), Some(Dealing::Unsupported));
    }
    let mut edge = vec![[63; 256]; 15];
    edge[3][3] = 64;
    assert_eq!(group(Some(edge)), Some(Dealing::Unsupported));
    // A quarter of the values of each part must be odd: 448 of 1,792 and 512 of 2,048.
    let odd = |one: usize, two: usize| {
        let value = |x: usize| if x < one || (1792..1792 + two).contains(&x) { 35 } else { 62 };
        group(Some(Vec::from_iter((0..15).map(|j| core::array::from_fn(|i| value(256 * j + i))))))
    };
    assert_eq!(
        [odd(448, 512), odd(447, 2048), odd(1792, 511)],
        [None, Some(Dealing::Unsupported), Some(Dealing::Unsupported)]
    );
    let name = glaze::session::key_name(&public);
    let load = |change: &dyn Fn(&mut keys::Entry)| {
        let mut e = key.entries(223).expect("entries").swap_remove(3);
        change(&mut e);
        keys::checked(&name, &key.list, e).err()
    };
    assert_eq!(load(&|_| {}), None);
    assert_eq!(load(&|e| e.scale = 12), Some(Load::Unlisted));
    assert_eq!(load(&|e| e.rest.iter_mut().flatten().for_each(|x| *x /= 64)), Some(Load::Faulty));
    assert_eq!(load(&|e| e.rest[0][0] = 1 << 27), Some(Load::Faulty));
    // The check alone gives the kappa of the entry, and refuses a short and a long rest.
    let (row, e) = (key.list.row(223).expect("a row"), key.entries(223).expect("entries").swap_remove(3));
    let times = |by: i64| {
        let x = e.rest.iter().map(|p| p.map(|v| v * by / 10)).collect();
        keys::design(&row, &glaze::key::Rest { x, scale: e.scale })
    };
    assert!(times(10) == Ok(*e.kappa) && times(6).is_err() && times(13).is_err());
}

/// With the fraction of the key left out or changed at the coordinator, no signature comes out.
#[test]
fn the_coordinator_takes_the_fraction_off() {
    for change in [0, 1, 64] {
        let (key, mut group) = bound::dealt_key(FORM, 223, 0, 4);
        group
            .centre
            .iter_mut()
            .flat_map(|u| u.iter_mut())
            .flatten()
            .for_each(|x| *x = if change == 64 { 0 } else { *x + change });
        let signed = bound::short(&mut Meter::new(7), &Arc::new(group), key.keys(223), SEEDS);
        assert_eq!(signed.is_ok(), change == 0);
    }
}

#[test]
fn bytes_are_those_of_the_specification() {
    for (form, digest) in [(FORM, 48), (WIDE, 64)] {
        let mut d = Desk::new(form, 1, "bytes");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let (seeds, each) = d.reveal(&mut block, M);
        d.score(&mut block, &each);
        let call = block.prove_requests(0);
        assert_eq!((committed[0].len(), seeds[0].len()), (64 + 2 * 2816, 4 * GATE + 64 + digest));
        assert_eq!(call[0].len(), 14 + 32 + 2816 + 64 + 5 * (64 + digest) + 28);
        let front = 4 * GATE + LINK + digest + 64 + digest + group.follows.numbers.layout.proof_front();
        assert!(d.prove(&call).iter().all(|p| p.len() > front && (p.len() - front).is_multiple_of(digest)));
    }
}

#[test]
fn veils_cancel_and_read_all_their_names() {
    let (key, _) = bound::dealt_key(FORM, SMALL, 0, 1);
    let (keys, q) = (key.keys(SMALL), glaze::params::Q);
    let veil = |i: usize, sid: u8, b, k| late::veil(&keys[i], &[sid; 64], b, k, 8).to_vec();
    let all: Vec<_> = (0..5).map(|i| veil(i, 1, 2, 3)).collect();
    assert!((0..8 * 256).all(|x| all.iter().map(|v| v[x / 256][x % 256]).sum::<i64>() == 0));
    assert!(
        [veil(0, 2, 2, 3), veil(0, 1, 3, 3), veil(0, 1, 2, 2), veil(0, 1, 3, 2)].iter().all(|v| *v != all[0])
    );
    // Party 0 adds four values below q, and each eighth of [0, q) takes its share of the sums.
    let mut eighths = [0; 8];
    all[0].iter().flatten().for_each(|&x| eighths[(x % q * 8 / q) as usize] += 1);
    assert!(
        all[0].iter().flatten().all(|x| (0..4 * q).contains(x))
            && eighths.iter().all(|c| (190..322).contains(c))
    );
}

/// A nonce is drawn again where its veiled image has the coefficient q - 1, and kept at q - 2.
#[test]
fn the_second_draw_reads_the_veiled_image() {
    let (key, group) = bound::dealt_key(FORM, SMALL, 0, 1);
    let (keys, q) = (key.keys(SMALL), glaze::params::Q);
    let draw =
        |veil: &[[i64; 256]]| late::nonce(&mut Draw::new("test", &[]), &group, &keys[0], &[0; 256], veil);
    let (first, mut veil) = (draw(&[[0; 256]; 8]), [[0; 256]; 8]);
    for (to, kept) in [(q - 2, true), (q - 1, false)] {
        veil[7][255] = to - group.public.image(&first.y)[7][255] as i64;
        let next = draw(&veil);
        assert_eq!((next.y == first.y, next.cells[7][255] == 2047), (kept, kept));
    }
}

/// A changed root in the call, or a changed salt or path in a relayed reply, gives no response.
#[test]
fn the_radius_opens_to_the_bound_root() {
    let gates = HEAD + GATE;
    let first = gates + 5 * LINK + 2 + 48;
    let cases: [(usize, usize, Option<Abort>); 5] = [
        (0, 0, None),
        (gates + 2 + 2816 + 64 + 64, 0, Some(Abort::Coordinator)),
        (0, first, Some(Abort::Proof)),
        (0, first + 63, Some(Abort::Proof)),
        (0, first + 64 + 47, Some(Abort::Proof)),
    ];
    for (call_at, answer_at, want) in cases {
        let mut d = Desk::new(FORM, 1, "roots");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let each = d.reveal(&mut block, M).1;
        d.score(&mut block, &each);
        let mut call = block.prove_requests(1);
        if call_at > 0 {
            call[2][call_at] ^= 1;
            assert_eq!(d.signers[2].prove(&call[2]).err(), want);
            continue;
        }
        let proofs = d.prove(&call);
        let mut each = block.answer_requests(&proofs).expect("requests");
        each[2][answer_at] ^= (answer_at > 0) as u8;
        assert_eq!(d.signers[2].answer(&each[2]).err(), want);
    }
}

#[test]
fn a_radius_with_other_lengths_is_refused() {
    use glaze_joined::late::{bound, path_bytes, root_bytes};
    let group = Desk::new(FORM, 1, "lengths").group;
    let (path, root) = (path_bytes(&group), root_bytes(&group));
    for (opened, to) in [(0, root), (path - 1, root), (path + 1, root), (path, root - 1), (path, root + 1)] {
        assert!(!bound(&group, &[1; 70], 0, glaze_proof::Fp::ONE, &vec![0; opened], &vec![0; to]));
    }
}

#[test]
fn each_attempt_has_a_rotation_of_its_own() {
    let ((_, late), (_, bound)) = (
        bound::dealt_key(FORM, SMALL, 0, 1),
        bound::dealt_key(Form { kind: BOUND, level: 192 }, SMALL, 0, 1),
    );
    let turns = |g| [late::turn(g, 0, 0), late::turn(g, 0, 1), late::turn(g, 3, 0), late::turn(g, 3, 1)];
    assert_eq!((turns(&late), turns(&bound)), ([0, 1, 6, 7], [0, 0, 3, 3]));
}
