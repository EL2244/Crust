//! Names, draws, masks and weights are those that the specification prints, on places that are not party numbers.
#[allow(dead_code)]
mod common;
use common::rig::{CTX, LAYOUT, MSG, ramp, set, teams, triangle};
use glaze::draw::Draw;
use glaze_helped::nonce;
use glaze_helped::session::Pool;
use pingo::engine::{Engine, Parts};
use pingo::field::Fe;
use pingo::hash::{self, number};
use pingo::names::{self, KAPPA_SIZES, SD};
use pingo::params::{DIM, FOLD, LEAF, SIZES, centre};
use pingo::wire::{self, Reader};
use pingo::{latent, score, seeds, steer, stream};

#[test]
fn content_gates_approval_keys_and_covers() {
    let mut run = teams().passing();
    let (mut s, each) = run.before_reveal(1);
    let (tr, mu, kid) = (*run.coordinator.names()[2], run.mu(CTX, MSG), run.group.kid);
    let (v, cms, sum) = (set(&[3, 5, 10, 21, 22]).to_le_bytes(), &each[7][10..394], &each[7][394..]);
    let ct = hash::digest("pingo/helped-content", &[&tr, &[1, 0], &mu, &v, cms, sum]);
    assert!(*s.content() == ct && each[7][..10] == [&[1, 0], &v[..]].concat() && each[0].ends_with(&mu));
    assert_eq!(run.coordinator.keepers(1), set(&[1, 5, 9, 13, 17]).to_le_bytes());
    let sent = run.reveals(1, &each).unwrap();
    let opened = run.coordinator.revealed(&mut s, &sent).unwrap();
    for (slot, i) in [1, 5, 9, 13, 17].into_iter().enumerate() {
        let key = |j| {
            hash::bytes::<32>("pingo/helped-approval", &[&run.link(i, j), &kid, &mu, &number(j), &number(i)])
        };
        let mut sd: [u8; SD] = sent[i][..].try_into().unwrap();
        let gate = |j| (j, run.gate(&ct, j, i));
        for (j, x) in [gate(0), (3, key(3)), gate(10), (22, key(22)), gate(24)] {
            assert_eq!(sent[j][32 * slot..32 * slot + 32], x);
            let cover = hash::bytes::<SD>("pingo/cover", &[&ct, &number(j), &number(i), &x]);
            sd.iter_mut().zip(cover).for_each(|(a, b)| *a ^= b);
        }
        assert_eq!(opened[2 + SD * slot..2 + SD * (slot + 1)], sd);
    }
}

/// Party 3 at place 1: its draws read the own seed, pid, block, party, kind and fresh bytes, and its masks the names
/// of Table 5 of the base.
#[test]
fn draws_and_masks() {
    let mut run = triangle().passing();
    let (key, pid, d) = (run.keys[1].clone(), *run.coordinator.names()[0], run.group.d);
    let draw =
        |e: u8, x: &[u8; 32]| Draw::new("pingo/draw", &[&key.links()[3], &pid, &[1, 0], &[3, 0], &[e], x]);
    let (mut s, request) = run.before_score(1);
    let mut r = draw(5, &run.seeds.get("commit", 3, 1));
    let mut sd = [0; SD];
    r.fill(&mut sd);
    assert_eq!(request[2 + SD..2 + 2 * SD], sd);
    let sent = run.scores(1, &request).unwrap();
    let (k, call) = run.coordinator.scored_from(&mut s, &sent, 0).unwrap().unwrap();
    let proofs = run.proofs(1, &call).unwrap();
    let answer = run.coordinator.proved(&mut s, &proofs).unwrap();
    let mut fix = draw(4, &draw(3, &run.seeds.get("roots", 3, 0)).key());
    let (fixed, salt) = (latent::fix(&mut fix), fix.key());
    assert!(k == 0 && proofs[1][..32] == salt);
    let masked = &proofs[1][96..proofs[1].len() - 32 * FOLD];
    let masked = wire::unpack_masked(masked, &SIZES, d.extra).unwrap();
    let early = key.seeds().known("pingo/early", &names::input(&pid, &[1, 3]), &SIZES[..LEAF], 0);
    let late = key.seeds().known("pingo/late", &names::input(s.content(), &[0, 3]), &SIZES[LEAF..], FOLD);
    assert!((0..DIM).all(|i| masked[i] - early.ints[i] == fixed.a[i] as i128));
    assert_eq!(masked[DIM] - early.ints[DIM] + centre(DIM), fixed.u as i128);
    assert!((LEAF..SIZES.len()).all(|i| (masked[i] - late.ints[i - LEAF]).abs() >> (SIZES[i] + 14) == 0));
    // The score: the latent follows sd on the stream of Commit, and the rounding reads the stream of Score.
    let latent = latent::draw(&mut r, &fixed, &latent::twist(run.coordinator.names()[2], 1, 0, 3));
    let (c, turn) = (names::challenge(&answer[0][4..52]).1, key.turns()[0].as_ref().unwrap());
    let n = score::rounded(&mut draw(7, &run.seeds.get("score", 3, 1)), &d, &turn.shape.kappa, &c, &latent)
        .unwrap();
    let mask = seeds::mask_of(&key.seeds().bit_sums(&names::input(&pid, &[1]), 3, 1, 1)[0]);
    assert_eq!(sent[1][..2], ((n as u16).wrapping_sub(mask) & 8191).to_le_bytes());
    // The pick is steered from mu, on the cells of three signers.
    let reveal = triangle().passing().before_reveal(1).1.swap_remove(1);
    let sds: Vec<[u8; SD]> = request[2..].chunks(SD).map(|x| x.try_into().unwrap()).collect();
    let cells = names::open(&pid, 1, &[0, 3, 4], &reveal[10..202], &reveal[202..], &sds).unwrap();
    let pick = steer::steer(&run.group.steering, &run.mu(CTX, MSG), &cells[..6], 3).unwrap();
    assert_eq!(pick.c_tilde[..48], answer[0][4..52]);
}

/// Commit builds each nonce on the latent that Score and the proof read, and on the rest of the block's turn.
#[test]
fn nonces_read_latent_and_rest() {
    for (w, place, b) in [(triangle(), 1, 0), (ramp(), 2, 0), (ramp(), 2, 1)] {
        let (mut run, key) = (w.passing(), &w.keys[place]);
        let (g, i, [pid, _, tr]) = (key.group(), key.party(), run.coordinator.names().map(|x| *x));
        let draw = |e: u8, x: &[u8; 32]| {
            Draw::new("pingo/draw", &[&key.links()[i], &pid, &number(b), &number(i), &[e], x])
        };
        let mut fix = draw(4, &draw(3, &run.seeds.get("roots", i, 0)).key());
        let (mut r, mut sd) = (draw(5, &[7; 32]), [0; SD]);
        r.fill(&mut sd);
        let (cm, mut cells) = names::commit(&names::input(&pid, &[b, i]), &sd, 2);
        let turn = key.turns()[b % key.turns().len()].as_ref().unwrap();
        for k in 0..2 {
            let (fixed, _) = (latent::fix(&mut fix), fix.key());
            let latent = latent::draw(&mut r, &fixed, &latent::twist(&tr, b, k, i));
            let samplers = nonce::Samplers::new(&g.d.row);
            let built = nonce::build(&mut r, &samplers, &g.public, &turn.shape, &latent.g[..256]);
            let own = cells[1536 * k..].iter_mut().zip(built.cells.as_flattened());
            own.for_each(|(x, &y)| *x = (*x + y as u32) & 1023);
        }
        let mut sent = cm.to_vec();
        wire::pack(&cells, 10, &mut sent);
        assert!(run.at(place).commit(&number(b), &[7; 32]).unwrap() == sent);
    }
}

/// The engine runs on the parties by place, with one turn on a named set.
#[test]
fn the_engine_reads_places() {
    let key = &triangle().keys[1];
    let request = glaze_helped::names::request(key.set(), LAYOUT, key.active());
    let (mut pool, fresh) = Pool::name(key.clone(), &request, LAYOUT, &[1; 64]).unwrap();
    let list = [&[7; 32], &fresh[..], &[8; 96]].concat();
    let (mut d, pairs) = (key.group().d, [0, 3, 4, 1, 2].map(|j| key.links()[j]));
    d.row.t = 3;
    let parts = Parts { d: &d, set: &[0, 3, 4, 1, 2], place: 1, seeds: key.seeds(), pairs: &pairs };
    let pid = names::pool(&key.group().kid, &request, &list);
    assert_eq!(pool.start(&list).unwrap(), Engine::start_on(&parts, &pid, LAYOUT).unwrap().1);
}

/// The masked kappa of each turn, lst and the point of the toss.
#[test]
fn kappa_and_toss() {
    for (w, place, turns) in [(ramp(), 1, 2), (triangle(), 1, 1)] {
        let (c, _, tossed) = w.tossed(&|_, _| {});
        let ([pid, lst, _], key) = (c.names(), &w.keys[place]);
        let (d, len) = (key.group().d, names::kappa_len(&key.group().d));
        for turn in 0..turns {
            // The request to place 0 begins with the message of place 1.
            let masked = &tossed.lists[0][turn * len..(turn + 1) * len];
            let masked = wire::unpack_masked(masked, &KAPPA_SIZES, d.extra).unwrap();
            let mask =
                key.seeds().known("pingo/kappa", &names::input(pid, &[turn, key.party()]), &KAPPA_SIZES, 0);
            let kappa = key.turns()[turn].as_ref().unwrap().shape.kappa;
            assert!((0..128).all(|i| masked[i] - mask.ints[i] == kappa[i] as i128));
        }
        assert_eq!(tossed.points[place], key.seeds().common("pingo/toss", lst).encode());
    }
}

/// The rank of a matrix.
fn rank(mut m: Vec<Vec<Fe>>) -> usize {
    let mut done = 0;
    for c in 0..m[0].len() {
        let Some(p) = (done..m.len()).find(|&i| m[i][c] != Fe::ZERO) else { continue };
        m.swap(done, p);
        let (pivot, by) = (m[done].clone(), m[done][c].inverse());
        for row in &mut m[done + 1..] {
            let times = row[c] * by;
            row.iter_mut().zip(&pivot).for_each(|(x, &y)| *x = *x - times * y);
        }
        done += 1;
    }
    done
}

/// An idle helper answers eight views, in which each of three proofs is true or changed. Its points of the check value
/// are sums of six unknowns under the weights of each view, and under no equal weights.
#[test]
fn each_slot_has_its_weight() {
    let (w, proofs) = (ramp(), ramp().passing().before_answer(0));
    let view = |changed: usize| {
        let (mut run, mut all, mut request) = (w.before(4, 4), proofs.1.clone(), proofs.2[4].clone());
        let (len, head) = (all[0].len(), 4 + 48 + 6);
        for a in (0..3).filter(|a| changed >> a & 1 == 1) {
            all[a][len - 64] ^= 1;
            request[head + (a + 1) * len - 64] ^= 1;
        }
        let (vw, weights) = names::view(proofs.0.content(), &request[2..head], &all);
        let mut part = Reader::new(&run.at(4).answer(&request).unwrap()).field().unwrap();
        for l in 0..4 {
            part = part + hash::field(&mut stream::one("pingo/pad", &run.link(4, l), set(&[4, l]), &vw));
        }
        let locks = w.keys[4].seeds().locks(&vw, &[0, 1, 2]);
        (weights, (part * seeds::lagrange(5)[4].inverse() - locks.keys[0]) * locks.blinds[0].inverse())
    };
    let views: Vec<_> = (0..8).map(view).collect();
    let system = |weight: &dyn Fn(usize, usize) -> Fe, right: bool| {
        let at = |v: usize, c: usize| if v >> (c / 2) & 1 == c % 2 { weight(v, c / 2) } else { Fe::ZERO };
        rank((0..8).map(|v| (0..6).map(|c| at(v, c)).chain(right.then_some(views[v].1)).collect()).collect())
    };
    let solvable = |weight: &dyn Fn(usize, usize) -> Fe| system(weight, true) == system(weight, false);
    assert!(
        solvable(&|v, a| views[v].0[a]) && !solvable(&|_, _| Fe::ONE) && !solvable(&|v, _| views[v].0[0])
    );
}
