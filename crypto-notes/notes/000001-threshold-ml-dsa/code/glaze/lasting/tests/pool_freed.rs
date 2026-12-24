//! Each block of the heap that a signer frees in a pool and a call is zero or holds public bytes, but for the cases that
//! the watch names and for hash values, weights and challenges of proofs. It reads the map of addresses that Linux gives.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
mod common;
#[path = "cases/public.rs"]
mod public;
#[path = "cases/public_pool.rs"]
mod runs;

use common::host::{Ask, Host};
use common::play::Play;
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::Group;
use glaze_joined::{rotation, toss};
use glaze_lasting::coordinator::Block;
use glaze_lasting::error::Abort;
use glaze_lasting::params::{MASKS, Z_BITS};
use glaze_lasting::pool::Request;
use glaze_lasting::relation::{self, PLAIN, TOSSED, at};
use glaze_lasting::zq::Zq;
use glaze_lasting::{check, strings, tree};
use glaze_proof::hash::{Tree, wanted};
use glaze_proof::{Fp, pcs, poly};
use mldsa::keccak::Xof;
use moulin_mpc::error::Abort as Engine;
use moulin_mpc::ring::I192;
use public::{ALL, blocks, by, open};
use runs::{Bend, PROVE, Run, flip, words};
use std::sync::Arc;

const KINDS: [Kind; 2] = [Kind::PLAIN, Kind::TOSSED];
/// The step of Commit, and the count and bits of z.
const COMMIT: usize = 12;
const Z: (usize, u32) = (MASKS, Z_BITS);
/// The step that brings the sum z, and the bytes after it.
const AT_Z: [usize; 2] = [4, 0];
/// The bits of packed values with their step, and the bytes of the factors of Check.
const WIDTHS: [[usize; 2]; 1] = [[44, 4]];
const SHARED: [usize; 2] = [144, 240];
/// The bytes of the lists of small numbers in a proof: z and the sent bits.
const SMALL: [usize; 2] = [8 * 70, at::HELD - at::BITS];

/// Five hosts. The names of trees are public.
fn hosts(kind: Kind) -> (Arc<Group>, Vec<Host>) {
    let (group, hosts) = common::play::hosts(kind, 5, 2, true);
    for (p, v) in (1..5).map(|j| hosts[0].loaded.facing(j)) {
        [&p.names, &v.names].into_iter().for_each(|x| open(std::slice::from_ref(x)));
    }
    (group, hosts)
}

/// Two blocks and two groups.
fn request(group: &Group, hosts: &[Host]) -> Request {
    common::request(group, hosts, 2, 2)
}

/// The challenges of the test of each block, and its rotation.
fn listed(run: &mut Run) {
    let (sid, s) = (run.p.hub.public().sid, &mut run.p.hosts[0].signer);
    if ![1, 3, 5].contains(&run.step) || !s.pooled() {
        return;
    }
    let [seeded, early] = s.seen().2;
    for b in (0..2).filter(|_| run.step > 1) {
        let gamma = relation::tossed::coefficients(&early, &toss::context(&sid, 0, b));
        let b = b as usize;
        by(Some(ALL), || drop((gamma, rotation::expand(&seeded, 0, b), rotation::matrix(&seeded, 0, b))));
    }
    for b in (0..2).filter(|_| run.step == 1 && !s.key().form.tossed()).collect::<Vec<_>>() {
        let (cap, context) = (s.block_view(b).3, toss::context(&sid, 0, b as u32));
        let root = Tree::build(strings::shorts(&cap).to_vec(), &tree::hashers(&PLAIN, &context).node).root();
        let mut x = Xof::labelled(b"glaze-joined/degree-test");
        [&context[..], &root[..48]].into_iter().for_each(|part| x.absorb_string(part));
        let test = pcs::test_challenge(&relation::setup(&PLAIN).shape, &mut x.finish());
        by(Some(ALL), || drop(test));
    }
}

fn replies(p: &mut Play) -> Vec<Vec<u8>> {
    p.close()
}

fn answers(run: &mut Run, block: &Block, mut replies: Vec<Vec<u8>>) -> Option<Vec<Vec<u8>>> {
    if run.p.tossed() {
        replies = run.ask(Ask::Open, &[block.open_request(&replies)?])?;
    }
    block.answer_requests(&run.p.hub, &replies)
}

/// The messages from Prove on. The test of a tossed proof may show from Fix on.
fn later(run: &Run) -> Vec<u8> {
    let mut sent = run.sent[PROVE..].to_vec();
    if run.p.tossed() {
        let at = 4 * check::bytes(3) + strings::SHORT + relation::tossed::FIRST;
        sent[2][at..at + 44 * TOSSED.tests * TOSSED.test_length() / 8].fill(0);
    }
    sent.concat()
}

/// Blocks of party 0 that are public by their form, from Prove on: powers of a point, and the weights of a combination with their
/// values on the subgroup. Rising positions give the lists of an opening.
fn formed(kind: Kind, _: &[Vec<u8>], proved: bool) {
    let (p, mut positions, mut last) = (if kind.tossed() { TOSSED } else { PLAIN }, Vec::new(), Vec::new());
    blocks(|all| {
        let own = Vec::from_iter((0..all.len()).filter(|&i| proved && all[i].0 == 0));
        for (k, &i) in own.iter().enumerate() {
            let (block, x) = (&all[i].1, Vec::from_iter(words(&all[i].1).into_iter().map(Fp::new)));
            let powers =
                x.len() == p.layer() && x[0] != Fp::ZERO && x.windows(2).all(|w| w[0] * x[1] == w[1] * x[0]);
            let weights = last.len() == p.width && x.len() == 128 && {
                last.resize(128, Fp::ZERO);
                poly::ntt(&mut last, Fp::root_of_unity(128));
                last == x
            };
            if x.len() == p.positions && words(block).is_sorted_by(|a, b| a < b && b >> p.log_leaves == 0) {
                positions.push(Vec::from_iter(words(block).into_iter().map(|x| x as usize)));
            }
            if powers || weights {
                all[i].0 = ALL;
            }
            if weights {
                all[own[k - 1]].0 = ALL;
            }
            last = x;
        }
    });
    for at in positions {
        let mut heads = Vec::from_iter(at.iter().map(|x| x >> pcs::CAP));
        heads.dedup();
        open(&[heads, vec![0; 32]].concat());
        by(Some(ALL), || drop(wanted(&at, p.log_leaves)));
    }
}

fn false_tag(p: &mut Play, _: &mut [Vec<u8>]) {
    p.hosts[2].loaded.store().parts(0).0.tags.data[0] += Zq::ONE;
}

/// Moves the share of u off the score that was sent.
fn false_share(p: &mut Play, _: &mut [Vec<u8>]) {
    let (sid, s) = (p.hub.public().sid, &mut p.hosts[0].signer);
    let (seed, mut e) = (s.block_view(0).0, [s.block_view(0).1, s.block_view(1).1].concat());
    let seeded = s.seen().2[0];
    e[0] += Fp::new(1 << 40);
    s.take_over(&sid, &seeded, &seed, &e);
}

/// Gives party 0 a key whose vector is too long for its pad.
fn long_key(p: &mut Play, _: &mut [Vec<u8>]) {
    let mut key = common::play::keys(p.group.row.form, 5, 2, true).1.remove(0);
    key.tested.kappa[0] = relation::BOUNDS[0];
    p.hosts[0].turn_to(p.group.clone(), key);
}

fn cases(kind: Kind) -> Vec<(usize, Bend, Abort)> {
    let answer = PROVE + 2 + kind.tossed() as usize;
    let mut out: Vec<(usize, Bend, Abort)> = vec![
        (0, |_, r| flip(&mut r[..1], 9, 1), Abort::Task),
        (0, long_key, Abort::Nobody),
        (1, false_tag, Abort::Column),
        (2, |_, r| r[0][2080..2096].fill(0xff), Abort::Form),
        (2, |_, r| flip(&mut r[..1], -1, 1), Abort::Tag),
        (2, |p, _| p.hosts[3].signer.bend_pieces(), Abort::Opening),
        (
            3,
            |p, _| p.hosts[0].signer.session().masks_of_z()[9] = I192::from_i128(1 << 99),
            Abort::OwnProjection,
        ),
        (4, |p, _| p.hosts[3].signer.bend_pieces(), Abort::Opening),
        (4, |_, r| flip(r, -456, 1), Abort::Early),
        (4, |_, r| flip(r, -447, 4), Abort::Projection),
        (6, |_, r| flip(&mut r[..1], -1, 1), Abort::Tag),
        (7, |_, r| r.iter_mut().for_each(|x| x[..6].fill(0)), Abort::Square),
        (9, |_, r| r[0].fill(0xff), Abort::Engine(Engine::Form)),
        (COMMIT, false_tag, Abort::Column),
        (14, |p, _| by(Some(0), || p.hosts[0].signer.retire(0)).expect("a block"), Abort::State),
        (PROVE, |_, r| flip(&mut r[..1], 20, 1), Abort::State),
        (PROVE, false_share, Abort::Nobody),
        (16, |_, r| flip(&mut r[..1], 12, 1), Abort::State),
        (16, |_, r| flip(r, -10, 1), Abort::LaneClass),
        (answer, |_, r| flip(&mut r[..1], 12, 1), Abort::Tag),
        (answer, |_, r| r[0].truncate(99), Abort::Form),
        (answer, |_, r| flip(&mut r[..1], -3, 1), Abort::Proof),
    ];
    if kind.tossed() {
        out.push((16, |_, r| flip(&mut r[..1], 130, 1), Abort::State));
        out.push((17, |_, r| flip(&mut r[..1], 200, 1), Abort::Opening));
    }
    out
}
