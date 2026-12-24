//! Plays by falls. Signers 0 and 1 stand at first and the others are corrupt. A fall hands out all that a signer holds.
//! Each play succeeds in the bound form and fails in the late form, and a twin shows what the late form still lets pass.
#[allow(dead_code)]
mod common;
use common::bound::{self, Desk};
use glaze::params::Q;
use glaze_joined::bound::coordinator::{Block, sums};
use glaze_joined::bound::{GATE, Gate, branch, gate, link, revealed, seal};
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::keys::Key;
use glaze_joined::sign::Abort;
use glaze_joined::wire::{self, Digest, HEAD};
use glaze_joined::{late, toss};

const FORMS: [Form; 2] = [Form { kind: BOUND, level: 192 }, Form { kind: LATE, level: 192 }];
const M: &[u8] = b"a message";

fn ungated(request: &[u8]) -> Vec<u8> {
    [&request[..HEAD], &request[HEAD + GATE..]].concat()
}

/// The node of Reveal.
fn node(d: &Desk, request: &[u8], message: &[u8]) -> Digest {
    let digests = wire::arrays::<64>(&request[HEAD..]);
    let mu = glaze::fips::mu(&d.group.public, message);
    revealed(&d.pool.trunk, request[8] as usize, &mu, &wire::bound(&digests[..5], &digests[5]))
}

/// The sum of the gates of these parties toward the holder of the key.
fn toward(key: &Key, node: &Digest, from: &[usize]) -> Gate {
    let mut sum = [0; GATE];
    for &j in from {
        let one = gate(&link(&key.pairs[j], &key.group, j, key.id), node, j, key.id);
        sum.iter_mut().zip(one).for_each(|(x, y)| *x ^= y);
    }
    sum
}

/// The reply that the holder of a fallen signer's keys makes on a node.
fn forged(d: &Desk, party: usize, node: &Digest, reply: &[u8]) -> Vec<u8> {
    let (key, others) = (d.signers[party].key(), Vec::from_iter((0..5).filter(|&j| j != party)));
    let to = |&j: &usize| gate(&link(&key.pairs[j], &key.group, j, party), node, party, j);
    let mut sealed = reply.to_vec();
    seal(&d.group.digest, &key.set, node, party, &toward(key, node, &others), &mut sealed);
    [others.iter().flat_map(to).collect(), sealed].concat()
}

fn opened(d: &Desk, party: usize, node: &Digest, key: &Gate, reply: &[u8]) -> Vec<u8> {
    let mut out = reply[4 * GATE..].to_vec();
    seal(&d.group.digest, &d.pool.plain.set, node, party, key, &mut out);
    out
}

/// The cells of attempt 0 in a reply to Commit, once the seed has opened.
fn cells(d: &Desk, party: usize, committed: &[u8], seed: &[u8]) -> Vec<i64> {
    let pad = wire::cell_pad(&toss::context(&d.pool.plain.sid, party, 0), seed, 0, 2048, 11);
    let padded = wire::unpack_bits(&committed[64..64 + 2816], 11, 2048).expect("cells");
    (0..2048).map(|x| (padded[x] as i64 - pad[x] as i64) & 2047).collect()
}

/// The count of places at which the cells, less the veil, fit the nonce: they lie near the image of its first part.
fn fits(d: &Desk, party: usize, cells: &[i64], veil: &[[i64; 256]]) -> usize {
    let mut y = d.signers[party].plain().nonce(0, 0).expect("a nonce");
    y.resize(15, [0; 256]);
    let (image, width) = (d.group.public.image(&y), d.group.follows.score.cell);
    let off = |x: usize| cells[x] * width - veil[x / 256][x % 256] - image[x / 256][x % 256] as i64;
    (0..2048).filter(|&x| (off(x) + (1 << 17)).rem_euclid(Q) < 1 << 18).count()
}

/// The veil of signer 0 from its keys with these parties alone.
fn veil_with(d: &Desk, known: &[usize]) -> Vec<[i64; 256]> {
    let (key, mut part) = (d.signers[0].key(), Key::empty(0));
    (part.pairs, part.set) = (key.pairs.clone(), known.to_vec());
    late::veil(&part, &d.pool.plain.sid, 0, 0, 8).to_vec()
}

/// The opened cells of one signer fix its nonce in the bound form. In the late form they do so only once all others
/// have fallen, so a signer's nonce stays free until then.
#[test]
fn cells_that_show_one_by_one() {
    for form in FORMS {
        let mut d = Desk::new(form, 1, "cells");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let seeds = d.reveal(&mut block, M).0;
        let at = node(&d, &block.reveal_request(), M);
        let seed = opened(&d, 0, &at, &sums(5, &seeds).expect("gates")[0], &seeds[0]);
        let shown = cells(&d, 0, &committed[0], &seed);
        let bare = fits(&d, 0, &shown, &[[0; 256]; 8]);
        if form.kind == BOUND {
            assert_eq!(bare, 2048);
            continue;
        }
        // One place in 32 fits by chance.
        assert!(bare < 128 && fits(&d, 0, &shown, &veil_with(&d, &[2, 3, 4])) < 128);
        assert_eq!(fits(&d, 0, &shown, &veil_with(&d, &[1, 2, 3, 4])), 2048, "after the fall of signer 1");
    }
}

/// A signer whose radius lies in the lowest shell falls when it has seen its challenge, and shortens its radius by
/// one. Its score moves by more than the slack allows, and signer 0 answers on it in the bound form alone.
#[test]
fn a_radius_moved_after_the_challenge() {
    for (form, step) in [(FORMS[0], -1024), (FORMS[1], -1024), (FORMS[1], 0)] {
        let mut d = Desk::new(form, 16, "radius");
        let (group, pool) = (d.group.clone(), d.pool.clone());
        let played = (0..16).any(|b| {
            let committed = d.commit(b, 7);
            let mut block = Block::new(&group, &pool, b, &committed).expect("sums");
            let each = d.reveal(&mut block, M).1;
            let mut scores = d.score(&mut block, &each);
            let moved =
                |x: usize| Some((1 + x / 2, x % 2, d.signers[1 + x / 2].plain().moved(b, x % 2, step)?));
            let Some((fallen, k, (score, proof))) = (0..8).find_map(moved) else { return false };
            let scored = branch(&node(&d, &block.reveal_request(), M), 3, &ungated(&each[0]));
            let own = opened(&d, fallen, &scored, &sums(5, &scores).expect("gates")[fallen], &scores[fallen]);
            let mut own = wire::get_fps(&own, 2).expect("scores");
            assert_eq!((score - own[k]).centered().abs() > 2 * group.row.slack, step != 0);
            own[k] = score;
            scores[fallen] = forged(&d, fallen, &scored, &wire::put_fps(&own));
            assert!(block.take_scores(&scores) && block.passing().contains(&k));
            let call = block.prove_requests(k);
            let mut proofs =
                d.all(|i, s| if i == fallen { Ok(Vec::new()) } else { s.prove(&call[i]) }).unwrap();
            proofs[fallen] = forged(&d, fallen, &branch(&scored, 4, &ungated(&call[0])), &proof);
            let each = block.answer_requests(&proofs).expect("requests");
            let refused = form.kind == LATE && step != 0;
            assert_eq!(d.signers[0].answer(&each[0]).err(), refused.then_some(Abort::Proof));
            true
        });
        assert!(played);
    }
}

/// Signers 0 and 1 bind two messages, and neither seed opens. The fall of signer 1 opens the seed of signer 0 on its
/// own content, and on no other.
#[test]
fn a_split_content_and_then_a_fall() {
    let mut d = Desk::new(FORMS[1], 1, "split");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let request = Block::new(&group, &pool, 0, &committed).expect("sums").reveal_request();
    let one = bound::reveal(&mut d.signers[0], &request, M).expect("a seed");
    let other = bound::reveal(&mut d.signers[1], &request, b"another").expect("a seed");
    let (here, there, key) = (node(&d, &request, M), node(&d, &request, b"another"), d.signers[0].key());
    let opens = |node: &Digest, gates: Gate| {
        let seed = opened(&d, 0, node, &gates, &one);
        wire::pad_commit(&toss::context(&pool.plain.sid, 0, 0), &seed)[..] == committed[0][..64]
    };
    let sent = |node: &Digest| core::array::from_fn(|i| toward(key, node, &[2, 3, 4])[i] ^ other[i]);
    assert!(
        !opens(&here, toward(key, &here, &[2, 3, 4]))
            && !opens(&here, sent(&here))
            && !opens(&there, sent(&there))
    );
    assert!(
        opens(&here, toward(key, &here, &[1, 2, 3, 4])) && !opens(&there, toward(key, &there, &[1, 2, 3, 4]))
    );
}
