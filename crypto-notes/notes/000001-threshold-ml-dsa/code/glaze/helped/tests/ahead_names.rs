//! With helpers ahead, nonces and scores read the draws that the specification names, and the coordinator keeps to
//! its own pool.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod rig;
use glaze::draw::Draw;
use glaze_helped::{Abort, nonce};
use harness::seed::Seeds;
use mldsa::ring;
use pingo::hash::number;
use pingo::names::{self, SD};
use pingo::{hash, latent, score, seeds, stream, wire};
use rig::{CTX, MSG, Rig, Step, shape, small};

/// Commit builds each nonce on the latent that Score reads, and on the rest in the set of signers.
#[test]
fn nonces_and_scores_read_latent_and_rest() {
    let (mut rig, place, b) = (Rig::at(true, Step::Commit), 1, 3);
    let (key, [pid, _, tr]) = (rig.keys[place].clone(), rig.c.names().map(|x| *x));
    let (g, i, turn) = (key.group(), key.party(), key.turns()[0].as_ref().unwrap());
    let draw = |e: u8, x: [u8; 32]| {
        Draw::new("pingo/draw", &[&key.links()[i], &pid, &number(b), &number(i), &[e], &x])
    };
    let mut fix = draw(4, draw(3, rig.seeds.get("roots", i, 0)).key());
    let (mut r, mut sd, mut latents) = (draw(5, rig.seeds.get("commit", i, b as u64)), [0; SD], Vec::new());
    r.fill(&mut sd);
    let (cm, mut cells) = names::commit(&names::input(&pid, &[b, i]), &sd, 2);
    for k in 0..2 {
        let (fixed, _) = (latent::fix(&mut fix), fix.key());
        latents.push(latent::draw(&mut r, &fixed, &latent::twist(&tr, b, k, i)));
        let samplers = nonce::Samplers::new(&g.d.row);
        let built = nonce::build(&mut r, &samplers, &g.public, &turn.shape, &latents[k].g[..256]);
        let own = cells[1536 * k..].iter_mut().zip(built.cells.as_flattened());
        own.for_each(|(x, &y)| *x = (*x + y as u32) & 1023);
    }
    let mut sent = cm.to_vec();
    wire::pack(&cells, 10, &mut sent);
    rig.block(b);
    rig.next().unwrap();
    assert!(rig.sent[place] == sent);
    rig.until(Step::Prove).unwrap();
    let score_sent = rig.sent[place][..2].to_vec();
    rig.next().unwrap();
    let c = names::challenge(&rig.asks[0][4..52]).1;
    let mut r = draw(7, rig.seeds.get("score", i, b as u64));
    let n = score::rounded(&mut r, &g.d, &turn.shape.kappa, &c, &latents[0]).unwrap();
    let mask = seeds::mask_of(&key.seeds().bit_sums(&names::input(&pid, &[b]), 3, place, 1)[0]);
    assert_eq!(score_sent, ((n as u16).wrapping_sub(mask) & 8191).to_le_bytes());
}

#[test]
fn the_coordinator_takes_no_block_of_another_pool() {
    let mut other = Rig::on(small(), shape(true), Seeds::Fixed("another pool"));
    other.until(Step::Commit).unwrap();
    let mut rig = Rig::at(true, Step::Commit);
    rig.next().unwrap();
    let block = || rig.c.committed(0, &rig.sent).unwrap();
    assert_eq!(other.c.reveal(block(), CTX, MSG).err(), Some(Abort::Refused));
    assert!(rig.c.reveal(block(), CTX, MSG).is_ok());
    for step in [Step::Reveal, Step::Score, Step::Prove, Step::Coin, Step::Second, Step::Open, Step::Answer] {
        let mut rig = Rig::at(true, step);
        let sent: Vec<_> = (0..3).map(|p| rig.ask(p).unwrap()).collect();
        let mut s = rig.session.take().unwrap();
        let mut call = |c: &glaze_helped::ahead::Coordinator| match step {
            Step::Reveal => c.revealed(&mut s, &sent).err(),
            Step::Score => c.scored(&mut s, &sent, 0).err(),
            Step::Prove => c.proved(&mut s, &sent).err(),
            Step::Coin => c.coined(&mut s, &sent).err(),
            Step::Second => c.folded(&mut s, &sent).err(),
            Step::Open => c.opened(&mut s, &sent).err(),
            _ => None,
        };
        if step == Step::Answer {
            assert_eq!(other.c.answered(s, &sent).err(), Some(Abort::Refused));
        } else {
            assert_eq!((call(&other.c), call(&rig.c)), (Some(Abort::Refused), None));
        }
    }
}

/// Less its masks on the last view, its lock and c times its share, a response is a short nonce, and it needs both.
#[test]
fn a_response_lies_under_masks_and_lock() {
    for coin in [false, true] {
        let mut rig = Rig::at(coin, if coin { Step::Coin } else { Step::Open });
        let c = names::challenge(&rig.asks[0][4..52]).0;
        rig.until(Step::Answer).unwrap();
        let (reply, key, vw) = (rig.ask(0).unwrap(), &rig.keys[0], *rig.session.as_ref().unwrap().view());
        let (i, stream) = (key.party(), |label, j: usize| {
            stream::one(label, &key.links()[j], 1 << key.party() | 1 << j, &vw)
        });
        let (xi, mut twin) = (hash::field(&mut stream("pingo/helped-key-p", i)), [0; 32]);
        stream("pingo/helped-key-l", i).squeeze(&mut twin);
        let largest = |masks: &[usize], locked: bool| {
            let values = wire::unpack(&reply[192..], 23, 1280).unwrap();
            let mut z: Vec<[u32; 256]> = values.chunks(256).map(|p| p.try_into().unwrap()).collect();
            masks.iter().for_each(|&j| names::shift(&mut stream("pingo/mask", j), false, &mut z));
            if locked {
                let mut lock = hash::xof("pingo/helped-lock", &[&vw, &number(i), &xi.encode(), &twin]);
                names::shift(&mut lock, false, &mut z);
            }
            let share = &key.turns()[0].as_ref().unwrap().share;
            (0..5).for_each(|l| ring::sub_assign(&mut z[l], &ring::multiply(&c, &share[l])));
            ring::vector_norm(&z, 5)
        };
        assert!(largest(&[3, 4], true) < 1 << 19);
        assert!(
            [largest(&[3], true), largest(&[], true), largest(&[3, 4], false)].iter().all(|&x| x > 1 << 21)
        );
    }
}

/// Parts of the coin sum to z, and none is a bare point.
#[test]
fn parts_of_the_coin_lie_under_pads() {
    let mut rig = Rig::at(true, Step::Coin);
    let name = names::input(rig.c.names()[0], &[0]);
    let bare = |a: usize| seeds::lagrange(3)[a] * small()[a].seeds().common("pingo/helped-first-coin", &name);
    rig.next().unwrap();
    assert_eq!(rig.asks[0][2..], (bare(0) + bare(1) + bare(2)).encode());
    assert!((0..3).all(|a| rig.sent[a] != bare(a).encode()));
}

/// A deposit that the coordinator cannot read leaves it with no ready pool.
#[test]
fn a_refused_deposit_readies_no_block() {
    let mut rig = Rig::at(false, Step::Echo);
    let mut sent: Vec<_> = (0..5).map(|p| rig.ask(p).unwrap()).collect();
    let commitments = vec![vec![0; 64 + 2 * 1920]; 3];
    let kept = sent[4][96..128].to_vec();
    sent[4][96..128].fill(255);
    assert_eq!(rig.c.echoed(&sent).err(), Some(Abort::Malformed));
    assert_eq!(rig.c.committed(0, &commitments).err(), Some(Abort::Refused));
    sent[4][96..128].copy_from_slice(&kept);
    assert!(rig.c.echoed(&sent).is_ok() && rig.c.committed(0, &commitments).is_ok());
}

/// These calls of the coordinator come too early or twice and are refused. Some steps do not test the order.
#[test]
fn the_coordinator_keeps_its_order() {
    let (refused, keys) = (Some(Abort::Refused), small());
    let new =
        glaze_helped::ahead::Coordinator::new(keys[0].group().clone(), &rig::SET, &rig::SIGNERS, shape(true));
    let mut c = new.unwrap().0;
    assert!(c.engines(&[]).err() == refused && c.rooted(&[]).err() == refused);
    assert!(c.echoed(&vec![Vec::new(); 5]).err() == refused && c.committed(0, &[]).err() == refused);
    let mut rig = Rig::at(true, Step::Roots);
    assert_eq!(rig.c.engines(&rig.sent).err(), refused);
    rig.until(Step::Reveal).unwrap();
    let (mut s, scores, parts) = (rig.session.take().unwrap(), vec![vec![0; 4]; 3], vec![vec![0; 64]; 3]);
    assert!(
        rig.c.scored(&mut s, &scores, 0).err() == refused && rig.c.opened(&mut s, &parts).err() == refused
    );
    rig.session = Some(s);
    rig.until(Step::Coin).unwrap();
    assert_eq!(rig.c.opened(rig.session.as_mut().unwrap(), &parts).err(), refused);
    rig.until(Step::Answer).unwrap();
    assert_eq!(rig.c.opened(rig.session.as_mut().unwrap(), &parts).err(), refused);
    assert_eq!(rig.signs(), Ok(true));
}
