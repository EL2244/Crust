//! Values of keys, noise, hand pads and seals beside a second forming from the text of the specification.
#![cfg(feature = "lab")]
mod common;

use common::clear::check;
use common::{World, forms, keys};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::hash::{self, Key};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::name::Request;
use seed_engine::prime::Six;
use serac::coordinator::Want;
use serac::deposits::{Both, Places};
use serac::key::{GROUP_BYTES, Share};
use serac::keygen::Host;
use serac::noise::Noise;
use serac::profile::Profile;
use serac::{Party, dealer, rule};
use std::cell::RefCell;
use std::rc::Rc;

const SEEDS: Seeds = Seeds::Fixed("labels");

fn both_kinds() -> Vec<Profile> {
    [forms(2, 3, 1, 2), forms(3, 4, 1, 2)].concat()
}

fn sealed(p: &Profile) -> bool {
    p.encode()[4] > 128
}

fn generated(p: &Profile) -> World {
    World::generated(&mut Meter::new(p.cores.n), p, Long::Aes, SEEDS).unwrap()
}

fn layer(w: &World, j: usize, l: usize) -> Key {
    let mut key = [0; 32];
    w.parties[j].secrets().1.pair(l, "serac/layer", &[&w.parties[j].group().kid], &mut key);
    key
}

/// Whether a stored share ends with the digest of its other bytes and of the end of the stored keys.
fn ends_on(share: &Share, keys: &Keys) -> bool {
    let (share, keys) = (share.encode(), keys.encode());
    let (rest, end) = share.split_at(share.len() - 64);
    *end == hash::digest("serac/keys", &[rest, &keys[keys.len() - 64..]])
}

#[test]
fn a_deal_and_its_shares() {
    for (t, n) in [(2, 3), (3, 4)] {
        let p = Profile::row(t, n, 1, 2).unwrap();
        let (keys, known) = (keys::set_up(&p, Long::Aes, SEEDS), keys::known(&p));
        let holders = hash::digest("seed-engine/holders", &[&known.kems.concat()]);
        let deal =
            |i| dealer::deal(&p, &keys[0].terms, &known.kems, (&keys[0].name, &[9; 64]), &[i; 64]).ok();
        let (fresh, strings) = (1..5).find_map(|i| Some(([i; 64], deal(i)?))).unwrap();
        let take = |j: usize| dealer::take(&known, &[], &keys[j], &strings[j], &[j as u8; 32]).unwrap();
        let shares: Vec<_> = (0..n).map(take).collect();
        let mut s =
            hash::oracle("serac/deal", &[&fresh, &p.encode(), &holders, &keys[0].name, &known.dealer]);
        let (mut small, mut byte, mut rho, mut salt) = (Vec::new(), [0], [0; 32], [0; 64]);
        while small.len() < 11 * 256 {
            s.squeeze(&mut byte);
            small.extend((byte[0] & 15 < 9).then_some(4 - (byte[0] & 15) as i32));
        }
        s.squeeze(&mut rho);
        s.squeeze(&mut salt);
        assert!(check(&shares).s == small);
        for (j, share) in shares.iter().enumerate() {
            let (body, end) = strings[j].split_at(strings[j].len() - 64);
            let names = [&p.encode()[..], &holders, &keys[0].name, &salt, &rho].concat();
            assert!(body.starts_with(&names) && *end == hash::digest("serac/string", &[body]));
            let kid = hash::digest("serac/dealt", &[&known.dealer, &body[..GROUP_BYTES]]);
            let own =
                hash::digest("serac/own", &[&[j as u8; 32], &kid, &[j as u8], &body[GROUP_BYTES + 1..]]);
            assert!(share.group().kid == kid && share.encode()[GROUP_BYTES + 1..][..32] == own[..32]);
            assert!(ends_on(share, &keys[j]) && !ends_on(share, &keys[(j + 1) % n]));
            let handed = hash::digest("serac/handed", &[&kid, &[j as u8], &body[GROUP_BYTES + 1..]]);
            assert!(*dealer::handed(share) == handed);
        }
    }
}

/// Holders join only a request that names the digest of their salts.
#[test]
fn a_key_generation_and_its_shares() {
    for p in both_kinds() {
        let w = generated(&p);
        let mut host = Host::new(&p, &w.terms, &w.setup).unwrap();
        let request = Request::decode(&host.round(&vec![vec![0; 64]; p.cores.n]).unwrap()[0]).unwrap();
        assert_eq!(request.kid, hash::digest("serac/profile", &[&p.encode(), &w.terms.encode()]));
        assert!(w.parties.iter().map(Party::secrets).all(|(share, keys)| ends_on(share, keys)));
        #[cfg(feature = "sealed")]
        for (j, (share, keys)) in w.parties.iter().map(Party::secrets).enumerate() {
            let b = share.encode();
            let parts = [&b[..GROUP_BYTES], &[j as u8], &b[GROUP_BYTES + 33..b.len() - 129]];
            let own = keys.own(&hash::digest("serac/own-of", &parts));
            assert_eq!(own.is_some_and(|own| own[..] == b[GROUP_BYTES + 1..][..32]), p.sealed);
        }
    }
}

#[test]
fn the_seed_of_the_noise() {
    for p in both_kinds() {
        let (mut w, mut m) = (generated(&p), Meter::new(p.cores.n));
        w.batch(&mut m, Want::Kits, 8).unwrap();
        w.batch(&mut m, Want::Nonces, 4).unwrap();
        let salts = w.salts(&mut m, Want::Attempts).unwrap();
        let request = w.coordinator.request(Want::Attempts, 4, &salts).unwrap();
        let join = |(j, p): (usize, &mut Party)| p.join(&[j as u8; 48], &request).unwrap();
        let mut sent: Vec<_> = w.parties.iter_mut().enumerate().map(join).collect();
        loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            let step = |(p, b): (&mut Party, &Vec<u8>)| if last { p.verdict(b) } else { p.step(b) }.unwrap();
            sent = w.parties.iter_mut().zip(&replies).map(step).collect();
            if last {
                break w.coordinator.passed(&sent).unwrap();
            }
        }
        let (rid, ready) = (Request::decode(&request).unwrap().name(&[]), w.coordinator.ready());
        assert!(ready.len() > 1);
        for ((of, names), &j) in ready.iter().flat_map(|x| w.signers.iter().map(move |j| (x, j))) {
            let (party, me, a) = (&w.parties[j], j as u8, of.1 as u8);
            let mut seed = hash::digest("serac/noise", &[&[me; 48], party.own(), &[me], &rid, &[a]]);
            if sealed(&p) {
                hash::prf(party.own(), "serac/seed", &[&party.group().kid, &rid, &[me, a]])
                    .squeeze(&mut seed);
            }
            let (mut y, mut low) = (Vec::new(), Vec::new());
            Noise::new(&p).draw(&seed, &party.nonce(&names[0]).unwrap().share, &mut y, &mut low);
            assert!(y == party.attempt(*of).unwrap().0.y);
        }
    }
}

/// What the last helper deposits for a pool of two kits and for a batch of two nonces.
fn deposits(p: &Profile, without: u64) -> (World, Vec<u8>) {
    let (mut w, mut out, helper) = (generated(p), Vec::new(), p.cores.n - p.t - 1);
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    for want in [Want::Kits, Want::Nonces] {
        let (last, mut m) = (Rc::new(RefCell::new(Vec::new())), Meter::new(p.cores.n));
        let seen = last.clone();
        m.tamper(move |hop, bytes| {
            if hop.party == helper && hop.from_party {
                seen.replace(bytes.clone());
            }
            Some(bytes)
        });
        w.batch(&mut m, want, 2).unwrap();
        out.extend(last.take());
    }
    (w, out)
}

/// A deposit is the one of a run with no pads, plus the pads toward all signers.
#[test]
fn the_hand_pads_of_a_run() {
    for p in [forms(2, 3, 1, 2), forms(3, 5, 2, 2)].concat() {
        let ((w, padded), bare) = (deposits(&p, 0), deposits(&p, rule::HANDS).1);
        let ((nonces, kits), helper) = (w.coordinator.free(0), p.cores.n - p.t - 1);
        let (kid, pool, batch) = (w.parties[0].group().kid, kits[0].batch, nonces[0].batch);
        let (mut want, mut at) = (Vec::new(), 0);
        for (places, batch, kind, index) in [
            (Places::Pool, [0; 64], 0, 0),
            (Places::Kit(0), [0; 64], 1, 0),
            (Places::Kit(1), [0; 64], 1, 1),
            (Places::Nonce(batch, 0), batch, 2, 0),
            (Places::Nonce(batch, 1), batch, 2, 1),
        ] {
            let mut x = Both::zeros(places.sizes(p.t));
            x.add(&bare[at..at + places.bytes(p.t)]).unwrap();
            at += places.bytes(p.t);
            for &l in &w.signers {
                let first = if sealed(&p) { &kid[..] } else { &[] };
                let input = [first, &pool, &batch, &[helper as u8, l as u8, kind, index, 0]].concat();
                let labels =
                    [["serac/hand-p", "serac/hand-k"], ["serac/sealed-hand-p", "serac/sealed-hand-k"]];
                let [mut s, mut t] =
                    labels[sealed(&p) as usize].map(|name| hash::prf(&layer(&w, helper, l), name, &[&input]));
                x.p.iter_mut().for_each(|x| *x = x.plus(&Six::draw(&mut s)));
                x.k.iter_mut().for_each(|x| *x = x.plus(&K::draw(&mut t)));
            }
            x.encode(&mut want);
        }
        assert!(want == padded && want != bare);
    }
}

/// The streams that the text gives take off what the coordinator takes off.
#[cfg(feature = "sealed")]
#[test]
fn the_seals_on_the_top_and_the_stages() {
    use common::hand::{answers, set, until};
    for (t, n, f) in [(3, 4, 1), (5, 5, 2)] {
        let p = Profile::row(t, n, f, 2).unwrap().sealed();
        let (mut w, limits) = (generated(&p), serac::view::Limits::new(&p));
        w.coordinator.look_ahead = false;
        let (kid, signers) = (w.parties[0].group().kid, set(&w.signers));
        for step in 0..3 {
            let entries = until(&mut w, b"m", step).unwrap();
            let (d, sent) = (w.coordinator.current().unwrap().2, answers(&mut w, b"m", &entries).unwrap());
            let plain = serac::sealed::open(&limits, (signers, &d), step, &sent);
            for (at, &j) in w.signers.iter().enumerate() {
                let tag = |&l: &usize| {
                    hash::short(
                        &layer(&w, j, l),
                        "serac/seal-tag",
                        &[&kid, &d, &[step as u8, l as u8, j as u8]],
                    )
                };
                let tags: Vec<_> = w.signers.iter().filter(|l| **l != j).flat_map(tag).collect();
                let mut pad = vec![0; sent[at].len() - tags.len()];
                let head = [&signers.to_le_bytes()[..], &[step as u8, j as u8]].concat();
                hash::oracle("serac/seal", &[&head, &d, &tags]).squeeze(&mut pad);
                let open: Vec<_> = pad.iter().zip(&sent[at]).map(|(a, b)| a ^ b).collect();
                assert!(open == plain[at] && !sent[at].starts_with(&open));
            }
            w.parties.iter_mut().for_each(Party::withdraw);
        }
    }
}
