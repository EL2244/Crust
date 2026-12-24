//! What key generation and loads leave in freed blocks and in dead frames. The watch covers the calls of all parties, and the test keeps
//! its own copies of seeds, stores and host keys outside it.
mod common;
#[path = "support/watch.rs"]
mod watch;

use harness::seed::Seeds;
use rime_earned::groups::run;
use rime_earned::units::session;
use rime_earned::{Row, Signer, fixed_set, groups, pieces};
use watch::*;

const SEEDS: Seeds = Seeds::Run(3);

/// The bytes that all watched calls leave, and the secrets that they may not hold.
#[derive(Default)]
struct Desk {
    freed: Vec<u8>,
    secrets: Secrets,
}
impl Desk {
    fn run<T>(&mut self, call: impl FnOnce() -> T) -> T {
        let (x, more) = searched(call);
        self.freed.extend(more);
        x
    }
    /// Lists each half of a long value apart, and the expanded forms of the seeds of lasting keys.
    fn list(&mut self, named: Secrets) {
        for (name, x) in named {
            match name {
                "identity seed" => self.identity(x[..].try_into().unwrap()),
                "dz" => self.kem(x[..].try_into().unwrap()),
                _ => self.secrets.extend(x.chunks(32).filter(|x| *x != [0; 32]).map(|x| (name, x.to_vec()))),
            }
        }
    }
    /// Lists the keys that party number i, from 0, forms and keeps at its load, and drops them under the watch.
    fn loaded(&mut self, s: Signer, i: usize) {
        let (n, first) = (s.group().row().parties(), s.group().row().first_party());
        for other in (0..n).filter(|&l| l != i) {
            let [own, pair] = session::keys(&s, first + other as u16);
            self.list(vec![("own key", own), ("pair key of signing", pair)]);
        }
        self.list(session::stored(&s).into_iter().map(|(name, x)| (name, x[..32].to_vec())).collect());
        self.run(|| drop(s));
    }
    fn identity(&mut self, seed: &[u8; 32]) {
        let (mut pk, mut sk) = (vec![0; 2592], vec![0; 4896]);
        assert!(mldsa::keygen(mldsa::Set::MlDsa87, seed, &mut pk, &mut sk));
        let at = [("K", 32), ("s1", 128), ("s2", 800), ("t0", 1568)];
        self.secrets.extend(at.map(|(name, at)| (name, sk[at..at + 32].to_vec())));
        self.secrets.push(("identity seed", seed.to_vec()));
    }
    fn kem(&mut self, dz: &[u8; 64]) {
        let dk = kem::expanded_key(kem::Set::MlKem1024, dz);
        let pair = |b: &[u8]| {
            [u16::from(b[0]) | u16::from(b[1] & 15) << 8, u16::from(b[1] >> 4) | u16::from(b[2]) << 4]
        };
        let values = dk[..24].chunks(3).flat_map(pair).flat_map(u16::to_le_bytes).collect();
        self.secrets.extend([("d", dz[..32].to_vec()), ("z", dz[32..].to_vec())]);
        self.secrets.extend([("dk", dk[..32].to_vec()), ("dk", values)]);
    }
    /// Asks that no secret stands in the freed bytes, that these names are listed, and that the search finds each
    /// secret in a block that is dropped.
    fn clean(mut self, names: &[&str]) {
        self.secrets.sort();
        self.secrets.dedup();
        let search = Search::new(&self.secrets);
        assert_eq!(search.within(&self.freed).next(), None);
        assert!(!self.freed.is_empty());
        names.iter().for_each(|name| assert!(self.secrets.iter().any(|x| x.0 == *name), "{name}"));
        for x in &self.secrets {
            let dropped = watched(|| drop(std::hint::black_box(x.1.clone()))).2;
            assert!(x.1.len() >= 32 && search.within(&dropped).any(|name| name == x.0), "{}", x.0);
        }
    }
}
#[test]
fn the_search_sees_a_dead_frame() {
    #[inline(never)]
    fn leaves(x: &[u8]) {
        std::hint::black_box(&mut <[u8; 32]>::try_from(x).unwrap());
    }
    on_a_deep_stack(|| {
        let (secrets, mut w) = (vec![("frame", SEEDS.get::<32>("frame", 0, 0).to_vec())], Desk::default());
        w.run(|| leaves(&secrets[0].1));
        assert_eq!(found(&w.freed, &secrets), Some("frame"));
    });
}
fn words(x: &[i32]) -> Vec<u8> {
    x[..8].iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// The runs of a fixed set up to the last reply.
fn fixed_runs(
    w: &mut Desk,
    seeds: &[[u8; 32]],
    d: &[u8],
) -> (fixed_set::Relay, Vec<fixed_set::KeyGen>, Vec<Vec<u8>>) {
    use fixed_set::{KeyGen, Next};
    let (mut relay, mut runs, mut sent) = (fixed_set::Relay::new(d).unwrap(), Vec::new(), Vec::new());
    for (i, seed) in seeds.iter().enumerate() {
        let fresh = SEEDS.get("run", i, 0);
        let (k, out) = w.run(|| KeyGen::start(seed, d, &fresh).unwrap().release());
        runs.push(k);
        sent.push(out);
    }
    for _ in 0..3 {
        runs.iter().for_each(|k| w.list(rime_earned::units::keygen::secrets(k)));
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            let mut next = w.run(|| k.reply(reply).unwrap());
            while let Next::Check(search) = next {
                let tally = w.run(|| search.part(0, search.samples()));
                next = w.run(|| search.finish(vec![tally]).unwrap());
            }
            let Next::Round(next) = next else { panic!("a round") };
            let (k, out) = w.run(|| next.release());
            runs.push(k);
            sent.push(out);
        }
    }
    runs.iter().for_each(|k| w.list(rime_earned::units::keygen::secrets(k)));
    let replies = relay.round(&sent).unwrap();
    (relay, runs, replies)
}
#[test]
fn a_fixed_set_frees_no_seed_and_no_key() {
    on_a_deep_stack(|| {
        for row in [201, 202] {
            let (mut w, parties) =
                (Desk::default(), common::fixed::holders(&Row::find(row).unwrap(), SEEDS).unwrap());
            let (seeds, d) = (parties.iter().map(|p| p.seed).collect::<Vec<_>>(), &parties[0].description);
            let (_, twins, replies) = fixed_runs(&mut Desk::default(), &seeds, d);
            for (k, reply) in twins.into_iter().zip(&replies) {
                w.list(rime_earned::units::keygen::last_secrets(k, reply));
            }
            let (relay, runs, replies) = fixed_runs(&mut w, &seeds, d);
            let last = |(k, reply): (fixed_set::KeyGen, &Vec<u8>)| {
                let fixed_set::Next::Certified(done) = w.run(|| k.reply(reply).unwrap()) else {
                    panic!("the end")
                };
                w.run(|| done.release())
            };
            let sent: Vec<_> = runs.into_iter().zip(&replies).map(last).collect();
            let data = relay.finish(&sent).unwrap();
            for (i, seed) in seeds.iter().enumerate() {
                w.run(|| drop(fixed_set::identity_key(seed).unwrap()));
                let signer = w.run(|| fixed_set::recover(seed, d, &data).unwrap());
                let piece = session::stored(&signer).remove(0);
                let part = piece.1.chunks(4).map(|b| i32::from_ne_bytes(b.try_into().unwrap()) >> 10);
                let lifted = part.clone().flat_map(|v| v.rem_euclid(8_380_417).to_le_bytes()).collect();
                w.secrets.push(("key part", part.flat_map(i32::to_le_bytes).collect()));
                w.secrets.push(("key part mod q", lifted));
                w.list(vec![piece]);
                w.run(|| drop(signer));
                w.list(vec![("lasting seed", seed.to_vec())]);
                w.list(vec![("fresh bytes", SEEDS.get::<32>("run", i, 0).to_vec())]);
            }
            w.clean(&["role", "dk", "coins", "given", "pair key", "key of the piece", "pad of the box"]);
        }
    });
}

#[test]
fn replicated_pieces_free_no_seed_and_no_key() {
    use pieces::{KeyGen, Next, Relay, probe};
    on_a_deep_stack(|| {
        for row in [203, 204] {
            let (mut w, parties) =
                (Desk::default(), common::pieces::holders(&Row::find(row).unwrap(), SEEDS).unwrap());
            let d = &parties[0].description;
            let (mut relay, mut runs, mut sent, mut stores) =
                (Relay::new(d).unwrap(), vec![], vec![], vec![]);
            for (i, p) in parties.iter().enumerate() {
                let fresh = SEEDS.get("run", i, 0);
                let (k, out) = w.run(|| KeyGen::start(&p.seed, d, &fresh).unwrap().release());
                runs.push(k);
                sent.push(out);
                w.run(|| drop(pieces::enrol(&p.seed).unwrap()));
                w.list(vec![("lasting seed", p.seed.to_vec()), ("fresh bytes", fresh.to_vec())]);
            }
            let mut first = Vec::new();
            for _ in 0..7 {
                runs.iter().for_each(|k| w.list(probe::secrets(k)));
                let seed = |k| probe::secrets(k).into_iter().find(|x| x.0 == "seed").map(|x| x.1);
                first = runs.iter().map(seed).collect();
                let reply = relay.round(&std::mem::take(&mut sent)).unwrap();
                for k in std::mem::take(&mut runs) {
                    // A reply that fails (V2) gives the run back.
                    let Next::Back(k, _) = w.run(|| k.reply(&reply[1..]).unwrap()) else { panic!("the run") };
                    let done = match w.run(|| k.reply(&reply).unwrap()) {
                        Next::Round(next) => {
                            let (k, out) = w.run(|| next.release());
                            runs.push(k);
                            sent.push(out);
                            continue;
                        }
                        Next::Check(search) => {
                            let tally = w.run(|| search.part(0, search.samples()));
                            w.run(|| search.finish(vec![tally]).unwrap())
                        }
                        Next::Certified(done) => w.run(|| *done),
                        Next::Back(..) => panic!("a true reply"),
                    };
                    stores.push(done.store().to_vec());
                    sent.push(w.run(|| done.release()));
                }
            }
            let public = relay.finish(&sent).unwrap();
            for (i, (p, store)) in parties.iter().zip(&stores).enumerate() {
                let signer = w.run(|| pieces::load(&p.seed, d, store, &public.signatures).unwrap());
                w.loaded(signer, i);
                let pad =
                    first[i].iter().flatten().zip(&store[public.record.len() + 64..]).map(|(a, b)| a ^ b);
                w.list(vec![("pad of the box", pad.collect())]);
                w.list(vec![("box, mac or drawn", store[public.record.len() + 64..].to_vec())]);
            }
            w.clean(&["run", "dk", "coins", "seed", "pad", "mask", "piece", "sum of pieces", "image"]);
        }
    });
}

#[test]
fn a_run_on_groups_frees_no_seed_and_no_key() {
    use run::{KeyGen, Next, Relay, probe};
    on_a_deep_stack(|| {
        let (mut w, (own, d)) = (Desk::default(), common::runs::enrolled(&Row::find(206).unwrap(), SEEDS));
        let (mut relay, mut runs, mut sent, mut disks) = (Relay::new(&d).unwrap(), vec![], vec![], vec![]);
        let host_key = |i| SEEDS.get::<32>("guard", i, 0);
        for (i, seed) in own.iter().enumerate() {
            let (fresh, (identity, dz)) = (SEEDS.get("run", i, 0), probe::lasting(seed));
            let (k, out) = w.run(|| KeyGen::start(seed, &d, 1, &fresh).unwrap());
            runs.push(k);
            sent.push(out);
            w.run(|| drop(groups::enrol(seed).unwrap()));
            w.list(vec![("lasting seed", seed.to_vec()), ("fresh bytes", fresh.to_vec())]);
            w.list(vec![("identity seed", identity.to_vec()), ("dz", dz.to_vec())]);
            w.list(vec![("host key", host_key(i).to_vec())]);
        }
        let centres: Vec<_> = runs.iter().map(|k| probe::centre(k)).collect();
        for round in 1..5 {
            runs.iter().for_each(|k| w.list(probe::secrets(k)));
            for (k, centre) in runs.iter().zip(&centres).filter(|_| round == 3) {
                let part = probe::part(k, centre);
                let (image, point) = probe::bare(k, centre, 9);
                for x in [&part[0], &part[part.len() - 1]] {
                    w.list(vec![
                        ("part", words(x)),
                        ("part mod q", words(&x.map(|v| v.rem_euclid(8_380_417)))),
                    ]);
                }
                w.list(vec![("image", words(&image[0].map(|v| v as i32)))]);
                w.list(vec![("point", words(&point[0].map(|v| v as i32)))]);
            }
            let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
            if round == 4 {
                let kid = relay.record().unwrap().1;
                let keys = runs.iter().flat_map(|k| probe::pair_keys(k, &kid));
                w.list(keys.map(|x| ("pair key", x.to_vec())).collect());
            }
            for (i, k) in std::mem::take(&mut runs).into_iter().enumerate() {
                match w.run(|| k.reply(&replies[i]).unwrap()) {
                    Next::Round(k, out) => {
                        runs.push(k);
                        sent.push(out);
                    }
                    Next::Certified(done) => {
                        let key = host_key(i);
                        disks.push((*done.kid(), w.run(|| done.string(&key).unwrap().bytes().to_vec())));
                        sent.push(w.run(|| done.release()));
                    }
                }
            }
        }
        let certificate = relay.round(&sent).unwrap().swap_remove(0);
        for (i, (kid, string)) in disks.iter().enumerate() {
            let key = host_key(i);
            let signer = w.run(|| run::load(&d, kid, i as u16, string, &key, &certificate).unwrap());
            w.loaded(signer, i);
        }
        w.clean(&[
            "run", "dk", "root", "pad", "Sum", "mask", "derived", "Drawn", "guard", "share", "pair key",
        ]);
    });
}

#[test]
fn a_deal_frees_no_seed_and_no_key() {
    use groups::{Deal, Receiver, probe};
    on_a_deep_stack(|| {
        let (mut w, c) =
            (Desk::default(), common::groups::Committee::new(&Row::find(205).unwrap(), SEEDS, 1));
        let (d, mut receivers, mut asks) = (&c.description, vec![], vec![]);
        for (i, seed) in c.seeds.iter().enumerate() {
            let (fresh, (identity, dz)) = (SEEDS.get("link", i, 0), run::probe::lasting(seed));
            let (x, ask) = w.run(|| Receiver::start(seed, d, &fresh).unwrap());
            let (link, coin) = probe::of_receiver(&x, seed, &fresh);
            w.list(vec![("lasting seed", seed.to_vec()), ("fresh bytes", fresh.to_vec())]);
            w.list(vec![("identity seed", identity.to_vec()), ("dz", dz.to_vec()), ("dz", link.to_vec())]);
            w.list(vec![("coin of an ask", coin.to_vec())]);
            receivers.push(x);
            asks.push(ask);
        }
        let fresh = SEEDS.get("deal", 0, 0);
        w.run(|| drop(groups::dealer_key(&c.dealer).unwrap()));
        let deal = w.run(|| Deal::new(&c.dealer, d, &asks, &fresh).unwrap());
        w.list(vec![("seed of the dealer", c.dealer.to_vec()), ("fresh bytes", fresh.to_vec())]);
        w.list(vec![("identity seed", run::probe::lasting(&c.dealer).0.to_vec())]);
        w.list(probe::of_deal(&deal, &c.dealer, &fresh));
        let drawn = (0..asks.len()).map(|i| w.run(|| deal.drawn(i).unwrap())).collect();
        let dealt = w.run(|| deal.finish(drawn).unwrap());
        for (i, x) in receivers.into_iter().enumerate() {
            let key = SEEDS.get::<32>("guard", i, 0);
            // Bytes that the dealer did not sign leave the receiver as it was.
            let Err(groups::NotTaken::Stays(x, _)) = w.run(|| x.take(&dealt.parcels[i][1..], &key)) else {
                panic!("the receiver")
            };
            let taken = w.run(|| x.take(&dealt.parcels[i], &key)).ok().expect("a string");
            let signer = w.run(|| groups::load(d, &dealt.kid, i as u16, taken.string(), &key).unwrap());
            w.list(vec![("host key", key.to_vec())]);
            w.loaded(signer, i);
            w.run(|| drop(taken));
        }
        w.clean(&[
            "key of the deal",
            "coefficient",
            "key",
            "part",
            "centre",
            "pad",
            "shared key",
            "dk",
            "Drawn",
        ]);
    });
}
