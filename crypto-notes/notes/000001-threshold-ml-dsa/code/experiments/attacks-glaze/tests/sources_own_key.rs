//! The own key of a generated key, from what other parties hold (section 11 of specs/glaze.md, and steps 1 to 14 of
//! specs/glaze-keygen.md). It runs glaze-keygen at 5 of 7, and the reader never sees the run or the store of party 0.
use attacks_glaze::report;
use attacks_glaze::sources_uses::yes;
use glaze::list::{List, row};
use glaze_keygen::run::{KeyGen, Next, Relay};
use glaze_keygen::{Alone, store};
use harness::seed::fixed;
use mldsa::keccak::Xof;
use sets::{dealer, subsets};
use std::collections::BTreeMap;

#[allow(dead_code)]
#[path = "../../../glaze/keygen/src/sets.rs"]
mod sets;

/// The bytes of a record at 5 of 7, and of an encapsulation under ML-KEM-1024.
const RECORD: usize = 256 + 32 + 736 * 6;
const KEM: usize = 1568;

fn hk<const N: usize>(label: &str, parts: &[&[u8]]) -> [u8; N] {
    let (mut x, mut out) = (Xof::labelled(format!("glaze/{label}").as_bytes()), [0; N]);
    parts.iter().for_each(|p| x.absorb(p));
    x.finish().squeeze(&mut out);
    out
}

/// A run that passed: what each party drew from, its reply in round 2, its string on disk, and the own key of party 0.
struct Made {
    secrets: Vec<([u8; 64], [u8; 64])>,
    count: u32,
    parcels: Vec<Vec<u8>>,
    disks: Vec<Vec<u8>>,
    own: [u8; 32],
}

fn generate(sets: &[u32], count: u32) -> Option<Made> {
    let list = List::new(&row(1).unwrap(), &[1], sets).unwrap();
    let draw =
        |i: u64| (fixed("attacks-glaze/lasting", i), fixed("attacks-glaze/run", 8 * u64::from(count) + i));
    let secrets = Vec::from_iter((0..7).map(draw));
    let description =
        store::describe(&list, 192, &Vec::from_iter(secrets.iter().map(|s| store::enrol(&s.0)))).unwrap();
    let start =
        |(i, s): (usize, &([u8; 64], [u8; 64]))| KeyGen::start(&s.0, i, &description, count, &s.1).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = secrets.iter().enumerate().map(start).unzip();
    let (mut relay, mut parcels, mut disks) = (Relay::new(&description).unwrap(), Vec::new(), Vec::new());
    for round in 0..4 {
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            match k.reply(reply, &Alone).ok()? {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify { stored, message, .. } => (disks.push(stored.to_vec()), sent.push(message)).0,
            }
        }
        if round == 0 {
            parcels = replies;
        }
    }
    let kid = store::kid(&disks[0][2..2 + RECORD]);
    let loaded = store::load(&description, (&kid, 0), &disks[0], &relay.round(&sent).unwrap()[0]).unwrap();
    let own = loaded.keys(&[(1, &[0, 1, 2, 3, 4])], &Alone).unwrap()[0].pairs[0];
    Some(Made { secrets, count, parcels, disks, own })
}

/// The seeds that the reader has, by holder set.
type Seeds = BTreeMap<u32, [u8; 32]>;

fn held(j: usize) -> Vec<u32> {
    subsets(7, 3).into_iter().filter(|h| h >> j & 1 == 1).collect()
}

impl Made {
    fn record(&self) -> &[u8] {
        &self.disks[1][2..2 + RECORD]
    }

    /// The seeds in the store of party j, where all sets serve.
    fn stored(&self, j: usize, seeds: &mut Seeds) {
        let body = &self.disks[j][2 + RECORD + 32 * 6..];
        seeds.extend(held(j).into_iter().zip(body.as_chunks().0.iter().copied()));
    }

    /// The seeds in the run of party j: those that it deals, and those in the parcels that it got.
    fn in_run(&self, j: usize, seeds: &mut Seeds) {
        let ((lasting, fresh), did, me) = (&self.secrets[j], &self.record()[..64], (j as u16).to_le_bytes());
        let run: [u8; 64] = hk("key-run", &[lasting, did, &me, &self.count.to_le_bytes(), fresh]);
        for (x, h) in held(j).into_iter().enumerate().filter(|(_, h)| dealer(7, *h) == j) {
            seeds.insert(h, hk("key-draw", &[&run, &[1], &(x as u32).to_le_bytes()]));
        }
        let (cms, mut rest) = self.parcels[j].split_at(64 * 7);
        for l in (0..7).filter(|&l| l != j) {
            let from = Vec::from_iter(held(j).into_iter().filter(|&h| dealer(7, h) == l));
            let (ct, sealed) = (&rest[..KEM], &rest[KEM..KEM + 32 * from.len()]);
            let ss = kem::decapsulate(kem::Set::MlKem1024, &hk("enrol-kem", &[lasting]), ct).unwrap();
            let pad: [u8; 32 * 5] =
                hk("key-pad", &[did, &(l as u16).to_le_bytes(), &me, &cms[64 * l..64 * l + 64], ct, &ss[..]]);
            for (at, h) in from.iter().enumerate() {
                seeds.insert(*h, std::array::from_fn(|b| sealed[32 * at + b] ^ pad[32 * at + b]));
            }
            rest = &rest[KEM + sealed.len() + 32..];
        }
    }

    /// The pair key of 0 and j: from the store of j, or from the seeds of all holder sets with both.
    fn pair(&self, j: usize, stores: &[usize], seeds: &Seeds) -> Option<[u8; 32]> {
        if stores.contains(&j) {
            return self.disks[j][2 + RECORD..][..32].try_into().ok();
        }
        let (both, sid) = ((1u64 | 1 << j).to_le_bytes(), &self.record()[64..128]);
        let shared = held(0).into_iter().filter(|h| h >> j & 1 == 1).map(|h| seeds.get(&h).copied());
        let root: [u8; 64] = hk("key-root", &[sid, &both, &shared.collect::<Option<Vec<_>>>()?.concat()]);
        Some(hk("key-pair", &[&store::kid(self.record()), &both, &root]))
    }

    fn reads(&self, stores: &[usize], with_seeds: bool, runs: &[usize]) -> String {
        let mut seeds = Seeds::new();
        stores.iter().filter(|_| with_seeds).for_each(|&j| self.stored(j, &mut seeds));
        runs.iter().for_each(|&j| self.in_run(j, &mut seeds));
        let pairs = Vec::from_iter((1..7).filter_map(|j| self.pair(j, stores, &seeds)));
        let own: [u8; 32] = hk("key-own", &[&store::kid(self.record()), &[0, 0], &pairs.concat()]);
        format!("pair keys {} of 6, own key {}", pairs.len(), yes(own == self.own))
    }
}

#[test]
fn a_generated_own_key() {
    let made = |sets: &[u32]| (1..5).find_map(|count| generate(sets, count)).unwrap();
    let (listed, all) = (made(&[0b11111]), made(&[]));
    let own = "pair keys 6 of 6, own key yes";
    report(
        "one listed set, the stores of all six others",
        &listed.reads(&[1, 2, 3, 4, 5, 6], false, &[]),
        own,
    );
    report(
        "one listed set, five stores",
        &listed.reads(&[1, 2, 3, 4, 5], false, &[]),
        "pair keys 5 of 6, own key no",
    );
    report("one listed set, five runs", &listed.reads(&[], false, &[1, 2, 3, 4, 5]), own);
    report(
        "one listed set, four runs",
        &listed.reads(&[], false, &[1, 2, 3, 4]),
        "pair keys 4 of 6, own key no",
    );
    report("all sets, five stores", &all.reads(&[2, 3, 4, 5, 6], true, &[]), own);
    report("all sets, four stores", &all.reads(&[2, 3, 4, 5], true, &[]), "pair keys 4 of 6, own key no");
}
