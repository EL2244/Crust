//! The set-up of the engine on seeds, with holder 0 and the relay corrupt. Holder 0 registers a long key, which holds a
//! key of its own for each place, so that the entries of the honest holders become a tail that only the digests read.
//! The adversary then plays all other holders toward each honest one. The crate tests the length of each key and that
//! of the joined keys, and either test stops this play.
use attacks_general::report;
use kem::Set::MlKem1024;
use seed_engine::hash::{self, Key};
use seed_engine::keys::{Long, Terms, sets};
use seed_engine::setup::{Setup, holders, kem_key, makers};

const KEM: usize = 1568;

/// The keys that the honest holder stores, and how many of them the adversary has formed, if the set-up ends.
fn play(n: usize, me: usize, long: bool) -> Option<(usize, usize)> {
    let (own, honest) = (|l: usize| [l as u8 + 1; 64], |l: usize| [l as u8 + 50; 64]);
    let first = Vec::from_iter((0..if long { n } else { 1 }).flat_map(|l| kem_key(&own(l))));
    let list = Vec::from_iter([first].into_iter().chain((1..n).map(|l| kem_key(&honest(l)))));
    let terms = Terms { n, f: 1, holders: holders(&list)?, long: Long::Aes, slots: 1 };
    let (setup, salt) = Setup::new(&terms, me, &list, &honest(me), &[me as u8 + 90; 64]).ok()?;
    let mut salts = vec![7; 64 * n];
    salts[64 * me..][..64].copy_from_slice(&salt);
    let name = hash::digest("seed-engine/setup-name", &[&terms.encode(), &list.concat(), &salts]);
    let (setup, sent) = setup.step(&salts).ok()?;
    let others = Vec::from_iter((0..n).filter(|&l| l != me));
    let ends = |l: usize| [me.min(l) as u8, me.max(l) as u8];
    let (mut reply, mut pairs) = (Vec::new(), vec![[0; 32]; n]);
    for (&l, ciphertext) in others.iter().zip(sent.chunks(KEM)) {
        let theirs = kem::decapsulate(MlKem1024, &own(l), ciphertext)?;
        let (made, ours) = kem::encapsulate(MlKem1024, &list[me], &[l as u8; 32])?;
        let (low, high) = if me < l { (&theirs, &ours) } else { (&ours, &theirs) };
        hash::oracle("seed-engine/setup-pair", &[&name, &ends(l), &low[..], &high[..]])
            .squeeze(&mut pairs[l]);
        reply.extend(made);
    }
    let stream = |l: usize, label: &str, part: &[u8]| hash::prf(&pairs[l], label, &[&name, &ends(l), part]);
    let setup = setup.step(&reply).ok()?.0;
    // The holder derives a key from a pair key or takes it under a pad. The adversary sends zeros, so that it is the pad.
    let seeds = sets(n, 1, 1 << me).into_iter().map(|lack| (lack, "setup"));
    let lacking =
        Vec::from_iter(seeds.chain(terms.covers_of(me).iter().map(|c| (!c & ((1 << n) - 1), "cover"))));
    let send = |l: usize| (l != me).then(|| stream(l, "seed-engine/setup-send", &[l as u8, me as u8]));
    let (mut pads, mut keys, mut padded) = (Vec::from_iter((0..n).map(send)), Vec::<Key>::new(), 0);
    for &(lack, kind) in &lacking {
        let ((maker, next), label, mut key) = (makers(n, lack), format!("seed-engine/{kind}-key"), [0; 32]);
        if maker == me || next == me {
            stream(maker + next - me, &label, &lack.to_le_bytes()).squeeze(&mut key);
        } else {
            pads[maker].as_mut()?.squeeze(&mut key);
            padded += 32;
        }
        keys.push(key);
    }
    let setup = setup.step(&vec![0; padded]).ok()?.0;
    let mut macs = vec![0; 32 * (n - 1)];
    for (&l, mac) in others.iter().zip(macs.chunks_mut(32)) {
        let mut both = mldsa::Xof::labelled(b"seed-engine/setup-both");
        for (&(lack, kind), key) in lacking.iter().zip(&keys).filter(|x| x.0.0 >> l & 1 == 0) {
            both.absorb(&hash::digest(
                &format!("seed-engine/{kind}-seed"),
                &[key, &name, &lack.to_le_bytes()],
            ));
        }
        stream(l, "seed-engine/setup-echo", &[&[l as u8, me as u8][..], &both.digest64()].concat())
            .squeeze(mac);
    }
    let stored = setup.finish(&macs).ok()?.encode();
    let formed = others.iter().map(|&l| &pairs[l]).chain(&keys);
    Some((n - 1 + keys.len(), formed.filter(|key| stored.windows(32).any(|w| w == *key)).count()))
}

#[test]
fn a_long_key() {
    for (n, long) in [(3, true), (4, true), (4, false)] {
        let ends = Vec::from_iter((1..n).filter_map(|me| play(n, me, long)));
        let (held, known) =
            (ends.iter().map(|e| e.0).sum::<usize>(), ends.iter().map(|e| e.1).sum::<usize>());
        let figures = format!(
            "{} of {} honest holders end, and {known} of their {held} keys are known",
            ends.len(),
            n - 1
        );
        report(
            &format!("n = {n}, f = 1, {}", if long { "a long key" } else { "a key of its length" }),
            held > 0 && known == held,
            false,
            &figures,
        );
    }
}
