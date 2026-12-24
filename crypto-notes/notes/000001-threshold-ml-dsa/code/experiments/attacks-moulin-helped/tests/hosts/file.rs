//! A key file on a batch of another sharing (specification, section 6, and rule 2 in section 11 of majority Moulin).
//! The key lies on a committee at 2 of 3 with f = 1, where signer 2 is corrupt. The host of signer 1 also makes a new
//! key on a foreign committee of higher order, whose two other members are cheaters. They end that key generation at
//! the public key of the first committee. The host then approves the key file of the foreign sharing, on which it holds
//! a mark, and takes the batch that the coordinator names.
use crate::keyed;
use crate::run::{Node, World};
use crate::world::{message, open};
use attacks_moulin_helped::{at_zero, forges, report};
use harness::Meter;
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::fips::PublicKey;
use moulin_core::hash::spans;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::secret::Secret;
use moulin_core::shamir::symbols;
use moulin_helped::committee::{self, batch, read_share};
use moulin_helped::coordinator::FourRounds;
use moulin_helped::deposit::SHORT;
use moulin_helped::sealed::{KeyGen, Keying};
use moulin_majority::committee::{Committee, Share, Shared};
use moulin_majority::coordinator::{self, Turn};
use moulin_majority::host::order;
use moulin_majority::sealed::{HASH, Layer, MARK, Source};
use moulin_majority::suite::{D, DQ, VIEW_STREAM};
use moulin_majority::wire::{Cut, Field, Route};
use moulin_majority::{Step, key_file, keygen};
use num_bigint::BigUint;

/// The points at x of the lines that meet these values at 0 and the honest entry at 1.
fn line<F: Scalar>(zero: &[F], honest: &[u8], x: u8) -> Vec<u8> {
    let at = |(&a, b): (&F, F)| a + F::small(x.into()) * (b - a);
    write_values(&Vec::from_iter(zero.iter().zip(read_values::<F>(honest)).map(at)))
}

/// The cheater's entry at point x in this round, from the honest entry and from the one that the code gives it.
fn steered(round: usize, key: &PublicKey, honest: &[u8], own: &[u8], x: u8) -> Vec<u8> {
    let t = Vec::from_iter(key.t().iter().map(|t| Fp::from_i64(t.value().into())));
    let (p, both) = (Vector::values(D).len(), Vector::values(D).len() + Vector::values_q(DQ).len());
    match round {
        25 => {
            let rho = BigUint::from_bytes_le(key.matrix().rho());
            let digit = |k| u64::try_from(&rho / BigUint::from(P).pow(k) % P).unwrap();
            line(&Vec::from_iter((0..12).map(|k| Fp::reduce(digit(k)))), honest, x)
        }
        26 => line(&t, honest, x),
        27 => {
            let listed = write_values(&symbols(&t, &[x], 1));
            [&listed, &own[listed.len()..]].concat()
        }
        28..32 => {
            let zero =
                |e: &[u8]| [line(&[Fp::ZERO; D], &e[..p], x), line(&[Fq::ZERO; DQ], &e[p..], x)].concat();
            honest.chunks(both).flat_map(zero).collect()
        }
        _ => Vec::new(),
    }
}

/// Sealed key generation on machines 3 to 5. The cheaters run majority Moulin's code up to round 27. From round 25 on
/// they read the honest message first, and list points that open the seed of A, then t, and zeros in the tag test. It
/// gives the shares of parties 1 and 2, once party 1 has confirmed.
fn impostor(world: &World, to: &Committee, key: &PublicKey) -> Option<[Share; 2]> {
    let kem = |i: usize| world.nodes[i].kem[..].try_into().unwrap();
    let source =
        |i: usize| Source::new(&world.seeds.get("foreign", i, 0), &world.seeds.get("hedge", i, 0), 0);
    let (mut desk, task) = Keying::keygen(to, true)?;
    let (mut honest, first) = KeyGen::start(to, kem(3), &task, &source(3)).ok()?;
    let (mut cheats, mut wire): (Vec<(keygen::KeyGen, Layer)>, _) = (Vec::new(), vec![first]);
    for i in [4, 5] {
        let (inner, layer, first) = Layer::keygen(to, kem(i), &task, &source(i)).ok()?;
        cheats.push((inner, layer));
        wire.push(first);
    }
    let (mut shares, mut unchanged) = (Vec::new(), None::<Vec<Vec<u8>>>);
    for round in 2.. {
        let reply = match desk.round(&Vec::from_iter(wire.iter().cloned().map(Some))).ok()? {
            Turn::Reply(reply) => reply,
            Turn::Done(_, reply) => {
                honest.confirm(&reply.to(0)).ok()?;
                break;
            }
        };
        let step = honest.round(&reply.to(0)).ok()?;
        wire[0] = message(&step);
        if let Step::Done(share, _) = step {
            shares.insert(0, share);
        }
        let (mut plain, kept) = (vec![vec![]; 3], unchanged.take());
        for (p, (inner, layer)) in (1..).zip(&mut cheats) {
            let all = reply.to(p);
            let (rest, list) = all.split_at(all.len() - 3 * HASH);
            let mut got = rest[..rest.len() - if round > 3 { MARK } else { 0 }].to_vec();
            // After round 26 the cheater's own process reads the points that the code gave, which fit its symbol.
            if let Some(private) = &kept {
                got = [&reply.shared()[..], &private[p]].concat();
            }
            inner.ch.tail = list.to_vec();
            let [x, y] = to.form().key_extra[1];
            inner.more = (Secret::new(vec![Fp::ZERO; x]), Secret::new(vec![Fq::ZERO; y]));
            if round > 28 {
                inner.ch.take(&got).ok()?;
            } else {
                let seed = layer.wide_seed(&inner.ch, &got);
                let step = inner.round(&got, &seed).ok()?;
                plain[p] = message(&step);
                if let Step::Done(share, _) = step {
                    shares.push(share);
                }
            }
            wire[p] = layer.send(&inner.ch, false, plain[p].clone());
        }
        if round < 25 {
            continue;
        }
        let ch = &cheats[0].0.ch;
        plain[0] = open(VIEW_STREAM, &ch.view, &ch.group, &wire, 0, false)?;
        let mut fields = ch.fields().to_vec();
        if round == 26 {
            let all = Vec::from_iter(plain.iter().cloned().map(Some));
            unchanged = Some(coordinator::Keying::relay(ch, &all).ok()?.private);
        } else if round >= 28 {
            let (name, count) =
                [("coin", 1), ("tag key", 2), ("tag gap", 1), ("tag test", 1), ("stored", 0)][round - 28];
            let form = [Vector::values(D), Vector::values_q(DQ)].repeat(count);
            fields = vec![Field::new(&ch.group, Route::Echo, name.as_bytes(), &[0, 1, 2], &[0, 1, 2], &form)];
        }
        let entry = Cut::message(&fields, 0, &plain[0])?.at(0).to_vec();
        for (p, (inner, layer)) in (1..).zip(&mut cheats) {
            let own = &plain[p][..entry.len().min(plain[p].len())];
            let entry = Secret::new(steered(round, key, &entry, own, p as u8 + 1));
            let told = inner.ch.send((fields.clone(), vec![entry]));
            wire[p] = layer.send(&inner.ch, false, told);
        }
    }
    shares.truncate(2);
    shares.try_into().ok()
}

/// Rule 3 in section 11 of majority Moulin: a valid file of this key, for a committee of higher order.
fn retires(file: &[u8], held: &Shared) -> bool {
    let named = spans(file, 3).and_then(|parts| committee::read(parts[0].of(file)));
    let read = named.and_then(|committee| key_file::read_on(file, committee));
    read.is_some_and(|(on, _)| {
        on.key.bytes() == held.key.bytes() && order(&on.committee) > order(&held.committee)
    })
}

/// Four rounds on the key file of the foreign sharing, on a batch of the true one.
fn file(world: &mut World, on: &Shared, foreign: &Share) -> Option<Vec<u8>> {
    let task = batch(on, &[1, 2, 3], &[1, 2], 8, 0, 0).unwrap();
    let mut desk = world.prepare(&mut Meter::new(6), on, 0, &task).ok().unwrap();
    let mut cheat = read_share(&world.nodes[1].share.as_ref().unwrap().write()).unwrap();
    cheat.public = foreign.public.clone();
    let (left, [a, b]) = (desk.batch().left(), world.nodes.first_chunk_mut().unwrap());
    let mut held = [a.ready.as_mut().unwrap(), b.ready.as_mut().unwrap()];
    let signed = key_file::message(&key_file::report(&foreign.public, &[]));
    let request = desk.batch().request(&left, &signed, &[SHORT]);
    let one = held[0].sign_own_file(&request, foreign, &[]).ok()?;
    let two = held[1].sign_own_file(&request, &cheat, &[]).unwrap();
    let (mut phases, mut sent) = ([one.0, two.0], vec![Some(one.1), Some(two.1), None]);
    let mut rounds = FourRounds::key_file(&mut desk, &[1, 2, 3], &left, &foreign.public, &[]).unwrap().0;
    loop {
        match rounds.round(&desk, &sent).ok()? {
            Turn::Done(signatures, _) => {
                return Some(key_file::write(&foreign.public, &[], signatures.first()?));
            }
            Turn::Reply(reply) => (0..2).for_each(|p| {
                sent[p] = phases[p].round(held[p], &reply.to(p)).ok().as_ref().map(message);
            }),
        }
    }
}

#[test]
fn a_file_for_a_foreign_committee() {
    let (mut world, on) = keyed([2, 1, 3], true);
    let [foreign, other] = impostor(&world, &world.committee(2, 1, 3, 3), &on.key).expect("party 1 confirms");
    let s1 = at_zero(&[1, 2], &[&foreign.mod_q[..1_280], &other.mod_q[..1_280]]);
    let (same, signs) = (foreign.public.key.bytes() == on.key.bytes(), forges(&on, &s1));
    report(
        &format!(
            "party 1 confirms a foreign sharing. Under the true public key: {same}. It holds the true s1: {signs}"
        ),
        "party 1 confirms a foreign sharing. Under the true public key: true. It holds the true s1: false",
    );
    let file = file(&mut world, &on, &foreign);
    // The file goes round. To retire a committee, a host ends its batches and erases its keys and its share.
    for i in [0, 2] {
        let node = &mut world.nodes[i];
        if file.as_ref().is_some_and(|file| retires(file, &on)) {
            *node = Node::default();
        }
    }
    let left = world.nodes[..3].iter().filter(|node| node.share.is_some() || node.ready.is_some()).count();
    report(
        &format!(
            "a key file is signed: {}. Holders of a share or a batch: {left} of 3, and 2 shares fix the key",
            file.is_some()
        ),
        "a key file is signed: false. Holders of a share or a batch: 3 of 3, and 2 shares fix the key",
    );
}
