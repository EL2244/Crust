//! Key generation and presigning on both MPC protocols, and signing, for the fast set with cheaters.
//!
//! Each sweep tries the attacks of [`tf_net::adversary`] in random order, for `TF_FAULT_SECONDS`
//! seconds (10 by default).

mod common;

use common::{Group, Prepared, REP3, SHAMIR, presign, sign, sign_at};
use mqom::{FAST, SecretKey};
use mqom_threshold::{KeyShare, PartySet, Request, RoundPrice};
use tf_core::{BitMatrix, Prg, shake::tagged_hash};
use tf_mpc::{Abb, Input, Product, Shared};
use tf_net::adversary::{Attack, Damage, Fault, Probe, Run, Sweep, simulate};
use tf_net::{Net, Result};

/// A box that records what it opens. It sets the simulator's step to twice the number of openings
/// so far, plus one while it multiplies.
struct Watched {
    inner: Box<dyn Abb>,
    probe: Probe,
    /// One entry per opening, which is empty for a private one.
    opened: Vec<Vec<BitMatrix>>,
}

impl Watched {
    fn multiplying<T>(&mut self, call: impl FnOnce(&mut dyn Abb) -> T) -> T {
        self.probe.step(2 * self.opened.len() + 1);
        let output = call(&mut *self.inner);
        self.probe.step(2 * self.opened.len());
        output
    }

    fn record(&mut self, values: Vec<BitMatrix>) {
        self.opened.push(values);
        self.probe.step(2 * self.opened.len());
    }
}

impl Abb for Watched {
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }
    fn corruptions(&self) -> usize {
        self.inner.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.inner.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.inner.random(rows, lanes)
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.inner.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.multiplying(|abb| abb.mul(products))
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.multiplying(|abb| abb.mul_masked(product, mask))
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.gf256_inverse(bytes))
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.gf128_mul(x, y))
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.inner.open(values).inspect(|values| self.record(values.clone()))
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.inner.open_to(receiver, value).inspect(|_| self.record(Vec::new()))
    }
}

/// What a party ends with.
struct Outcome<T> {
    output: Option<T>,
    opened: Vec<Vec<BitMatrix>>,
}

fn run<T: Send>(
    group: Group,
    attack: &Attack,
    protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync,
) -> Run<Outcome<T>> {
    simulate(group.parties, attack, |net, probe| {
        let Ok(inner) = group.start(net, [0; 32]) else {
            return Outcome { output: None, opened: Vec::new() };
        };
        let mut abb = Watched { inner, probe: probe.clone(), opened: Vec::new() };
        Outcome { output: protocol(&mut abb).ok(), opened: abb.opened }
    })
}

/// Every attack by every party, with as many accomplices as the threshold allows.
fn attacks<T>(group: Group, honest: &Run<T>) -> Vec<Vec<Attack>> {
    let (parties, coins) = (honest.honest.len(), &mut Prg::from_os());
    let by = |cheater| {
        let corrupt: Vec<_> = (cheater..cheater + group.threshold - 1).map(|party| party % parties).collect();
        [honest.wire_attacks(&corrupt, coins), honest.hook_attacks(&corrupt, coins)]
    };
    (0..parties).flat_map(by).flatten().collect()
}

/// Attacks an MPC `protocol`, and gives the outputs of the honest parties that finish to `judge`.
/// Honest parties must never open different values, nor any value after a wrong product.
fn sweep<T: Send>(
    group: Group,
    name: &str,
    protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync,
    judge: impl Fn(&Attack, Vec<T>),
) {
    let honest = run(group, &Attack::default(), &protocol);
    assert!(honest.honest.iter().all(|(_, outcome)| outcome.output.is_some()));
    let sweep = Sweep::run(name, attacks(group, &honest), |attack| {
        let Run { honest, log } = run(group, attack, &protocol);
        let furthest = honest.iter().map(|(_, own)| &own.opened).max_by_key(|opened| opened.len()).unwrap();
        assert!(
            honest.iter().all(|(_, own)| furthest.starts_with(&own.opened)),
            "openings differ: {attack:?}"
        );
        if let Some(step) = log.fault_step.filter(|step| step % 2 == 1) {
            let aborted = honest.iter().filter(|(_, own)| own.output.is_none()).count();
            // A mirroring cheater also lies later on, so its abort proves nothing.
            let mirror = matches!(attack.fault, Fault::Mirror(_));
            assert!(aborted == 0 || mirror || furthest.len() <= step / 2, "opened too much: {attack:?}");
            // A flip in padding is harmless and may pass, but bit 0 is never padding.
            let bit_0 =
                matches!(attack.fault, Fault::Wire(_, Damage::Flip(0)) | Fault::Hook(_, _, Damage::Flip(0)));
            assert!(!bit_0 || aborted == honest.len(), "unnoticed: {attack:?}");
        }
        judge(attack, honest.into_iter().filter_map(|(_, own)| own.output).collect());
        log
    });
    assert!(sweep.caught > 0);
}

fn keys(group: Group) -> Vec<KeyShare> {
    mqom_threshold::split(&SecretKey::generate(&FAST), group.threshold, group.parties).unwrap()
}

/// A share that lets `party` help with presigning, though not sign: a copy of `key` under another number.
fn stand_in(key: &KeyShare, party: u8) -> KeyShare {
    let bytes = key.to_bytes();
    let mut body = bytes[..bytes.len() - 32].to_vec();
    // The number follows the public key, the name of the group, its size and the threshold.
    body[64 + 32 + 2] = party;
    let checksum: [u8; 32] = tagged_hash("tmqom key file", &[FAST.name().as_bytes(), &body]).bytes();
    KeyShare::from_bytes(&[&body[..], &checksum].concat()).unwrap()
}

/// Whoever finishes has the same public key, and if all honest parties finish then they can sign.
fn attack_key_generation(group: Group) {
    let generate = |abb: &mut dyn Abb| mqom_threshold::generate(abb, &FAST, group.threshold);
    sweep(group, "key generation", generate, |attack, keys| {
        assert!(keys.iter().all(|key| key.public_key() == keys[0].public_key()), "keys differ: {attack:?}");
        if keys.len() == group.threshold {
            let signers = PartySet::new(keys.iter().map(KeyShare::me));
            let own = |party| keys.iter().find(|key| key.me() == party).cloned();
            let share = |party| own(party).unwrap_or_else(|| stand_in(&keys[0], party));
            let keys: Vec<_> = keys[0].parties().iter().map(share).collect();
            let request = Request { signers, ..group.request(1, RoundPrice::ZERO) };
            let prepared = group.in_the_clear().presign(&keys, &request);
            let signature = prepared.and_then(|prepared| sign(&keys, &prepared, 0, signers, b"m"));
            assert!(signature.is_ok(), "bad shares: {attack:?}");
        }
    });
}

/// Those that finish agree. If all signers are honest and finish, then they can sign.
fn attack_presigning(group: Group, round_price: RoundPrice) {
    let (keys, signers) = (keys(group), PartySet::all(group.threshold));
    let request = Request { signers, ..group.request(1, round_price) };
    let protocol = |abb: &mut dyn Abb| Ok((abb.net().me(), presign(abb, &keys, &request)?));
    sweep(group, "presigning", protocol, |attack, outputs| {
        let (finished, prepared): (Vec<_>, Vec<Prepared>) = outputs.into_iter().unzip();
        assert!(prepared.iter().all(|own| own.batch == prepared[0].batch), "outputs differ: {attack:?}");
        if finished.iter().copied().take(group.threshold).eq(0..group.threshold) {
            assert!(sign(&keys, &prepared, 0, signers, b"m").is_ok(), "bad presignature: {attack:?}");
        }
    });
}

/// A holder that shifts its share of either half of the key, of `xi` or of the tag is caught, and
/// only the salt and the check itself are opened.
fn shift_key_shares(group: Group) {
    let (keys, request) = (keys(group), group.request(1, RoundPrice::LOW));
    let flips = (0..4).map(|element| Damage::Flip(128 * element + 5));
    for damage in flips.chain([Damage::Invert, Damage::Zero, Damage::Garbage]) {
        let attack = Attack { corrupt: vec![1], fault: Fault::Hook("key share", 0, damage) };
        let Run { honest, log } = run(group, &attack, |abb| presign(abb, &keys, &request));
        assert!(honest.iter().all(|(_, own)| own.output.is_none() && own.opened.len() == 2));
        assert_eq!(log.checks["the tag of the key shares"], honest.len());
    }
}

/// A signer outputs a valid signature or nothing, spends its presignature either way, and does not
/// answer round 2 if it was lied to in round 1.
fn attack_signing(group: Group) {
    let (keys, quorum) = (keys(group), PartySet::all(group.threshold));
    let run = |attack: &Attack| {
        let prepared = group.in_the_clear().presign(&keys, &group.request(1, RoundPrice::ZERO)).unwrap();
        simulate(group.threshold, attack, |mut net, _| {
            let signature = sign_at(&mut net, &keys, &prepared, 0, quorum, b"m").ok();
            assert_eq!(prepared[net.me()].store.unused().unwrap(), 0);
            signature
        })
    };
    let sweep = Sweep::run("signing", attacks(group, &run(&Attack::default())), |attack| {
        let Run { honest, log } = run(attack);
        for (party, signature) in honest {
            assert!(signature.iter().all(|signature| keys[0].public_key().verify(b"m", signature)));
            let lied_to = match &attack.fault {
                // These may touch only the MAC that is meant for another signer.
                Fault::Wire(_, Damage::Flip(1..) | Damage::FlipPair(_)) => false,
                Fault::Hook(_, _, Damage::Flip(1..) | Damage::FlipPair(_)) => false,
                Fault::Wire(slots, _) => slots.contains(&(party, 0)),
                Fault::Truncate(slot) | Fault::Mirror(slot) => *slot == (party, 0),
                fault => matches!(fault, Fault::Hook("round 1", ..)),
            };
            let answered = log.messages.iter().any(|sent| sent.from == party && sent.slot.1 > 0);
            assert!(!(lied_to && answered), "party {party} ran round 2 under {attack:?}");
        }
        log
    });
    assert!(sweep.caught > 0);
}

#[test]
fn key_generation() {
    [REP3, SHAMIR].into_iter().for_each(attack_key_generation);
}

#[test]
fn shifted_key_shares() {
    [REP3, SHAMIR].into_iter().for_each(shift_key_shares);
}

#[test]
fn rep3_presigning() {
    for price in [RoundPrice::ZERO, RoundPrice::LOW, RoundPrice::HIGH] {
        attack_presigning(REP3, price);
    }
}

#[test]
fn shamir_presigning() {
    attack_presigning(SHAMIR, RoundPrice::LOW);
}

#[test]
fn signing() {
    [REP3, SHAMIR].into_iter().for_each(attack_signing);
}
