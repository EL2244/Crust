//! Key generation, presigning and signing on the real backends, at full size, with a cheater.
//!
//! Each test tries a random sample of the attacks of [`tf_net::adversary`] on every message and
//! every hook of every party, for as long as `TF_FAULT_SECONDS` allows.

use faest::{Scheme, SecretKey, Variant};
use std::sync::Mutex;
use tf_cli::Backend;
use tf_core::{BitMatrix, Prg};
use tf_mpc::clear::Clear;
use tf_mpc::{Abb, Input, Product, Security, Shared};
use tf_net::adversary::{Attack, Damage, Fault, Log, Probe, Run, Sweep, simulate};
use tf_net::{Net, Result, memory};
use tf_threshold::potluck::{self, Order, Presignature};
use tf_threshold::{KeyShare, MemoryStore, PartySet, Request, RoundPrice, keygen, reshare, v3};

const PRIME: Scheme = Scheme { params: faest::params::EM_128F, variant: Variant::Prime };
const V3: Scheme = Scheme { variant: Variant::V3, ..PRIME };
const MESSAGE: &[u8] = b"message";

/// A backend and the group that uses it. The signers are the first `threshold` parties.
struct Setting {
    parties: usize,
    threshold: usize,
    backend: &'static str,
    scheme: Scheme,
}

const REP3: Setting = Setting { parties: 3, threshold: 2, backend: "rep3", scheme: PRIME };
const SHAMIR: Setting = Setting { parties: 5, threshold: 3, backend: "shamir", ..REP3 };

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
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.chi(rows))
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

/// What an honest party ends with.
struct Outcome<T> {
    output: Option<T>,
    opened: Vec<Vec<BitMatrix>>,
}

impl Setting {
    fn keys(&self) -> Vec<KeyShare> {
        keygen::split(&SecretKey::generate(self.scheme), self.threshold, self.parties).unwrap()
    }

    /// Every attack by every party of `honest`, with as many accomplices as the threshold allows.
    fn attacks<T>(&self, honest: &Run<T>) -> Vec<Vec<Attack>> {
        let (parties, coins) = (honest.honest.len(), &mut Prg::from_os());
        let by = |cheater| {
            let corrupt: Vec<_> =
                (cheater..cheater + self.threshold - 1).map(|party| party % parties).collect();
            [honest.wire_attacks(&corrupt, coins), honest.hook_attacks(&corrupt, coins)]
        };
        (0..parties).flat_map(by).flatten().collect()
    }

    /// Attacks an MPC `protocol`, and gives the outputs of the honest parties that finish to `judge`.
    /// Honest parties must never open different values, nor any value after a wrong product.
    fn sweep<T: Send>(
        &self,
        name: &str,
        protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync,
        judge: impl Fn(&Attack, Vec<T>),
    ) {
        let backend: Backend = self.backend.parse().unwrap();
        let run = |attack: &Attack| {
            simulate(self.parties, attack, |net, probe| {
                let Ok(inner) = backend.start(net, Security::Malicious128) else {
                    return Outcome { output: None, opened: Vec::new() };
                };
                let mut abb = Watched { inner, probe: probe.clone(), opened: Vec::new() };
                Outcome { output: protocol(&mut abb).ok(), opened: abb.opened }
            })
        };
        let examine = |attack: &Attack, Run { honest, log }: Run<Outcome<T>>| -> Log {
            let furthest =
                honest.iter().map(|(_, outcome)| &outcome.opened).max_by_key(|opened| opened.len()).unwrap();
            assert!(
                honest.iter().all(|(_, outcome)| furthest.starts_with(&outcome.opened)),
                "openings differ under {attack:?}"
            );
            // A mirroring cheater also lies later on, so its abort proves nothing.
            if let Some(step) = log.fault_step.filter(|step| step % 2 == 1)
                && honest.iter().any(|(_, outcome)| outcome.output.is_none())
                && !matches!(attack.fault, Fault::Mirror(_))
            {
                assert!(
                    furthest.len() <= step / 2,
                    "a value was opened after a wrong product under {attack:?}"
                );
            }
            // A flip in padding is harmless and may pass, but bit 0 is never padding.
            if matches!(attack.fault, Fault::Wire(_, Damage::Flip(0)) | Fault::Hook(_, _, Damage::Flip(0)))
                && log.fault_step.is_some_and(|step| step % 2 == 1)
            {
                assert!(
                    honest.iter().all(|(_, outcome)| outcome.output.is_none()),
                    "{attack:?} went unnoticed"
                );
            }
            judge(attack, honest.into_iter().filter_map(|(_, outcome)| outcome.output).collect());
            log
        };
        let honest = run(&Attack::default());
        assert!(honest.honest.iter().all(|(_, outcome)| outcome.output.is_some()));
        let attacks = self.attacks(&honest);
        examine(&Attack::default(), honest);
        Sweep::run(name, attacks, |attack| examine(attack, run(attack)));
    }

    /// Whoever finishes has the same public key, and a threshold of them can sign under it.
    fn judge_keys(&self, attack: &Attack, keys: &[KeyShare]) {
        assert!(
            keys.iter().all(|key| key.public_key() == keys[0].public_key()),
            "public keys differ under {attack:?}"
        );
        for signers in keys.windows(self.threshold) {
            let signers: Vec<_> = signers.iter().collect();
            let signed = presign_in_the_clear(&signers).is_ok_and(|prepared| all_sign(&signers, prepared));
            assert!(signed, "honest parties accepted bad key shares under {attack:?}");
        }
    }

    fn attack_key_generation(&self) {
        self.sweep(
            "key generation",
            |abb| keygen::generate(abb, self.scheme, self.threshold),
            |attack, keys| self.judge_keys(attack, &keys),
        );
    }

    fn attack_key_import(&self) {
        let secret = SecretKey::generate(self.scheme);
        let import = |abb: &mut dyn Abb| {
            let own = (abb.net().me() == 0).then_some(&secret);
            keygen::import(abb, self.threshold, secret.public_key(), 0, own)
        };
        self.sweep("key import", import, |attack, keys| {
            assert!(keys.iter().all(|key| key.public_key() == secret.public_key()));
            self.judge_keys(attack, &keys);
        });
    }

    /// Attacks each step of a resharing from a 2-of-3 group, all of whose members leave.
    fn attack_resharing(&self) {
        let old = REP3.keys();
        let terms = reshare::Terms {
            public_key: *old[0].public_key(),
            access: self.threshold.into(),
            holders: self.parties,
        };
        let hand_over = |attack: &Attack, handovers: &[Mutex<Option<reshare::Handover>>]| {
            simulate(self.parties + 2, attack, |mut net, _| {
                let offered = net.me().checked_sub(self.parties).map(|dealer| &old[dealer]);
                if let Ok(Some(handover)) = reshare::hand_over(&mut net, &terms, offered) {
                    *handovers[net.me()].lock().unwrap() = Some(handover);
                }
            })
        };
        let handovers: Vec<_> = (0..self.parties).map(|_| Mutex::new(None)).collect();
        let prepare = |attack: &Attack| {
            handovers.iter().for_each(|handover| *handover.lock().unwrap() = None);
            hand_over(attack, &handovers)
        };
        let finish = |abb: &mut dyn Abb| {
            let handover = handovers[abb.net().me()].lock().unwrap().take();
            handover.ok_or(tf_net::Error::Abort("hand-over"))?.finish(abb)
        };
        let judge = |attack: &Attack, keys: Vec<KeyShare>| {
            assert!(keys.iter().all(|key| *key.public_key() == terms.public_key));
            self.judge_keys(attack, &keys);
        };

        // One dealer and as many new holders as the threshold allows collude; either may lead.
        let (honest, coins) = (prepare(&Attack::default()), &mut Prg::from_os());
        let mut corrupt: Vec<_> = (0..self.threshold - 1).chain([self.parties]).collect();
        let mut attacks = Vec::new();
        for _ in 0..2 {
            attacks.extend(honest.wire_attacks(&corrupt, coins));
            attacks.extend(honest.hook_attacks(&corrupt, coins));
            corrupt.reverse();
        }
        let backend: Backend = self.backend.parse().unwrap();
        Sweep::run("hand-over", attacks, |attack| {
            let log = prepare(attack).log;
            let party = |net| finish(&mut *backend.start(net, Security::Malicious128)?);
            let keys = memory::run(self.parties, party).into_iter().skip(self.threshold - 1);
            judge(attack, keys.flatten().collect());
            log
        });

        prepare(&Attack::default());
        self.sweep("resharing", finish, |attack, keys| {
            judge(attack, keys);
            prepare(&Attack::default());
        });
    }

    /// A party that aborts stores nothing, those that finish agree, and if all signers are honest
    /// and finish, then nothing that the helpers did can stop them from signing.
    fn attack_presigning(&self, round_price: RoundPrice) {
        let keys = self.keys();
        let request = Request {
            round_price,
            ..Request::new(PartySet::all(self.parties), PartySet::all(self.threshold), 1)
        };
        let presign = |abb: &mut dyn Abb| {
            let key = &keys[abb.net().me()];
            Ok((key, presign(abb, key, &request)?))
        };
        self.sweep("presigning", presign, |attack, outputs| {
            let (finished, mut prepared): (Vec<_>, Vec<Prepared>) = outputs.into_iter().unzip();
            assert!(
                prepared.iter().all(|own| own.presignature.to_bytes() == prepared[0].presignature.to_bytes()),
                "presignatures differ under {attack:?}"
            );
            if finished.iter().filter(|key| request.signers.contains(key.me())).count() == self.threshold {
                prepared.truncate(self.threshold);
                assert!(
                    all_sign(&finished[..self.threshold], prepared),
                    "a bad presignature was accepted under {attack:?}"
                );
            }
        });
    }

    /// A signer outputs a valid signature or nothing, spends its presignature either way, and does not
    /// release its share of the tree's opening if it was lied to in round 1.
    fn attack_signing(&self) {
        let keys = self.keys();
        let signers: Vec<_> = keys[..self.threshold].iter().collect();
        let run = |attack: &Attack| {
            let prepared: Vec<_> =
                presign_in_the_clear(&signers).unwrap().into_iter().map(Mutex::new).collect();
            simulate(self.threshold, attack, |mut net, _| {
                let own = &mut prepared[net.me()].lock().unwrap();
                sign(&mut net, &signers, own)
            })
        };
        let sweep = Sweep::run("signing", self.attacks(&run(&Attack::default())), |attack| {
            let Run { honest, log } = run(attack);
            for (party, signature) in honest {
                let signed =
                    signature.inspect(|bytes| assert!(keys[0].public_key().verify(MESSAGE, bytes))).is_some();
                let lied_to = match &attack.fault {
                    // These may only touch the MAC that is meant for another signer.
                    Fault::Wire(_, damage) | Fault::Hook(_, _, damage)
                        if matches!(damage, Damage::Flip(1..) | Damage::FlipPair(_)) =>
                    {
                        false
                    }
                    Fault::Wire(slots, _) => slots.contains(&(party, 0)),
                    Fault::Truncate(slot) | Fault::Mirror(slot) => *slot == (party, 0),
                    fault => matches!(fault, Fault::Hook("round 1", ..)),
                };
                let answered = log.messages.iter().any(|sent| sent.from == party && sent.slot.1 > 0);
                assert!(!(lied_to && (signed || answered)), "party {party} ran round 2 under {attack:?}");
            }
            log
        });
        assert!(sweep.caught > 0);
    }
}

/// One party's results from presigning.
struct Prepared {
    store: MemoryStore,
    presignature: Presignature,
}

fn presign(abb: &mut dyn Abb, key: &KeyShare, request: &Request) -> Result<Prepared> {
    let store = MemoryStore::new(key);
    let result = potluck::presign(abb, key, &store, request);
    assert_eq!(store.ready().len(), usize::from(result.is_ok() && request.signers.contains(key.me())));
    Ok(Prepared { store, presignature: result?.remove(0) })
}

fn set_of(keys: &[&KeyShare]) -> PartySet {
    PartySet::new(keys.iter().map(|key| key.me()))
}

/// A quick way to a presignature, for tests of the other phases.
fn presign_in_the_clear(signers: &[&KeyShare]) -> Result<Vec<Prepared>> {
    let (request, coins) = (Request::new(set_of(signers), set_of(signers), 1), Prg::from_os().bytes());
    let party = |net: Net| {
        let key = signers[net.me()];
        presign(&mut Clear::new(net, coins), key, &request)
    };
    memory::run(signers.len(), party).into_iter().collect()
}

fn sign(net: &mut Net, signers: &[&KeyShare], own: &mut Prepared) -> Option<Vec<u8>> {
    let key = signers[net.me()];
    let order = Order { sid: own.presignature.sid(), quorum: set_of(signers), message: MESSAGE };
    let result = potluck::sign(net, order.quorum, key, &own.store, &own.presignature, &order);
    assert!(own.store.ready().is_empty(), "the presignature can be used again");
    result.ok()
}

fn all_sign(signers: &[&KeyShare], prepared: Vec<Prepared>) -> bool {
    let prepared: Vec<_> = prepared.into_iter().map(Mutex::new).collect();
    let party = |mut net: Net| {
        let own = &mut prepared[net.me()].lock().unwrap();
        sign(&mut net, signers, own)
    };
    let valid = |signature: Vec<u8>| signers[0].public_key().verify(MESSAGE, &signature);
    memory::run(signers.len(), party).into_iter().all(|signature| signature.is_some_and(valid))
}

#[test]
fn rep3_keys() {
    REP3.attack_key_generation();
    REP3.attack_key_import();
    REP3.attack_resharing();
}

#[test]
fn shamir_keys() {
    SHAMIR.attack_key_generation();
    SHAMIR.attack_key_import();
    SHAMIR.attack_resharing();
}

#[test]
fn rep3_presigning() {
    REP3.attack_presigning(RoundPrice::ZERO);
    REP3.attack_presigning(RoundPrice::HIGH);
    REP3.attack_presigning(RoundPrice::LOW);
}

#[test]
fn shamir_presigning() {
    SHAMIR.attack_presigning(RoundPrice::LOW);
}

#[test]
fn signing() {
    REP3.attack_signing();
    SHAMIR.attack_signing();
}

#[test]
fn rep3_signing_under_v3() {
    let setting = Setting { scheme: V3, ..REP3 };
    let keys = setting.keys();
    let sign = |abb: &mut dyn Abb| {
        let key = &keys[abb.net().me()];
        v3::sign(abb, key, key.parties(), RoundPrice::LOW, MESSAGE)
    };
    setting.sweep("v3 signing", sign, |attack, signatures| {
        assert!(
            signatures.iter().all(|own| *own == signatures[0] && keys[0].public_key().verify(MESSAGE, own)),
            "a bad signature was returned under {attack:?}"
        );
    });
}
