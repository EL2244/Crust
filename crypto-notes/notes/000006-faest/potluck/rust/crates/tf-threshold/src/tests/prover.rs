//! What presigning asks of the box, and in which order.

use super::*;
use crate::keygen::{generate, import, split};
use crate::potluck::{Presignature, presign, round1, sign};
use crate::reshare::{Terms, hand_over};
use crate::{MemoryStore, NodeCode, PartySet, Request, RoundPrice};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Input, Product, Shared, clear::Clear};
use tf_net::{Net, memory};

/// The total number of bits in one call, or the receiver of a private opening.
#[derive(Debug, PartialEq)]
pub(crate) enum Call {
    Input(usize),
    Open(usize),
    OpenTo(usize),
}

/// A box that records everything that enters or leaves it.
pub(crate) struct Spy {
    inner: Clear,
    corruptions: usize,
    pub calls: Vec<Call>,
    pub inputs: Vec<Shared>,
    opened: Vec<BitMatrix>,
    pub coins: Vec<BitMatrix>,
    /// An opening fails if it makes the list of calls this long.
    pub abort_at: Option<usize>,
    /// A length of the list of calls, and the bit that is flipped in the opening that reaches it.
    pub flip_at: Option<(usize, usize)>,
}

impl Spy {
    pub fn new(net: Net, seed: u8, corruptions: usize) -> Self {
        Self {
            inner: Clear::new(net, [seed; 32]),
            corruptions,
            calls: vec![],
            inputs: vec![],
            opened: vec![],
            coins: vec![],
            abort_at: None,
            flip_at: None,
        }
    }
}

impl Abb for Spy {
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }
    fn corruptions(&self) -> usize {
        self.corruptions
    }
    fn one(&self) -> &[bool] {
        self.inner.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.inner.random(rows, lanes).inspect(|coins| self.coins.extend_from_slice(coins.planes()))
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.calls.push(Call::Input(inputs.iter().map(|input| input.shape.0 * input.shape.1).sum()));
        self.inner.input(inputs).inspect(|inputs| self.inputs.extend_from_slice(inputs))
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.inner.mul(products)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.calls.push(Call::Open(values.iter().map(|value| value.rows() * value.lanes()).sum()));
        tf_net::ensure(self.abort_at != Some(self.calls.len()), "scripted abort")?;
        let mut opened = self.inner.open(values)?;
        if let Some((_, bit)) = self.flip_at.filter(|&(calls, _)| calls == self.calls.len()) {
            opened[0].words_mut()[bit / 64] ^= 1 << (bit % 64);
        }
        self.opened.extend_from_slice(&opened);
        Ok(opened)
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.calls.push(Call::OpenTo(receiver));
        self.inner.open_to(receiver, value)
    }
}

type Observed = (Result<Vec<Presignature>>, Vec<Call>, Vec<BitMatrix>);

fn observe(
    keys: &[KeyShare],
    coins: u8,
    corruptions: usize,
    request: impl Fn(usize) -> Request + Sync,
) -> Vec<Observed> {
    memory::run(keys.len(), |net| {
        let (key, request) = (&keys[net.me()], request(net.me()));
        let mut spy = Spy::new(net, coins, corruptions);
        let store = MemoryStore::new(key);
        let result = presign(&mut spy, key, &store, &request);
        assert_eq!(store.ready().len(), usize::from(result.is_ok() && request.signers.contains(key.me())));
        (result, spy.calls, spy.opened)
    })
}

fn two_of_three() -> Request {
    Request::new(PartySet::all(3), PartySet::new([0, 2]), 1)
}

/// Two key shares, and two signers' MAC keys and pads.
const INPUTS: Call = Call::Input(2 * 128 * (3 + 10 + 13 + 4606));
const IV_PRE: Call = Call::Open(128);
const KEY_CHECK: Call = Call::Open(128);

#[test]
fn all_inputs_come_first_and_only_the_defined_outputs_are_opened() {
    let commitment = 2304 * 256 + 17 * 640 + 10 * 312;
    let later = [commitment, 8 * 128, 7 * 128, (13 + 4606) * 128].map(Call::Open);
    for (result, calls, _) in observe(&shares(2, 3), 1, 1, |_| two_of_three()) {
        assert!(result.is_ok());
        assert_eq!(calls.split_at(3), (&[INPUTS, IV_PRE, KEY_CHECK][..], &later[..]));
    }
}

/// This also shows that the root and `iv_pre` are the box's coins, which no party knows or picks,
/// and that `u_hi` and the counter are derived as the specification says.
#[test]
fn the_signature_is_the_single_signers_on_the_same_coins() {
    let cases = faest::Params::ALL.map(|params| (params, RoundPrice::ZERO));
    let faster = [(&faest::EM_128F, RoundPrice::HIGH), (&faest::FAEST_128F, RoundPrice::LOW)];
    let cases = cases.into_iter().chain(faster).flat_map(|case| NodeCode::ALL.map(|(_, code)| (case, code)));
    for ((params, round_price), node_code) in cases {
        let secret = SecretKey::generate(Scheme { params: *params, ..SCHEME });
        let (keys, both) = (split(&secret, 2, 2).unwrap(), PartySet::all(2));
        memory::run(2, |net| {
            let key = &keys[net.me()];
            let (mut spy, store) = (Spy::new(net, params.id(), 1), MemoryStore::new(key));
            let request = Request { round_price, node_code, ..Request::new(both, both, 2) };
            let presignatures = presign(&mut spy, key, &store, &request).unwrap();
            let [iv_pres, _proof_masks, roots, ..] = &spy.coins[..] else { panic!("unexpected coins") };
            let [iv_pres, roots] = [iv_pres, roots].map(BitMatrix::to_elements);
            for (i, presignature) in presignatures.iter().enumerate() {
                let signature =
                    sign(spy.net(), both, key, &store, presignature, &whole_pool(presignature, b"m"))
                        .unwrap();
                let coins = faest::Coins { root: roots[i], iv_pre: iv_pres[i].to_bytes() };
                assert_eq!(signature, secret.sign_with_coins(&secret.public_key().mu(b"m"), coins));
            }
        });
    }
}

/// With a repeated mask, one signature would give away the proof of another presignature.
#[test]
fn each_proof_of_a_batch_is_opened_under_its_own_mask() {
    let (keys, both) = (shares(2, 2), PartySet::all(2));
    let stores: Vec<_> = keys.iter().map(MemoryStore::new).collect();
    let outputs = memory::run(2, |net| {
        let (me, mut spy) = (net.me(), Spy::new(net, 1, 1));
        let presignatures = presign(&mut spy, &keys[me], &stores[me], &Request::new(both, both, 2)).unwrap();
        // Only the two sharings of each presignature are opened later.
        let (masked, masks) = (spy.opened[spy.opened.len() - 5].to_bytes(), spy.coins[1].to_bytes());
        (presignatures, masked.iter().zip(masks).map(|(masked, mask)| masked ^ mask).collect::<Vec<_>>())
    });
    let (presignatures, proofs) = &outputs[0];
    for (presignature, proof) in presignatures.iter().zip([&proofs[..112], &proofs[112..224]]) {
        let shares = [0, 1].map(|i| round1(&keys[i], &stores[i], &whole_pool(presignature, b"m")).unwrap());
        assert!(
            presignature.tickets(keys[0].public_key(), b"m", &shares).unwrap()[0]
                .to_bytes()
                .starts_with(proof)
        );
    }
}

#[test]
fn a_shifted_key_share_fails_a_masked_check_before_the_commitment_is_opened() {
    for secret in 0..3 {
        let mut keys = shares(2, 3);
        keys[2].secrets[secret] ^= Gf128::ONE;
        let [first, second] = [1, 2].map(|coins| observe(&keys, coins, 1, |_| two_of_three()));
        for (result, calls, _) in &first {
            assert_eq!(failed_check(result), "the tag of the key shares");
            assert_eq!(*calls, [INPUTS, IV_PRE, KEY_CHECK]);
        }
        assert_ne!(first[0].2[1], second[0].2[1]);
    }
}

#[test]
fn nothing_more_is_opened_if_a_member_has_another_challenge() {
    let keys = shares(2, 3);
    // Each challenge is hashed from what this call opens.
    for (call, challenge) in [(4, "first"), (5, "second")] {
        for faulty in 0..3 {
            memory::run(3, |net| {
                let (key, mut spy) = (&keys[net.me()], Spy::new(net, 1, 1));
                spy.flip_at = (key.me == faulty).then_some((call, 0));
                let result = presign(&mut spy, key, &MemoryStore::new(key), &two_of_three());
                let check = format!("agreement on the {challenge} challenge");
                assert_eq!((failed_check(&result), spy.calls.len()), (&check[..], call));
            });
        }
    }
}

#[test]
fn parties_with_different_requests_never_reach_the_box() {
    let (keys, base) = (shares(2, 3), two_of_three());
    for other in [
        Request { count: 2, ..base },
        Request { signers: PartySet::new([0, 1]), ..base },
        Request { node_code: NodeCode::Sketch, ..base },
        Request { round_price: RoundPrice::LOW, ..base },
    ] {
        for (result, calls, _) in observe(&keys, 1, 1, |party| if party == 1 { other } else { base }) {
            assert_eq!(failed_check(&result), "agreement on the session");
            assert!(calls.is_empty());
        }
    }
}

#[test]
fn shares_from_two_splits_of_one_key_do_not_mix() {
    let secret = SecretKey::generate(SCHEME);
    let [mut keys, others] = [(); 2].map(|()| split(&secret, 2, 3).unwrap());
    keys[0] = others[0].clone();
    for (result, ..) in observe(&keys, 1, 1, |_| two_of_three()) {
        assert_eq!(failed_check(&result), "agreement on the session");
    }
}

/// The tag does not cover the public key, and one proof for a wrong public key reveals the secret key.
#[test]
fn parties_with_different_public_keys_never_reach_the_box() {
    let mut keys = shares(2, 3);
    keys[2].public_key.y[0] ^= 1;
    for (result, calls, _) in observe(&keys, 1, 1, |_| two_of_three()) {
        assert_eq!(failed_check(&result), "agreement on the session");
        assert!(calls.is_empty());
    }
}

/// With too few signers, one party would hold all the masks.
#[test]
fn invalid_requests_are_refused() {
    let (keys, base) = (shares(2, 3), two_of_three());
    for request in [
        Request { signers: PartySet::new([0]), ..base },
        Request { signers: PartySet::new([0, 3]), ..base },
        Request { committee: PartySet::new([0, 2, 3]), ..base },
        Request { committee: base.signers, ..base },
        Request { count: 0, ..base },
        Request { count: usize::MAX, ..base },
    ] {
        assert!(observe(&keys, 1, 1, |_| request).iter().all(|(result, ..)| is_refused(result)));
    }
}

#[test]
fn the_key_never_enters_a_box_weaker_than_its_threshold() {
    let three = PartySet::all(3);
    for (result, calls, _) in observe(&shares(3, 5)[..3], 1, 1, |_| Request::new(three, three, 1)) {
        assert!(is_refused(&result) && calls.is_empty());
    }

    let secret = SecretKey::generate(Scheme { variant: Variant::V3, ..SCHEME });
    let (keys, public_key) = (split(&secret, 3, 3).unwrap(), *secret.public_key());
    let terms = Terms { public_key, access: 3.into(), holders: 3 };
    memory::run(3, |mut net| {
        let me = net.me();
        let handover = hand_over(&mut net, &terms, Some(&keys[me])).unwrap().unwrap();
        let spy = &mut Spy::new(net, 1, 1);
        assert!(is_refused(&handover.finish(spy)));
        assert!(is_refused(&generate(spy, SCHEME, 3)));
        assert!(is_refused(&import(spy, 3, &public_key, 0, (me == 0).then_some(&secret))));
        assert!(is_refused(&crate::v3::sign(spy, &keys[me], three, RoundPrice::ZERO, b"m")));
        assert!(spy.calls.is_empty());
    });
}

#[test]
fn a_key_is_used_with_one_variant_only() {
    let secret = SecretKey::generate(Scheme { variant: Variant::V3, ..SCHEME });
    let keys = split(&secret, 2, 3).unwrap();
    assert!(observe(&keys, 1, 1, |_| two_of_three()).iter().all(|(result, ..)| is_refused(result)));
}

/// The two runs start from identical state, as after a restored backup, and even share the box's coins.
#[test]
fn sids_and_masks_are_fresh_in_every_run() {
    let keys = shares(2, 3);
    let [(first, _, first_opened), (second, _, second_opened)] =
        [(); 2].map(|()| observe(&keys, 1, 1, |_| two_of_three()).remove(0));
    assert_ne!(first.unwrap()[0].sid(), second.unwrap()[0].sid());
    for (a, b) in first_opened.iter().zip(&second_opened).rev().take(2) {
        assert!((0..a.rows()).all(|row| a.row(row) != b.row(row)));
    }
}

#[test]
fn parties_built_from_different_sources_agree_on_no_session() {
    for (sources, agreed) in [(crate::SOURCE_CHECKSUM, true), ("0123456789abcdef", false)] {
        let results = tf_net::memory::run(2, |mut net| {
            if net.me() == 0 {
                return crate::session::agree_on_name(&mut net, &[]).is_ok();
            }
            let nonces = net.exchange(&[1; 32]).unwrap().concat();
            let fields = [&net.name()[..], sources.as_bytes(), &nonces];
            net.exchange(&tf_core::shake::tagged_hash("threshold-faest session", &fields).bytes::<32>())
                .is_ok()
        });
        assert_eq!(results[0], agreed);
    }
}
