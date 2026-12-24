//! Making key shares for a new or an existing key.
//!
//! All key holders and helpers take part in [`generate`] and [`import`], and a party's number on the
//! box's channels becomes its identity. Each party then saves its share and calls [`confirm`].

use crate::codec::{SecretBytes, take_rows};
use crate::key::shamir_point;
use crate::session::agree_on_name;
use crate::{Access, KeyShare, PartyId};
use faest::{PublicKey, Scheme, SecretKey};
use tf_circuit::owf;
use tf_core::guard::{guarded, guarded_deep};
use tf_core::{BitMatrix, Gf128, ct, prg::os_random};
use tf_mpc::{Abb, Field, Input, Product, Shared};
use tf_net::{Error, Net, Result, cheat, ensure};

/// Generates a key that nobody ever holds, for a threshold or any other [`Access`].
///
/// Do not publish the public key until [`confirm`] has succeeded.
pub fn generate(abb: &mut dyn Abb, scheme: Scheme, access: impl Into<Access>) -> Result<KeyShare> {
    guarded_deep(|| generate_inner(abb, scheme, access))
}

fn generate_inner(abb: &mut dyn Abb, scheme: Scheme, access: impl Into<Access>) -> Result<KeyShare> {
    let access = access.into();
    let group = begin(abb, scheme, access, b"generate")?;
    // A quarter of all keys are forbidden, so an honest box runs out with probability 2^-128.
    let mut candidates = 0..64;
    let k = loop {
        candidates.next().ok_or(Error::Refused("all 64 candidates for the key are forbidden"))?;
        let k = abb.random(1, 128)?;
        let forbidden = is_forbidden(abb, &k)?;
        if !abb.open(&[&forbidden])?[0].get(0, 0) {
            break k;
        }
    };
    let x = abb.random(1, 128)?;
    let x = open_block(abb, &x)?;
    let y = owf::output(abb, &scheme.params, &k, &x)?;
    let y = open_block(abb, &y)?;
    distribute(abb, PublicKey { scheme, x, y }, group, access, &k)
}

/// Shares the existing key of `owner`, who alone passes `secret`.
///
/// The box checks the key against `public_key` and draws all randomness, so the owner cannot hand
/// out bad shares. The threshold protects nothing until the owner erases the key, which it should do
/// only after [`confirm`] has succeeded. The key must never have been used with another scheme.
pub fn import(
    abb: &mut dyn Abb,
    access: impl Into<Access>,
    public_key: &PublicKey,
    owner: PartyId,
    secret: Option<&SecretKey>,
) -> Result<KeyShare> {
    guarded_deep(|| import_inner(abb, access, public_key, owner, secret))
}

fn import_inner(
    abb: &mut dyn Abb,
    access: impl Into<Access>,
    public_key: &PublicKey,
    owner: PartyId,
    secret: Option<&SecretKey>,
) -> Result<KeyShare> {
    let access = access.into();
    let is_owner = abb.net().me() == usize::from(owner);
    if usize::from(owner) >= abb.net().parties()
        || secret.map(SecretKey::public_key) != is_owner.then_some(public_key)
    {
        return Err(Error::Refused("exactly the owner must supply the key for this public key and scheme"));
    }
    let purpose = [&b"import"[..], &[owner], &public_key.to_bytes()].concat();
    let group = begin(abb, public_key.scheme, access, &purpose)?;
    let mut value = secret.map(|secret| {
        let mut k = BitMatrix::from_bytes(1, 128, secret.secret());
        cheat::point_words("imported key", k.words_mut());
        k
    });
    let k = abb.input(&[Input { owner: owner.into(), shape: (1, 128), value: value.as_ref() }]);
    value.iter_mut().for_each(|k| ct::wipe(k.words_mut()));
    let k = k?.remove(0);
    // Only the owner can change k, and it knows k, so this check needs no mask.
    ensure(is_key_of(abb, public_key, &k)?, "validation of the imported key")?;
    distribute(abb, *public_key, group, access, &k)
}

/// Tells the other parties that this party has **durably saved** `share`, and waits until each has
/// said the same. Success means that every honest party has saved its share.
///
/// On failure, keep the share. A corrupt party can confirm to some parties only, and those will start
/// using the key.
pub fn confirm(net: &mut Net, share: &KeyShare) -> Result<()> {
    guarded(|| confirm_inner(net, share))
}

fn confirm_inner(net: &mut Net, share: &KeyShare) -> Result<()> {
    if (net.parties(), net.me()) != (share.parties, share.me) {
        return Err(Error::Refused("the channels do not connect this party to its whole group"));
    }
    net.meter().stage("keygen");
    let digest = share.group_digest();
    ensure(net.exchange(&digest)?.iter().all(|theirs| *theirs == digest), "confirmation of the public key")
}

/// Splits an existing key on one machine, like FROST's trusted dealer. Share `i` is for party `i`.
///
/// The key must never have been used with another scheme.
pub fn split(secret: &SecretKey, access: impl Into<Access>, parties: usize) -> Result<Vec<KeyShare>> {
    guarded(|| split_inner(secret, access, parties))
}

fn split_inner(secret: &SecretKey, access: impl Into<Access>, parties: usize) -> Result<Vec<KeyShare>> {
    let (public_key, access) = (*secret.public_key(), access.into());
    check_shape(access, parties)?;
    let (k, xi) = (Gf128::from_bytes(*secret.secret()), uniform_element());
    let mut secrets = BitMatrix::from_elements(&[k, xi, xi * (k ^ (xi * xi))]);
    let mut coins = BitMatrix::zero(3 * (access.threshold - 1), 128);
    coins.words_mut().fill_with(|| u64::from_le_bytes(os_random()));
    let group = os_random();
    let mut pairs: Vec<[u8; 32]> = (0..parties * parties).map(|_| os_random()).collect();
    let pair_key = |i: usize, j: usize| pairs[i.min(j) * parties + i.max(j)];
    let share = |me: PartyId| {
        let pair_keys = (0..parties).map(|other| pair_key(usize::from(me), other)).collect();
        let mut share = KeyShare {
            public_key,
            group,
            parties,
            access,
            me: me.into(),
            secrets: Box::default(),
            pair_keys,
        };
        if share.holders().contains(me) {
            *share.secrets = take_rows(deal(&secrets, &coins, me));
        }
        share
    };
    let shares = (0..parties as PartyId).map(share).collect();
    ct::wipe(secrets.words_mut());
    ct::wipe(coins.words_mut());
    ct::wipe(&mut pairs);
    Ok(shares)
}

/// Long-term secrets come straight from the operating system, so that no two share a 128-bit stream key.
pub(crate) fn uniform_element() -> Gf128 {
    Gf128::from_bytes(os_random())
}

pub(crate) fn check_shape(access: Access, parties: usize) -> Result<()> {
    if !access.fits(parties) {
        return Err(Error::Refused("the threshold or the number of parties is out of range"));
    }
    Ok(())
}

/// The whole key is in the box, so the box must withstand every set that is too small to sign.
pub(crate) fn check_box(abb: &dyn Abb, threshold: usize) -> Result<()> {
    if abb.corruptions() < threshold - 1 {
        return Err(Error::Refused("the MPC tolerates fewer corruptions than the threshold promises"));
    }
    Ok(())
}

/// Checks the parameters and agrees on them. Returns the name of the new group.
pub(crate) fn begin(abb: &mut dyn Abb, scheme: Scheme, access: Access, purpose: &[u8]) -> Result<[u8; 32]> {
    check_shape(access, abb.net().parties())?;
    check_box(abb, access.threshold)?;
    abb.net().meter().stage("keygen");
    agree_on_name(abb.net(), &[purpose, &scheme.id(), &access.to_bytes()])
}

/// Tags `k`, and opens to each key holder its shares.
pub(crate) fn distribute(
    abb: &mut dyn Abb,
    public_key: PublicKey,
    group: [u8; 32],
    access: Access,
    k: &Shared,
) -> Result<KeyShare> {
    let (parties, me) = (abb.net().parties(), abb.net().me());
    let pair_keys = exchange_pair_keys(abb.net())?;
    let xi = abb.random(1, 128)?;
    let secrets = Shared::stack(&[k, &xi, &tag(abb, k, &xi)?]);
    let coins = abb.random(3 * (access.threshold - 1), 128)?;
    let mut share = KeyShare {
        public_key,
        group,
        parties,
        access,
        me,
        secrets: Box::default(),
        pair_keys: pair_keys.as_chunks().0.to_vec(),
    };
    for holder in share.holders().iter() {
        let dealt = Shared::combine(&[&secrets, &coins], |m| deal(m[0], m[1], holder));
        if let Some(dealt) = abb.open_to(holder.into(), &dealt)? {
            *share.secrets = take_rows(dealt);
        }
    }
    Ok(share)
}

/// A 32-byte key for each party, which is the sum of a fresh part from each of the two.
pub(crate) fn exchange_pair_keys(net: &mut Net) -> Result<SecretBytes> {
    let mut keys = SecretBytes(vec![0; 32 * net.parties()]);
    keys.0.as_chunks_mut::<32>().0.fill_with(os_random);
    for peer in net.peers() {
        net.send(peer, &keys[32 * peer..][..32])?;
    }
    for peer in net.peers() {
        let part = SecretBytes(net.recv(peer, 32)?);
        keys.0[32 * peer..].iter_mut().zip(part.iter()).for_each(|(byte, theirs)| *byte ^= theirs);
    }
    Ok(keys)
}

/// The Shamir shares of `party` for the three `secrets`, with `coins` as the polynomials' other
/// coefficients. Linear in both.
fn deal(secrets: &BitMatrix, coins: &BitMatrix, party: PartyId) -> BitMatrix {
    let mut coefficients = [secrets.to_elements(), coins.to_elements()];
    let mut shares = [Gf128::ZERO; 3];
    for coefficient in coefficients.iter().flat_map(|part| part.chunks(3)).rev() {
        shares = std::array::from_fn(|i| (shares[i] * shamir_point(party)) ^ coefficient[i]);
    }
    coefficients.iter_mut().for_each(|part| ct::wipe(part));
    BitMatrix::from_elements(&shares)
}

/// `xi k + xi^3`. Squaring is linear, so this takes one product.
pub(crate) fn tag(abb: &mut dyn Abb, k: &Shared, xi: &Shared) -> Result<Shared> {
    let square = xi.map(|plane| {
        let xi = plane.to_elements()[0];
        BitMatrix::from_elements(&[xi * xi])
    });
    abb.gf128_mul(xi, &(square ^ k))
}

/// Zero if the rows of `secrets` are `k`, `xi` and their tag. Otherwise uniform, because the difference
/// is multiplied by a fresh secret so that opening it says nothing about `k` or `xi`.
pub(crate) fn masked_tag_error(abb: &mut dyn Abb, secrets: &Shared) -> Result<Shared> {
    let [k, xi, claimed] = [0, 1, 2].map(|row| secrets.select_rows([row]));
    let difference = tag(abb, &k, &xi)? ^ &claimed;
    let mask = abb.random(1, 128)?;
    abb.gf128_mul(&mask, &difference)
}

/// Whether `k` is a valid key for `public_key`. This reveals the one-way function of `k`.
pub(crate) fn is_key_of(abb: &mut dyn Abb, public_key: &PublicKey, k: &Shared) -> Result<bool> {
    let forbidden = is_forbidden(abb, k)?;
    let y = owf::output(abb, &public_key.scheme.params, k, &public_key.x)?;
    let opened = abb.open(&[&forbidden, &y])?;
    Ok(!opened[0].get(0, 0) && opened[1].row_bytes(0) == public_key.y)
}

/// FAEST excludes keys whose two lowest bits are both set.
fn is_forbidden(abb: &mut dyn Abb, k: &Shared) -> Result<Shared> {
    let (scalar, vector) = (&k.slice_lanes(0..1), &k.slice_lanes(1..2));
    Ok(abb.mul(&[Product { field: Field::Gf2, scalar, vector }])?.remove(0))
}

fn open_block(abb: &mut dyn Abb, block: &Shared) -> Result<[u8; 16]> {
    Ok(abb.open(&[block])?[0].to_elements()[0].to_bytes())
}
