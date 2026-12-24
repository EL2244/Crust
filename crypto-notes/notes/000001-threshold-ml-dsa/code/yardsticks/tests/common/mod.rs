//! Whole runs through the meter, shared by the demo, the tests and the benchmark. Each run starts from
//! fresh keys and returns what a verifier needs. FROST signatures pass ed25519-dalek's strict verifier,
//! BLS signatures and certificates pass blst's own verifier, and each list passes AWS-LC's verifier, with
//! one signature of each list in turn checked by all three stock verifiers.
#![allow(dead_code)]

use blst::BLST_ERROR::BLST_SUCCESS;
use harness::meter::{Silence, all};
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use yardsticks::bls::{self, NAMESPACE, Registry, Sums};
use yardsticks::frost_keygen::{self as keygen, HostKey, Session};
use yardsticks::{Error, bls_keygen, frost, list};

/// A party's key and its proof of possession.
pub type Registration = (Vec<u8>, Vec<u8>);

/// The keys, the last message and its signature or certificate.
pub struct Output {
    pub keys: Vec<Vec<u8>>,
    pub message: [u8; 32],
    pub signature: Vec<u8>,
}

fn replies<T>(replies: Vec<Result<T, Silence<Error>>>) -> Result<Vec<T>, Error> {
    all(replies).map_err(|(_, silence)| match silence {
        Silence::Aborted(error) => error,
        Silence::Dropped => Error::Malformed,
    })
}

fn numbered(ids: &[usize], replies: Vec<Vec<u8>>) -> Vec<(u16, Vec<u8>)> {
    ids.iter().map(|i| *i as u16 + 1).zip(replies).collect()
}

/// ed25519-dalek's strict verifier.
pub fn ed25519_verifies(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let key = ed25519_dalek::VerifyingKey::try_from(key);
    let signature = ed25519_dalek::Signature::from_slice(signature);
    matches!((key, signature), (Ok(key), Ok(signature)) if key.verify_strict(message, &signature).is_ok())
}

/// The message as the library signs it: the length of the namespace, the namespace and the message.
fn framed(message: &[u8]) -> Vec<u8> {
    [&[NAMESPACE.len() as u8], NAMESPACE, message].concat()
}

/// blst's verifier under the standard ciphersuites with proofs of possession. Keys of 96 bytes are those
/// of MinSig, and keys of 48 bytes those of MinPk. Several keys are those of signers of one message.
pub fn blst_verifies(keys: &[&[u8]], message: &[u8], signature: &[u8]) -> bool {
    blst_accepts(keys, &[message], signature)
}

/// The same verifier on pairs of a key and its message.
pub fn blst_verifies_each(pairs: &[(&[u8], &[u8])], signature: &[u8]) -> bool {
    let (keys, messages): (Vec<_>, Vec<_>) = pairs.iter().copied().unzip();
    blst_accepts(&keys, &messages, signature)
}

/// One message for all keys, or one for each.
fn blst_accepts(keys: &[&[u8]], messages: &[&[u8]], signature: &[u8]) -> bool {
    let framed: Vec<Vec<u8>> = messages.iter().map(|message| framed(message)).collect();
    let messages: Vec<&[u8]> = framed.iter().map(|message| &message[..]).collect();
    macro_rules! check {
        ($engine:ident, $suite:expr) => {{
            let decoded: Result<Vec<_>, _> =
                keys.iter().map(|key| blst::$engine::PublicKey::key_validate(key)).collect();
            let (Ok(decoded), Ok(signature)) = (decoded, blst::$engine::Signature::from_bytes(signature))
            else {
                return false;
            };
            let all: Vec<_> = decoded.iter().collect();
            BLST_SUCCESS
                == match messages[..] {
                    [message] => signature.fast_aggregate_verify(true, message, $suite, &all),
                    _ => signature.aggregate_verify(true, &messages, $suite, &all, false),
                }
        }};
    }
    match keys.first().map(|key| key.len()) {
        Some(96) => check!(min_sig, b"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_POP_"),
        Some(48) => check!(min_pk, b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"),
        _ => false,
    }
}

/// A party knows the true host keys, and refuses a task that names others.
fn known(named: &[u8], hosts: &[u8]) -> Result<(), Error> {
    if named == hosts { Ok(()) } else { Err(Error::Malformed) }
}

/// Key generation without a dealer, then signatures by the first T parties.
pub fn frost(meter: &mut Meter, t: usize, n: usize, count: u64, seeds: Seeds) -> Result<Output, Error> {
    let everyone: Vec<usize> = (0..n).collect();
    let hosts: Vec<HostKey> = (0..n).map(|i| HostKey::new(&seeds.get("host", i, 0))).collect();
    let listed: Vec<[u8; 32]> = hosts.iter().map(HostKey::public).collect();
    meter.begin(Phase::Keygen);
    // The first message names the task: it carries the host keys, and each party checks them.
    let session = meter.coordinator(|| Session::new(t as u16, &listed))?;
    let started = meter.round_by_value(&everyone, vec![(); n], To::All(&listed.concat()), |i, (), hosts| {
        known(hosts, listed.as_flattened())?;
        let session = Session::new(t as u16, &listed)?;
        keygen::start(&session, i as u16 + 1, &seeds.get("dealing", i, 0))
    });
    let (dealt, dealings): (Vec<_>, Vec<_>) = replies(started)?.into_iter().unzip();
    let transcript = meter.coordinator(|| keygen::combine(&session, &dealings))?;
    let signed = meter.round_by_value(&everyone, dealt, To::All(&transcript), |i, state, transcript| {
        state.sign(&hosts[i], transcript).map(|(state, signature)| (state, signature.to_vec()))
    });
    let (signed, signatures): (Vec<_>, Vec<_>) = replies(signed)?.into_iter().unzip();
    let group = meter.coordinator(|| keygen::group(&session, &transcript, &signatures))?;
    let certificate = signatures.concat();
    let shares = meter.deliver_by_value(&everyone, signed, To::All(&certificate), |_, state, certificate| {
        state.finish(certificate).map_err(|(_, error)| error)
    });
    let shares = replies(shares)?;

    let signers = &everyone[..t];
    let mut output = Output { keys: vec![group.key().to_vec()], message: [0; 32], signature: Vec::new() };
    for counter in 0..count {
        meter.begin(Phase::Offline);
        let committed = meter.round_by_value(signers, vec![(); t], To::All(&[]), |i, (), _| {
            let (nonces, commitment) = shares[i].commit(&seeds.get("nonce", i, counter));
            Ok((nonces, commitment.to_vec()))
        });
        let (nonces, commitments): (Vec<_>, Vec<_>) = replies(committed)?.into_iter().unzip();
        let mut entries = Vec::new();
        for (id, commitment) in numbered(signers, commitments) {
            entries.push((id, commitment.try_into().map_err(|_| Error::Cheater(id))?));
        }
        // The coordinator checks the list, and hands it to the signers before the message is known.
        let list = frost::list(&entries);
        let checked = meter.coordinator(|| group.prepare(&list))?;
        let prepared = meter.deliver_by_value(signers, nonces, To::All(&list), |i, nonces, list| {
            shares[i].prepare(nonces, list)
        });
        let prepared = replies(prepared)?;
        // A signer keeps its share, the group key, its identifier, T and N, and until the message comes
        // also two nonces and the list.
        meter.store(32 + 32 + 3 * 2 + 64 + list.len());
        output.message = ct::open(seeds.get("message", 0, counter));
        meter.begin(Phase::Online);
        let answered =
            meter.round_by_value(signers, prepared, To::All(&output.message), |i, prepared, message| {
                shares[i].sign(prepared, message).map(|share| ((), share.to_vec()))
            });
        let mut parts = Vec::new();
        for (id, part) in numbered(signers, replies(answered)?.into_iter().map(|r| r.1).collect()) {
            parts.push(part.try_into().map_err(|_| Error::Cheater(id))?);
        }
        let signature = meter.coordinator(|| frost::aggregate(&group, &checked, &output.message, &parts))?;
        output.signature = signature.to_vec();
        assert!(ed25519_verifies(&output.keys[0], &output.message, &output.signature));
        meter.signed();
    }
    Ok(output)
}

/// Key generation of threshold BLS without a dealer.
pub fn bls_keys<V: Sums>(
    meter: &mut Meter,
    t: usize,
    n: usize,
    seeds: Seeds,
) -> Result<(bls::Group<V>, Vec<bls::KeyShare<V>>), Error> {
    let everyone: Vec<usize> = (0..n).collect();
    let mut hosts: Vec<_> = (0..n).map(|i| bls_keygen::HostKey::new(&seeds.get("host", i, 0))).collect();
    hosts.sort_by_cached_key(bls_keygen::HostKey::public);
    let listed: Vec<[u8; 64]> = hosts.iter().map(bls_keygen::HostKey::public).collect();
    let open = || bls_keygen::Session::<V>::new(0, t as u16, &listed);
    meter.begin(Phase::Keygen);
    // The first message names the task: it carries the host keys, and each party checks them.
    let session = meter.coordinator(open)?;
    let started = meter.round_by_value(&everyone, vec![(); n], To::All(&listed.concat()), |i, (), named| {
        known(named, listed.as_flattened())?;
        bls_keygen::start(&open()?, &hosts[i], &seeds.get("dealing", i, 0))
    });
    let (states, dealings): (Vec<_>, Vec<_>) = replies(started)?.into_iter().unzip();
    let routed = meter.coordinator(|| bls_keygen::route_dealings(&session, &dealings[..t]))?;
    let answered = meter.round_by_value(&everyone, states, To::Each(&routed), |_, s, m| s.acknowledge(m));
    let (mut states, answers): (Vec<_>, Vec<_>) = replies(answered)?.into_iter().unzip();
    let routed = meter.coordinator(|| bls_keygen::route_answers(&session, &answers))?;
    let logs = replies(meter.round(&everyone[..t], &mut states, To::Each(&routed), |_, s, m| s.log(m)))?;
    let weights = ct::open(seeds.get("batch", 0, 0));
    let group = meter.coordinator(|| bls_keygen::group(&session, &logs, &weights))?;
    let finished = meter.deliver_by_value(&everyone, states, To::All(&logs.concat()), |_, s, m| {
        s.finish(m).map_err(|(_, error)| error)
    });
    let (shares, keys): (Vec<_>, Vec<_>) = replies(finished)?.into_iter().unzip();
    assert!(keys.iter().all(|key| ct::open(*key == group.key())));
    Ok((group, shares))
}

/// Key generation without a dealer, then signatures by the first T parties.
pub fn bls_threshold<V: Sums>(
    meter: &mut Meter,
    t: usize,
    n: usize,
    count: u64,
    seeds: Seeds,
) -> Result<Output, Error> {
    bls_threshold_by::<V>(meter, (0..t).collect(), n, count, seeds)
}

/// The same, by the named parties in rising order.
pub fn bls_threshold_by<V: Sums>(
    meter: &mut Meter,
    signers: Vec<usize>,
    n: usize,
    count: u64,
    seeds: Seeds,
) -> Result<Output, Error> {
    let (group, mut shares) = bls_keys::<V>(meter, signers.len(), n, seeds)?;
    // A signer keeps its share and its identifier.
    meter.store(32 + 2);
    let mut output = Output { keys: vec![group.key()], message: [0; 32], signature: Vec::new() };
    for counter in 0..count {
        output.message = ct::open(seeds.get("message", 0, counter));
        meter.begin(Phase::Online);
        let parts = meter.round(&signers, &mut shares, To::All(&output.message), |_, s, m| Ok(s.sign(m)));
        let parts = numbered(&signers, replies(parts)?);
        output.signature = meter.coordinator(|| group.recover(&output.message, &parts))?;
        assert!(blst_verifies(&[&output.keys[0]], &output.message, &output.signature));
        meter.signed();
    }
    Ok(output)
}

/// The signers, what they registered, and the coordinator's registry.
type Registered<V> = (Vec<bls::Signer<V>>, Vec<Registration>, Registry<V>);

/// Registration of N keys with their proofs.
fn register<V: Sums>(meter: &mut Meter, n: usize, seeds: Seeds) -> Result<Registered<V>, Error> {
    let everyone: Vec<usize> = (0..n).collect();
    meter.begin(Phase::Keygen);
    let made = meter.round_by_value(&everyone, vec![(); n], To::All(&[]), |i, (), _| {
        let signer = bls::Signer::<V>::new(&seeds.get("key", i, 0));
        let (key, proof) = signer.registration();
        Ok((signer, [key, proof].concat()))
    });
    let (parties, registrations): (Vec<_>, Vec<_>) = replies(made)?.into_iter().unzip();
    let length = parties[0].registration().0.len();
    let pairs: Vec<Registration> = registrations
        .iter()
        .map(|r| {
            let (key, proof) = r.split_at(length.min(r.len()));
            (key.to_vec(), proof.to_vec())
        })
        .collect();
    let registry = meter.coordinator(|| Registry::<V>::new(&pairs, &ct::open(seeds.get("batch", 0, 0))))?;
    // A signer keeps its secret key.
    meter.store(32);
    Ok((parties, pairs, registry))
}

/// Registration, then certificates from the first T parties. It also returns the registrations, which a
/// verifier of a first certificate reads.
pub fn bls_aggregate<V: Sums>(
    meter: &mut Meter,
    t: usize,
    n: usize,
    count: u64,
    seeds: Seeds,
) -> Result<(Output, Vec<Registration>), Error> {
    let everyone: Vec<usize> = (0..n).collect();
    let (mut parties, pairs, registry) = register::<V>(meter, n, seeds)?;
    let keys: Vec<Vec<u8>> = pairs.iter().map(|(key, _)| key.clone()).collect();
    let mut output = Output { keys, message: [0; 32], signature: Vec::new() };
    for counter in 0..count {
        output.message = ct::open(seeds.get("message", 0, counter));
        meter.begin(Phase::Online);
        let signed =
            meter.round(&everyone[..t], &mut parties, To::All(&output.message), |_, p, m| Ok(p.sign(m)));
        let signed = numbered(&everyone[..t], replies(signed)?);
        output.signature = meter.coordinator(|| registry.certify(&output.message, &signed))?;
        registry.verify(t, &output.message, &output.signature)?;
        let signers: Vec<&[u8]> = output.keys[..t].iter().map(|key| &key[..]).collect();
        let sum = &output.signature[n.div_ceil(8)..];
        assert!(blst_verifies(&signers, &output.message, sum));
        meter.signed();
    }
    Ok((output, pairs))
}

/// The messages of the first T parties: the first 24 bytes of a common text, then the party's number.
pub fn messages(text: &[u8; 32], t: usize) -> Vec<Vec<u8>> {
    (0..t as u64).map(|i| [&text[..24], &i.to_le_bytes()].concat()).collect()
}

/// Each message beside the identifier of its signer.
pub fn by_id(messages: &[Vec<u8>]) -> Vec<(u16, &[u8])> {
    messages.iter().enumerate().map(|(i, message)| (i as u16 + 1, &message[..])).collect()
}

/// Each message beside the key of its signer.
pub fn by_key<'a>(keys: &'a [Vec<u8>], messages: &'a [Vec<u8>]) -> Vec<(&'a [u8], &'a [u8])> {
    keys.iter().zip(messages).map(|(key, message)| (&key[..], &message[..])).collect()
}

/// Registration, then aggregates in which each of the first T parties signs a message of its own. The
/// output holds the common text of the last messages.
pub fn bls_each<V: Sums>(
    meter: &mut Meter,
    t: usize,
    n: usize,
    count: u64,
    seeds: Seeds,
) -> Result<(Output, Registry<V>), Error> {
    let signers: Vec<usize> = (0..t).collect();
    let (mut parties, pairs, registry) = register::<V>(meter, n, seeds)?;
    let keys = pairs.into_iter().map(|(key, _)| key).collect();
    let mut output = Output { keys, message: [0; 32], signature: Vec::new() };
    for counter in 0..count {
        output.message = ct::open(seeds.get("message", 0, counter));
        let messages = messages(&output.message, t);
        meter.begin(Phase::Online);
        let signed = meter.round(&signers, &mut parties, To::Each(&messages), |_, p, m| Ok(p.sign(m)));
        let signed = replies(signed)?;
        output.signature = meter.coordinator(|| registry.aggregate_each(&by_id(&messages), &signed))?;
        assert!(blst_verifies_each(&by_key(&output.keys, &messages), &output.signature));
        meter.signed();
    }
    Ok((output, registry))
}

/// N stock keys, then lists from the first T parties.
pub fn list(meter: &mut Meter, t: usize, n: usize, count: u64, seeds: Seeds) -> Result<Output, Error> {
    let everyone: Vec<usize> = (0..n).collect();
    meter.begin(Phase::Keygen);
    let made = meter.round_by_value(&everyone, vec![(); n], To::All(&[]), |i, (), _| {
        let signer = list::Signer::new(&seeds.get("key", i, 0))?;
        let key = signer.public();
        Ok((signer, key))
    });
    let (mut parties, keys): (Vec<_>, Vec<_>) = replies(made)?.into_iter().unzip();
    // A signer keeps its key expanded, as FIPS 204 encodes a private key, and is timed that way.
    meter.store(4032);
    let mut output = Output { keys, message: [0; 32], signature: Vec::new() };
    for counter in 0..count {
        output.message = ct::open(seeds.get("message", 0, counter));
        meter.begin(Phase::Online);
        let signed = meter.round(&everyone[..t], &mut parties, To::All(&output.message), |_, p, m| p.sign(m));
        let signed = numbered(&everyone[..t], replies(signed)?);
        output.signature = meter.coordinator(|| list::certify(&output.keys, &output.message, &signed))?;
        list::verify(&output.keys, t, &output.message, &output.signature)?;
        let one = counter as usize % t;
        stock::assert_verifies(&output.keys[one], b"", &output.message, &signed[one].1);
        meter.signed();
    }
    Ok(output)
}
