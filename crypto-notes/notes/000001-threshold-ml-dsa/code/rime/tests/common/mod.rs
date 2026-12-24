//! The runs that the demo, the tests and the benchmark share: key generation through a coordinator, recovery from the
//! seed and the recovery data, and signing sessions until a stock ML-DSA verifier accepts.
use harness::meter::all;
use harness::seed::Seeds;
use harness::stock;
use harness::{Meter, Phase, To};
use rime::{Abort, Batch, Form, KeyGen, Next, Options, Relay, Session, Signer, Suite};

mod clear;
pub mod first;
pub mod open;
pub mod shaped;
pub mod waiting;

/// A party of the demo: its seed, then its run of key generation, then its share.
pub struct Party {
    /// The seed of the party.
    pub seed: [u8; 32],
    /// Its own copy of the group description, from a channel that it trusts.
    pub description: Vec<u8>,
    run: Option<KeyGen>,
    /// Its share, after recovery.
    pub signer: Option<Signer>,
    /// Its share under a suite of shaped nonces, after recovery.
    pub shaped: Option<rime::shaped::ShapedSigner>,
    /// Its share for sessions of the open form, after recovery.
    pub open: Option<rime::OpenSigner>,
    /// Its share for sessions of the clear form, after recovery.
    pub clear: Option<rime::ClearSigner>,
    /// The recovery data that it received.
    data: Vec<u8>,
}

impl Party {
    /// Recovery from the data that the coordinator sent, and the acknowledgement.
    fn recover(&mut self, suite: Suite, data: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        self.data = data.to_vec();
        if matches!(suite, Suite::Shaped65 | Suite::Shaped87 | Suite::ShapedFlags65 | Suite::ShapedFlags87) {
            let x = rime::shaped::ShapedSigner::recover(&self.seed, &self.description, data)?;
            return self.shaped.insert(x).signer().acknowledge(fresh);
        }
        if suite.form() == Form::Open {
            let x = rime::OpenSigner::recover(&self.seed, &self.description, data)?;
            return self.open.insert(x).acknowledge(fresh);
        }
        if suite.form() == Form::Clear {
            let x = rime::ClearSigner::recover(&self.seed, &self.description, data)?;
            return self.clear.insert(x).acknowledge(fresh);
        }
        self.signer.insert(Signer::recover(&self.seed, &self.description, data)?).acknowledge(fresh)
    }
}

/// The phase of a Commit. One session is committed ahead of each message, and the message waits for a repeat's Commit.
pub fn ahead(first: bool) -> Phase {
    if first { Phase::Offline } else { Phase::Online }
}

/// The time of all parties in some phases, shared among the t places of signers that they took in turn.
pub fn place_time(meter: &Meter, phases: &[Phase], t: usize) -> f64 {
    phases.iter().flat_map(|&p| &meter.of(p).cpu).sum::<f64>() / t as f64
}

/// What a run made last: the public key, and the context, message and signature of its last signature.
pub struct Made {
    /// The public key.
    pub pk: Vec<u8>,
    /// The context string of the last signature, after its stamp if it has one.
    pub ctx: Vec<u8>,
    /// The message of the last signature.
    pub message: Vec<u8>,
    /// The last signature.
    pub signature: Vec<u8>,
}

/// A value in the frame of a party on a step and a request, as a party that lies can form it.
pub fn frame(gid: &[u8; 64], party: u16, step: u16, request: &[u8], value: &[u8]) -> Vec<u8> {
    let (mut input, mut head) = ([&b"rime/keygen/reply"[..], &[0; 47]].concat(), [0; 64]);
    for part in [&gid[..], &party.to_le_bytes(), &step.to_le_bytes(), request] {
        input.extend((part.len() as u64).to_le_bytes());
        input.extend(part);
    }
    rime::parts::shake256(&input, &mut head);
    [&head[..], value].concat()
}

/// A key of the open form, with all its signers.
pub fn open_key(t: usize, n: usize, seeds: Seeds) -> (rime::Group, Vec<rime::OpenSigner>) {
    let (data, parties) = keygen(&mut Meter::new(n), Suite::Open65, false, t, n, seeds).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    (g, parties.into_iter().map(|p| p.open.unwrap()).collect())
}

/// The list of n parties that begins with those at the given places.
pub fn order(n: usize, first: &[usize]) -> Vec<u16> {
    let others = (0..n).filter(|i| !first.contains(i));
    first.iter().copied().chain(others).map(|i| i as u16 + 1).collect()
}

/// The places of the parties of a set.
pub fn members(set: u16) -> Vec<usize> {
    (0..16).filter(|i| set >> i & 1 == 1).collect()
}

/// The round of Offer, for the signers that have a request. It gives a reply for each signer, and begins the next part
/// of the offline phase if there was such a round ahead of the message.
fn offered<O: Send>(
    meter: &mut Meter,
    ids: &[usize],
    requests: &[Vec<u8>],
    offers: &mut [Option<O>],
    repeat: bool,
    step: impl Fn(usize, &[u8]) -> Result<(O, Vec<u8>), Abort> + Sync,
) -> Result<Vec<Vec<u8>>, (usize, harness::Silence<Abort>)> {
    let (who, asked): (Vec<usize>, Vec<_>) =
        ids.iter().zip(requests.iter().cloned()).filter(|x| !x.1.is_empty()).unzip();
    let mut replies = vec![Vec::new(); ids.len()];
    if !who.is_empty() {
        let moves = meter.round_by_value(&who, vec![(); who.len()], To::Each(&asked), |i, (), b| step(i, b));
        for (i, (offer, reply)) in who.iter().zip(all(moves)?) {
            offers[*i] = Some(offer);
            replies[ids.iter().position(|x| x == i).unwrap()] = reply;
        }
        if !repeat {
            meter.begin(Phase::Offline);
        }
    }
    Ok(replies)
}

/// Key generation and signatures on fresh keys. It gives the public key.
pub fn run(
    meter: &mut Meter,
    suite: Suite,
    t: usize,
    n: usize,
    signatures: u64,
    seeds: Seeds,
) -> Result<Vec<u8>, String> {
    Ok(run_made(meter, suite, false, t, n, signatures, seeds)?.pk)
}

/// The same, giving what the run made last; bound sets the option of bound sessions.
pub fn run_made(
    meter: &mut Meter,
    suite: Suite,
    bound: bool,
    t: usize,
    n: usize,
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let (data, mut parties) = keygen(meter, suite, bound, t, n, seeds)?;
    let signers: Vec<usize> = (0..t).collect();
    if suite.form() == Form::Stamped || suite.form() == Form::Plain {
        let (pk, signature) = sign_once(meter, &data, &parties, &signers, b"", signatures, seeds)?;
        let (stamp, _) = signature.split_at(signature.len() - 4627);
        let message = format!("message {}", signatures - 1).into_bytes();
        return Ok(Made { pk, ctx: stamp.to_vec(), message, signature });
    }
    sign_made(meter, &data, &mut parties, &signers, signatures, seeds)
}

/// Key generation through the coordinator, recovery of each party's share and the acknowledgements. It gives the
/// recovery data.
pub fn keygen(
    meter: &mut Meter,
    suite: Suite,
    bound: bool,
    t: usize,
    n: usize,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<Party>), String> {
    keygen_with(meter, suite, Options { bound, wanted: false, attempts: 0 }, t, n, seeds)
}

/// Key generation under the given options.
pub fn keygen_with(
    meter: &mut Meter,
    suite: Suite,
    options: Options,
    t: usize,
    n: usize,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<Party>), String> {
    // A run ends with no key where a share fails the key check, which happens with a small chance. The parties then
    // run again with new fresh bytes.
    let mut last = String::new();
    // The phase begins once, so that a run that ends with no key counts towards the cost of a key.
    meter.begin(Phase::Keygen);
    for attempt in 0..16 {
        match keygen_run(meter, suite, options, t, n, seeds, attempt) {
            Ok(done) => return Ok(done),
            Err(e) if e == "KeyCheck" => last = e,
            Err(e) => return Err(e),
        }
    }
    Err(last)
}

/// One run of key generation, on the fresh bytes of the given attempt.
pub fn keygen_run(
    meter: &mut Meter,
    suite: Suite,
    options: Options,
    t: usize,
    n: usize,
    seeds: Seeds,
    attempt: u64,
) -> Result<(Vec<u8>, Vec<Party>), String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let everyone: Vec<usize> = (0..n).collect();
    let seeds_of: Vec<[u8; 32]> = (0..n).map(|i| seeds.get("seed", i, 0)).collect();
    let keys = seeds_of.iter().map(rime::identity_key).collect::<Result<Vec<_>, _>>().map_err(err)?;
    // The parties agree on the description over a channel that they trust, so each keeps its own copy, and the
    // coordinator's first message only names the task.
    let description = rime::describe_with(suite, options, t as u8, b"demo", &keys);
    let mut parties: Vec<Party> = seeds_of
        .iter()
        .map(|&seed| {
            let description = description.clone();
            let (run, signer, shaped, open, clear) = (None, None, None, None, None);
            Party { seed, description, run, signer, shaped, open, clear, data: Vec::new() }
        })
        .collect();
    let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(err)?;
    let fresh: Vec<[u8; 32]> = (0..n).map(|i| seeds.get("run", i, attempt)).collect();
    let first = meter.round(&everyone, &mut parties, To::All(&[]), |i, p, _| {
        let (run, message) = KeyGen::start_at(i as u16 + 1, &p.seed, &p.description, &fresh[i])?;
        p.run = Some(run);
        Ok::<_, Abort>(message)
    });
    let mut messages = all(first).map_err(silent)?;
    let certifications = loop {
        let replies = meter.coordinator(|| relay.round(&messages)).map_err(err)?;
        let mut done = None;
        let next = meter.round(&everyone, &mut parties, To::Each(&replies), |_, p, reply| {
            match p.run.take().expect("a run").reply(reply)? {
                Next::Round(run, message) => {
                    p.run = Some(*run);
                    Ok::<_, Abort>(message)
                }
                Next::Certified(message) => Ok(message),
            }
        });
        messages = all(next).map_err(silent)?;
        if parties[0].run.is_none() {
            done = Some(messages.clone());
        }
        if let Some(done) = done {
            break done;
        }
    };
    let data = meter.coordinator(|| relay.finish(&certifications)).map_err(err)?;
    // Each party recovers from the data and acknowledges the key. It then joins all acknowledgements to its data.
    let fresh: Vec<[u8; 32]> = (0..n).map(|i| seeds.get("ack", i, attempt)).collect();
    let acks =
        meter.round(&everyone, &mut parties, To::All(&data), |i, p, data| p.recover(suite, data, &fresh[i]));
    let acks = all(acks).map_err(silent)?;
    meter.coordinator(|| rime::confirm(&description, &data, &acks)).map_err(err)?;
    let stored = meter.deliver(&everyone, &mut parties, To::All(&acks.concat()), |_, p, acks| {
        let acks: Vec<_> = acks.chunks(4627).map(<[u8]>::to_vec).collect();
        rime::confirm(&p.description, &p.data, &acks)
    });
    let confirmed = all(stored).map_err(silent)?;
    // The coordinator's load of the key counts here, once, so the runs of sessions load it again off the meter.
    let load = || match suite.form() {
        Form::Clear => rime::ClearGroup::new(&description, &data).map(drop),
        _ => rime::group(&description, &data).map(drop),
    };
    meter.coordinator(load).map_err(err)?;
    // A party keeps its seed, and the confirmed data, which hold the recovery data.
    meter.store(32 + confirmed[0].len());
    Ok((data, parties))
}

/// Signing sessions until each message has a signature that stock verifiers accept. The listed parties sign,
/// and in the open and clear forms others take the places of suspects. It gives the public key.
pub fn sign(
    meter: &mut Meter,
    data: &[u8],
    parties: &mut [Party],
    signers: &[usize],
    signatures: u64,
    seeds: Seeds,
) -> Result<Vec<u8>, String> {
    Ok(sign_made(meter, data, parties, signers, signatures, seeds)?.pk)
}

/// The same, giving what the sessions made last.
pub fn sign_made(
    meter: &mut Meter,
    data: &[u8],
    parties: &mut [Party],
    signers: &[usize],
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let (n, t) = (parties.len(), signers.len());
    let group = rime::group(&parties[0].description, data).map_err(err)?;
    let pk = group.public_key().to_vec();
    let suite = Suite::of(parties[0].description[1] % 32);
    if matches!(suite, Some(Suite::Shaped65 | Suite::Shaped87 | Suite::ShapedFlags65 | Suite::ShapedFlags87))
    {
        return shaped::sign(meter, data, parties, signers, signatures, seeds);
    }
    if group.row().form() == Form::Clear {
        return sign_clear(meter, data, parties, signers, 0, false, signatures, seeds);
    }
    if group.row().form() == Form::Open {
        let all: Vec<_> = parties.iter().map(|p| p.open.as_ref().expect("a share")).collect();
        let (message, signature) = open::sign(meter, &group, &all, signers, signatures, seeds)?;
        return Ok(Made { pk, ctx: Vec::new(), message, signature });
    }
    let signers = signers.to_vec();
    let set = signers.iter().map(|&i| 1u16 << i).sum::<u16>();
    let mut offers: Vec<Option<rime::Offer>> = (0..n).map(|_| None).collect();
    let mut handles = vec![Vec::new(); n];
    meter.begin(Phase::Offline);
    let firsts = meter.round_by_value(&signers, vec![(); t], To::All(&[]), |i, (), _| {
        Ok::<_, Abort>(parties[i].signer.as_ref().unwrap().offer(&seeds.get("handle", i, 0)))
    });
    for (&i, first) in signers.iter().zip(all(firsts).map_err(silent)?) {
        (offers[i], handles[i]) = (Some(first.0), first.1);
    }
    let (mut session_number, mut last) = (0u64, (Vec::new(), Vec::new()));
    for count in 0..signatures {
        let (message, first) = (format!("message {count}").into_bytes(), session_number + 1);
        loop {
            session_number += 1;
            meter.begin(ahead(session_number == first));
            let salts: Vec<[u8; 32]> =
                signers.iter().map(|&i| ct::open(seeds.get("salt", i, session_number))).collect();
            let offered: Vec<Vec<u8>> = signers.iter().map(|&i| handles[i].clone()).collect();
            let (mut session, requests) =
                meter.coordinator(|| Session::begin(&group, set, &offered, &salts)).map_err(err)?;
            let states: Vec<_> = signers.iter().map(|&i| offers[i].take().unwrap()).collect();
            let moves = meter.round_by_value(&signers, states, To::Each(&requests), |i, o, req| {
                let (signer, fresh) =
                    (parties[i].signer.as_ref().unwrap(), seeds.get("handle", i, session_number));
                let q = signer.hedged(&o, req, &seeds.get("hedge", i, session_number))?;
                let (c, next, value) = rime::unless_stuck(&q, signer.commit(o, &q, &fresh))?;
                Ok::<_, Abort>(((c, next), value))
            });
            let moves = all(moves).map_err(silent)?;
            let mut committed = Vec::new();
            let mut values = Vec::new();
            for (&i, ((c, next), value)) in signers.iter().zip(moves) {
                committed.push(c);
                offers[i] = Some(next);
                values.push(value);
            }
            let next = meter.coordinator(|| session.committed(&group, &values)).map_err(err)?;
            for (&i, hd) in signers.iter().zip(next) {
                handles[i] = hd;
            }
            meter.begin(Phase::Online);
            let requests = meter.coordinator(|| session.reveal(b"", &message)).map_err(err)?;
            let moves = meter.round_by_value(&signers, committed, To::Each(&requests), |i, c, req| {
                let signer = parties[i].signer.as_ref().unwrap();
                let q = signer.read_reveal(c, req)?;
                signer.reveal(q, group.gid(), set, b"", &message)
            });
            let moves = all(moves).map_err(silent)?;
            let (revealed, values): (Vec<_>, Vec<_>) = moves.into_iter().unzip();
            // A session in which no attempt has a challenge fails, and the next one begins.
            let requests = match meter.coordinator(|| session.revealed(&group, &values)) {
                Ok(requests) => requests,
                Err(Abort::Nobody) => continue,
                Err(e) => return Err(err(e)),
            };
            let signature = if group.row().form() == Form::Masked {
                let replies = meter.round_by_value(&signers, revealed, To::Each(&requests), |i, r, req| {
                    Ok::<_, Abort>(((), parties[i].signer.as_ref().unwrap().sign(r, req)?))
                });
                let values: Vec<Vec<u8>> = all(replies).map_err(silent)?.into_iter().map(|x| x.1).collect();
                meter.coordinator(|| session.signed(&group, &values)).map_err(err)?
            } else {
                let moves = meter.round_by_value(&signers, revealed, To::Each(&requests), |i, r, req| {
                    parties[i].signer.as_ref().unwrap().flag(r, req)
                });
                let (flagged, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
                match meter.coordinator(|| session.flagged(&group, &values)).map_err(err)? {
                    None => None,
                    Some(requests) => {
                        let replies =
                            meter.round_by_value(&signers, flagged, To::Each(&requests), |i, f, req| {
                                Ok::<_, Abort>(((), parties[i].signer.as_ref().unwrap().respond_to(f, req)?))
                            });
                        let values: Vec<Vec<u8>> =
                            all(replies).map_err(silent)?.into_iter().map(|x| x.1).collect();
                        meter.coordinator(|| session.responded(&group, &values)).map_err(err)?
                    }
                }
            };
            let (made, passed) = session.attempts();
            meter.attempts(made, passed);
            if let Some(sig) = signature {
                stock::assert_verifies(&pk, b"", &message, &sig);
                meter.signed();
                last = (message.clone(), sig);
                break;
            }
        }
    }
    Ok(Made { pk, ctx: Vec::new(), message: last.0, signature: last.1 })
}

/// Sessions with one round after each message, and Commit (with Bind in the stamped form) ahead of it. It gives the
/// public key and the last signature, which is on "message" followed by the number of signatures less one.
pub fn sign_once(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    signers: &[usize],
    ctx: &[u8],
    signatures: u64,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<u8>), String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let signer = |i: usize| parties[i].signer.as_ref().unwrap();
    let group = rime::group(&parties[0].description, data).map_err(err)?;
    let set = signers.iter().map(|&i| 1u16 << i).sum::<u16>();
    meter.begin(Phase::Offline);
    let firsts = meter.round_by_value(signers, vec![(); signers.len()], To::All(&[]), |i, (), _| {
        Ok::<_, Abort>(signer(i).offer(&seeds.get("handle", i, 0)))
    });
    let (mut offers, mut handles): (Vec<_>, Vec<_>) = all(firsts).map_err(silent)?.into_iter().unzip();
    let (mut session, mut count, mut last, mut first) = (0, 0, Vec::new(), 1);
    while count < signatures {
        session += 1;
        meter.begin(ahead(session == first));
        let salts: Vec<[u8; 32]> = signers.iter().map(|&i| ct::open(seeds.get("salt", i, session))).collect();
        let (batch, requests) =
            meter.coordinator(|| Batch::begin(&group, set, &handles, &salts)).map_err(err)?;
        let moves = meter.round_by_value(signers, offers, To::Each(&requests), |i, o, request| {
            let request = &signer(i).hedged(&o, request, &seeds.get("hedge", i, session))?;
            let (drawn, next, value) = rime::unless_stuck(
                request,
                signer(i).commit_once(o, request, &seeds.get("handle", i, session)),
            )?;
            Ok::<_, Abort>(((drawn, next), value))
        });
        let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        let drawn: Vec<_>;
        (drawn, offers) = states.into_iter().unzip();
        let listed;
        (listed, handles) = meter.coordinator(|| batch.committed(&group, &values)).map_err(err)?;
        let message = format!("message {count}").into_bytes();
        let (signing, moves);
        if group.row().form() == Form::Plain {
            meter.begin(Phase::Online);
            let (salt, requests);
            salt = ct::open(seeds.get("content", 0, session));
            (signing, requests) =
                meter.coordinator(|| listed.sign_plain(&group, &salt, ctx, &message)).map_err(err)?;
            moves = meter.round_by_value(signers, drawn, To::Each(&requests), |i, d, request| {
                Ok::<_, Abort>((
                    (),
                    signer(i).sign_once(signer(i).ask_plain(d, request)?, group.gid(), set, ctx, &message)?,
                ))
            });
        } else {
            let requests = meter.coordinator(|| listed.bind());
            let binds = meter.round_by_value(signers, drawn, To::Each(&requests), |i, d, request| {
                signer(i).bind(d, request)
            });
            let (bound, values): (Vec<_>, Vec<_>) = all(binds).map_err(silent)?.into_iter().unzip();
            let ready = meter.coordinator(|| listed.bound(&group, &values)).map_err(err)?;
            meter.begin(Phase::Online);
            let requests;
            (signing, requests) =
                meter.coordinator(|| ready.sign(&group, ctx, &message)).map_err(|e| err(e.abort))?;
            moves = meter.round_by_value(signers, bound, To::Each(&requests), |i, b, request| {
                Ok::<_, Abort>((
                    (),
                    signer(i).sign_once(signer(i).ask(b, request)?, group.gid(), set, ctx, &message)?,
                ))
            });
        }
        let values: Vec<Vec<u8>> = all(moves).map_err(silent)?.into_iter().map(|x| x.1).collect();
        // An attempt passes where every signer's accept bit is set.
        let k = group.row().attempts();
        let set = |v: &Vec<u8>, a: usize| v.get(a / 8).is_some_and(|b| (b >> (a % 8)) & 1 == 1);
        let passed = (0..k).filter(|&a| values.iter().all(|v| set(v, a))).count();
        meter.attempts(k as u64, passed as u64);
        if let Some(sig) = meter.coordinator(|| signing.signed(&group, &values)).map_err(err)? {
            let (stamp, plain) = sig.split_at(sig.len() - 4627);
            assert!(stamp.is_empty() || rime::verify_stamped(group.public_key(), ctx, &message, &sig));
            stock::assert_verifies(group.public_key(), &[stamp, ctx].concat(), &message, plain);
            meter.signed();
            (count, last, first) = (count + 1, sig, session + 1);
        }
    }
    Ok((group.public_key().to_vec(), last))
}

/// Signatures of two parties in one round trip after the message: the coordinator runs beside the first, own, and
/// sends the second, the peer, its Reveal request with own's Reveal value. Own's steps count as the coordinator's,
/// since they run on its machine. It gives what the sessions made last.
pub fn sign_pair(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    pair: [usize; 2],
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let group = rime::group(&parties[0].description, data).map_err(err)?;
    let pk = group.public_key().to_vec();
    let set = (1u16 << pair[0]) | (1u16 << pair[1]);
    let masked = group.row().form() == Form::Masked;
    let (own, peer) = (parties[pair[0]].signer.as_ref().unwrap(), parties[pair[1]].signer.as_ref().unwrap());
    meter.begin(Phase::Offline);
    let (mut o1, mut h1) = meter.coordinator(|| own.offer(&seeds.get("handle", pair[0], 0)));
    // What own hands to the coordinator passes no wire, and is public all the same.
    ct::open_slice(&h1);
    let offered = meter.round_by_value(&[pair[1]], vec![()], To::All(&[]), |i, (), _| {
        Ok::<_, Abort>(peer.offer(&seeds.get("handle", i, 0)))
    });
    let (mut o2, mut h2) = all(offered).map_err(silent)?.remove(0);
    let (mut session_number, mut last) = (0u64, (Vec::new(), Vec::new()));
    for count in 0..signatures {
        let (message, first) = (format!("message {count}").into_bytes(), session_number + 1);
        loop {
            session_number += 1;
            meter.begin(ahead(session_number == first));
            let salts = [
                ct::open(seeds.get("salt", pair[0], session_number)),
                ct::open(seeds.get("salt", pair[1], session_number)),
            ];
            let (mut session, requests) = meter
                .coordinator(|| Session::begin(&group, set, &[h1.clone(), h2.clone()], &salts))
                .map_err(err)?;
            let (c1, next1, v1) = meter
                .coordinator(|| {
                    let fresh = seeds.get("next", pair[0], session_number);
                    let q = own.hedged(&o1, &requests[0], &seeds.get("hedge", pair[0], session_number))?;
                    rime::unless_stuck(&q, own.commit(o1, &q, &fresh))
                })
                .map_err(err)?;
            ct::open_slice(&v1);
            let moves = meter.round_by_value(&[pair[1]], vec![o2], To::Each(&requests[1..]), |i, o, req| {
                let req = &peer.hedged(&o, req, &seeds.get("hedge", i, session_number))?;
                let (c, next, value) =
                    rime::unless_stuck(req, peer.commit(o, req, &seeds.get("next", i, session_number)))?;
                Ok::<_, Abort>(((c, next), value))
            });
            let ((c2, next2), v2) = all(moves).map_err(silent)?.remove(0);
            let handles = meter.coordinator(|| session.committed(&group, &[v1, v2])).map_err(err)?;
            (o1, o2, h1, h2) = (next1, next2, handles[0].clone(), handles[1].clone());
            meter.begin(Phase::Online);
            let reveals = meter.coordinator(|| session.reveal(b"", &message)).map_err(err)?;
            let (r1, x1) = meter
                .coordinator(|| {
                    own.reveal(own.read_reveal(c1, &reveals[0])?, group.gid(), set, b"", &message)
                })
                .map_err(err)?;
            let request = meter
                .coordinator(|| session.pair_request(&group, own.party(), &reveals[1], &x1))
                .map_err(err)?;
            let replies = meter.round_by_value(&[pair[1]], vec![c2], To::All(&request), |_, c, b| {
                let (q, other) = peer.read_pair(c, b)?;
                if masked {
                    return Ok::<_, Abort>((
                        None,
                        peer.reveal_and_sign(q, group.gid(), set, b"", &message, &other)?,
                    ));
                }
                peer.reveal_and_flag(q, group.gid(), set, b"", &message, &other)
                    .map(|(flagged, value)| (Some(flagged), value))
            });
            let (f2, reply) = all(replies).map_err(silent)?.remove(0);
            let (x2, v2) =
                meter.coordinator(|| session.split_reply(pair[1] as u16 + 1, &reply)).map_err(err)?;
            let signs = match meter.coordinator(|| session.revealed(&group, &[x1, x2])) {
                Ok(signs) => signs,
                Err(Abort::Nobody) => continue,
                Err(e) => return Err(err(e)),
            };
            let signature = if let Some(f2) = f2 {
                let (f1, v1) = meter.coordinator(|| own.flag(r1, &signs[0])).map_err(err)?;
                match meter.coordinator(|| session.flagged(&group, &[v1, v2])).map_err(err)? {
                    None => None,
                    Some(wants) => {
                        let z2 = meter.round_by_value(&[pair[1]], vec![f2], To::All(&wants[1]), |_, f, b| {
                            Ok::<_, Abort>(((), peer.respond_to(f, b)?))
                        });
                        let z2 = all(z2).map_err(silent)?.remove(0).1;
                        let z1 = meter.coordinator(|| own.respond_to(f1, &wants[0])).map_err(err)?;
                        ct::open_slice(&z1);
                        meter.coordinator(|| session.responded(&group, &[z1, z2])).map_err(err)?
                    }
                }
            } else {
                let v1 = meter.coordinator(|| own.sign(r1, &signs[0])).map_err(err)?;
                ct::open_slice(&v1);
                meter.coordinator(|| session.signed(&group, &[v1, v2])).map_err(err)?
            };
            let (made, passed) = session.attempts();
            meter.attempts(made, passed);
            if let Some(sig) = signature {
                stock::assert_verifies(&pk, b"", &message, &sig);
                meter.signed();
                last = (message.clone(), sig);
                break;
            }
        }
    }
    Ok(Made { pk, ctx: Vec::new(), message: last.0, signature: last.1 })
}

/// Clear signatures in a mode, first by those listed. With complain, the second signer complains falsely.
#[allow(clippy::too_many_arguments)]
pub fn sign_clear(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    signers: &[usize],
    mode: u8,
    complain: bool,
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let c = rime::ClearGroup::new(&parties[0].description, data).map_err(err)?;
    let all: Vec<_> = parties.iter().map(|p| p.clear.as_ref().expect("a share")).collect();
    let (message, signature) = clear::sign(meter, &c, &all, signers, mode, complain, signatures, seeds)?;
    Ok(Made { pk: c.group().public_key().to_vec(), ctx: Vec::new(), message, signature })
}

/// Key generation and signatures of the clear form in a mode.
pub fn run_clear(
    meter: &mut Meter,
    suite: Suite,
    t: usize,
    n: usize,
    mode: u8,
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let (data, parties) = keygen(meter, suite, false, t, n, seeds)?;
    let signers: Vec<usize> = (0..t).collect();
    sign_clear(meter, &data, &parties, &signers, mode, false, signatures, seeds)
}
