//! A slip of a host, and refusals on bytes that others can change, played against the crate rime at 2 of 3 through its
//! public calls. The variants name-* let a refusal name the party whose value fails, where the crate names none.
use harness::stock;
use rime::{Abort, Digest, Key, KeyGen, Next, Relay, Session, Signer, Suite};

const SEEDS: [Key; 3] = [[1; 32], [2; 32], [3; 32]];

fn description(bound: bool) -> Vec<u8> {
    let keys: Vec<_> = SEEDS.iter().map(|s| rime::identity_key(s).unwrap()).collect();
    rime::describe(Suite::Masked65, bound, 2, b"hosts", &keys)
}

/// A run of key generation. Before each round, edit gets the number of the round, the messages of all rounds so far,
/// and may change the last ones.
fn run(d: &[u8], edit: impl Fn(usize, &mut [Vec<Vec<u8>>])) -> Result<Vec<u8>, Abort> {
    let mut relay = Relay::new(d)?;
    let start = |(i, s)| KeyGen::start_at(i as u16 + 1, s, d, &[7; 32]).unwrap();
    let (mut runs, first): (Vec<_>, Vec<_>) = SEEDS.iter().enumerate().map(start).unzip();
    let mut sent = vec![first];
    for round in 1..=4 {
        edit(round, &mut sent);
        let replies = relay.round(&sent[round - 1])?;
        let mut next = Vec::new();
        for (run, reply) in std::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply)? {
                Next::Round(run, message) => {
                    runs.push(*run);
                    next.push(message);
                }
                Next::Certified(message) => next.push(message),
            }
        }
        sent.push(next);
    }
    relay.finish(&sent[4])
}

/// Prints the outcome of a play, and holds it against the one of the crate as built unless a variant runs.
fn outcome<T: std::fmt::Debug + PartialEq>(play: &str, got: T, built: T) {
    println!("play: {play}: {got:?}");
    assert!(got == built || std::env::var_os("PLAY_REPORT").is_some());
}

/// A message that the application has approved under the published gid, for parties 1 and 2 and the empty context.
type Word = Option<&'static [u8]>;

/// What a host does if it has no word.
#[derive(Clone, Copy, PartialEq)]
enum Host {
    /// It makes no call.
    Stops,
    /// It passes empty strings, beside the published gid and the set that the request names.
    Empty,
    /// It passes empty strings, and zeros for the gid and the set.
    Zeros,
}

/// Sessions of parties 1 and 2 on a request for msg, until one signs. Edit may change the replies to Reveal.
fn sign(
    bound: bool,
    word: Word,
    host: Host,
    msg: &[u8],
    edit: impl Fn(&mut [Vec<u8>]),
) -> Result<bool, Abort> {
    let d = description(bound);
    let data = run(&d, |_, _| ())?;
    let g = rime::group(&d, &data)?;
    let published = *g.gid();
    let p = [Signer::recover(&SEEDS[0], &d, &data)?, Signer::recover(&SEEDS[1], &d, &data)?];
    for n in 0..4 {
        let ((o1, h1), (o2, h2)) = (p[0].offer(&[4 * n; 48]), p[1].offer(&[4 * n + 1; 48]));
        let (mut s, q) = Session::begin(&g, 0b11, &[h1, h2], &[[n; 32]; 2])?;
        let (a, b) = (p[0].commit(o1, &q[0], &[4 * n + 2; 48])?, p[1].commit(o2, &q[1], &[4 * n + 3; 48])?);
        s.committed(&g, &[a.2, b.2])?;
        let (mut states, mut values) = (Vec::new(), Vec::new());
        for ((x, state), q) in p.iter().zip([a.0, b.0]).zip(s.reveal(b"", msg)?) {
            let pending = x.read_reveal(state, &q)?;
            let (gid, set, approved) = match (word, host) {
                (Some(approved), _) => (published, 0b11, approved),
                (None, Host::Stops) => return Ok(false),
                (None, Host::Empty) => (published, pending.signers(), &b""[..]),
                (None, Host::Zeros) => ([0; 64], 0, &b""[..]),
            };
            let (state, value) = x.reveal(pending, &gid, set, b"", approved)?;
            states.push(state);
            values.push(value);
        }
        edit(&mut values);
        let q = s.revealed(&g, &values)?;
        let each = p.iter().zip(states).zip(&q).map(|((x, state), q)| x.sign(state, q));
        if let Some(sig) = s.signed(&g, &each.collect::<Result<Vec<_>, _>>()?)? {
            return Ok(stock::verifies(g.public_key(), b"", msg, &sig));
        }
    }
    Ok(false)
}

#[test]
fn empty_strings_approve_the_empty_message() {
    assert_eq!(sign(false, None, Host::Empty, b"", |_| ()), Ok(true));
    // The controls: a host that makes no call, one that has no gid and set to pass, and a request for another message.
    assert_eq!(sign(false, None, Host::Stops, b"", |_| ()), Ok(false));
    assert_eq!(sign(false, None, Host::Zeros, b"", |_| ()), Err(Abort::Refused));
    assert_eq!(sign(false, None, Host::Empty, b"m", |_| ()), Err(Abort::Refused));
    assert_eq!(sign(false, Some(b"m"), Host::Stops, b"m", |_| ()), Ok(true));
}

#[test]
fn a_false_gate_stops_a_bound_session_and_names_nobody() {
    // The reply of party 2 ends with its tag and its gate for party 1.
    assert_eq!(sign(true, Some(b"m"), Host::Stops, b"m", |v| v[1][48 + 32] ^= 1), Err(Abort::Nobody));
    assert_eq!(sign(true, Some(b"m"), Host::Stops, b"m", |_| ()), Ok(true));
    // With no gates a false seed names its sender.
    assert_eq!(sign(false, Some(b"m"), Host::Stops, b"m", |v| v[1][0] ^= 1), Err(Abort::Party(2)));
}

/// One session of the honest parties 1 and 2 on an approved message. The coordinator changes one bit at this place of
/// its Sign request to each. It gives what each party answers.
fn changed_request(bound: bool, at: [Option<usize>; 2]) -> Vec<Option<Abort>> {
    let d = description(bound);
    let data = run(&d, |_, _| ()).unwrap();
    let g = rime::group(&d, &data).unwrap();
    let p = [0, 1].map(|i| Signer::recover(&SEEDS[i], &d, &data).unwrap());
    let ((o1, h1), (o2, h2)) = (p[0].offer(&[0; 48]), p[1].offer(&[1; 48]));
    let (mut s, q) = Session::begin(&g, 0b11, &[h1, h2], &[[0; 32]; 2]).unwrap();
    let (a, b) = (p[0].commit(o1, &q[0], &[2; 48]).unwrap(), p[1].commit(o2, &q[1], &[3; 48]).unwrap());
    s.committed(&g, &[a.2, b.2]).unwrap();
    let (mut states, mut values) = (Vec::new(), Vec::new());
    for ((x, state), q) in p.iter().zip([a.0, b.0]).zip(s.reveal(b"", b"m").unwrap()) {
        let (state, value) = x.reveal(x.read_reveal(state, &q).unwrap(), g.gid(), 0b11, b"", b"m").unwrap();
        states.push(state);
        values.push(value);
    }
    let mut q = s.revealed(&g, &values).unwrap();
    for (q, at) in q.iter_mut().zip(at) {
        at.inspect(|&at| q[at] ^= 1);
    }
    p.iter().zip(states).zip(&q).map(|((x, state), q)| x.sign(state, q).err()).collect()
}

#[test]
fn a_changed_sign_request() {
    // The request holds the handle, the seeds of parties 1 and 2, and in a bound session the tag of the co-signer.
    let (other, own, tag) = ([Some(64 + 48), Some(64)], [Some(64), Some(64 + 48)], [Some(64 + 96); 2]);
    let (coordinator, nobody) = (vec![Some(Abort::Coordinator); 2], vec![Some(Abort::Nobody); 2]);
    let play = |name: &str, bound, at, built| outcome(name, changed_request(bound, at), built);
    play("the seed of the co-signer, at party 1 and 2", false, other, coordinator.clone());
    play("the same in a bound session", true, other, nobody.clone());
    play("the tag of the co-signer", true, tag, nobody.clone());
    play("control, the own seed", false, own, coordinator);
    play("control, the own seed in a bound session", true, own, nobody);
    play("control, no change", false, [None; 2], vec![None; 2]);
    play("control, no change in a bound session", true, [None; 2], vec![None; 2]);
}

#[test]
fn a_false_lock_in_round_four() {
    // In round 4 party 3 sends its locks for the dealers 1 and 2. It is corrupt and changes a bit, or the network does.
    let lock = |at: usize| {
        run(&description(true), move |round, sent| {
            if round == 4 {
                sent[3][2][at] ^= 1;
            }
        })
    };
    outcome(
        "a changed lock for the honest dealer 1 or 2",
        [lock(0).err(), lock(48).err()],
        [Some(Abort::Nobody); 2],
    );
    assert!(run(&description(true), |_, _| ()).is_ok());
}

/// HK of the specification.
fn hk<const N: usize>(tag: &str, parts: &[&[u8]]) -> [u8; N] {
    let (mut input, mut out) = (format!("rime/keygen/{tag}").into_bytes(), [0; N]);
    input.resize(64, 0);
    for part in parts {
        input.extend((part.len() as u64).to_le_bytes());
        input.extend(*part);
    }
    rime::parts::shake256(&input, &mut out);
    out
}

#[test]
fn a_broken_signature_beside_a_signed_false_coin() {
    let d = description(false);
    // Party 2 is corrupt. It changes its coin by the given bits, and signs the entry again.
    let signed = |bits: u8| {
        run(&d, |round, sent| {
            if round == 2 {
                let entries: Vec<u8> = sent[0].iter().flat_map(|e| hk::<64>("entry", &[e])).collect();
                let view: Digest = hk("view", &[&rime::description_id(&d), &[1, 0], &entries, &[]]);
                let mut entry = sent[1][1][..1600].to_vec();
                entry[1568] ^= bits;
                let m: Digest = hk("round", &[&view, &[2, 0], &[2, 0], &hk::<64>("entry", &[&entry])]);
                let key: Key = hk("identity", &[&SEEDS[1]]);
                let sig = rime::parts::sign(&key, b"rime/keygen/round", &m, &[9; 32]).unwrap();
                sent[1][1] = [entry, sig].concat();
            }
        })
    };
    // Party 2 is honest, and the network changes one bit of its signature.
    let broken = run(&d, |round, sent| {
        if round == 2 {
            sent[1][1][1700] ^= 1;
        }
    });
    let built = [Some(Abort::Party(2)), Some(Abort::Nobody)];
    outcome(
        "a signed false coin of party 2, and its broken signature",
        [signed(1).err(), broken.err()],
        built,
    );
    // The control: the coordinator and party 1 take a new signature on the true coin. The run then ends at the state
    // of party 2, which sees another signature than it sent.
    assert_eq!(signed(0).err(), Some(Abort::Coordinator));
}

#[test]
fn the_bearer_of_confirmed_data_changes_an_acknowledgement() {
    let d = description(false);
    let data = run(&d, |_, _| ()).unwrap();
    let ack = |seed| Signer::recover(seed, &d, &data).unwrap().acknowledge(&[5; 32]).unwrap();
    let confirmed = rime::confirm(&d, &data, &SEEDS.each_ref().map(ack)).unwrap();
    assert!(rime::check_confirmed(&d, &confirmed).is_ok());
    // The data end with the three acknowledgements.
    let named = [1, 2, 3].map(|party| {
        let mut changed = confirmed.clone();
        changed[confirmed.len() - 4627 * (4 - party) + 100] ^= 1;
        rime::check_confirmed(&d, &changed).err()
    });
    outcome("one changed bit in the acknowledgement of party 1, 2 or 3", named, [Some(Abort::Nobody); 3]);
}
