//! The key generations of the yardsticks: the coordinator is honest, takes each reply into the place of its true sender,
//! and checks the last replies by the call group. A play gains if that call names an honest party.
use attacks_general::report;
use yardsticks::bls::MinPk;
use yardsticks::{Error, bls_keygen as bls, frost_keygen as frost};

fn tell(play: &str, outcome: Option<Error>, corrupt: &[u16]) {
    let named = matches!(outcome, Some(Error::Cheater(i)) if !corrupt.contains(&i));
    let end = outcome.map_or("passes".into(), |why| format!("gives {why:?}"));
    report(play, named, false, &format!("corrupt are {corrupt:?}, and the call {end}"));
}

/// FROST up to the signatures on the transcript. A party that refuses has an empty reply in its place.
fn signatures(t: u16, n: u8, lie: impl Fn(&mut [Vec<u8>])) -> (frost::Session, Vec<u8>, Vec<Vec<u8>>) {
    let hosts = Vec::from_iter((0..n).map(|i| frost::HostKey::new(&[i; 32])));
    let session = frost::Session::new(t, &Vec::from_iter(hosts.iter().map(frost::HostKey::public))).unwrap();
    let start = |i: u8| frost::start(&session, u16::from(i) + 1, &[100 + i; 32]).unwrap();
    let (states, mut dealings): (Vec<_>, Vec<_>) = (0..n).map(start).unzip();
    lie(&mut dealings);
    let transcript = frost::combine(&session, &dealings).unwrap();
    let sign = |(state, host): (frost::Dealt, _)| state.sign(host, &transcript).map(|x| x.1.to_vec());
    let replies = Vec::from_iter(states.into_iter().zip(&hosts).map(sign).map(Result::unwrap_or_default));
    (session, transcript, replies)
}

#[test]
fn frost_two_cheaters() {
    let (session, transcript, mut replies) = signatures(3, 5, |_| {});
    tell("FROST, 3 of 5, no lie", frost::group(&session, &transcript, &replies).err(), &[]);
    replies[0].extend([7; 64]);
    tell("FROST, 3 of 5, a double reply alone", frost::group(&session, &transcript, &replies).err(), &[1]);
    replies[2].clear();
    let outcome = frost::group(&session, &transcript, &replies).err();
    tell("FROST, 3 of 5, a double reply and an empty one", outcome, &[1, 3]);
}

/// Dealer 3 changes the share that it deals to party 2, which then refuses to sign.
#[test]
fn frost_one_cheater() {
    let (session, transcript, mut replies) = signatures(2, 3, |dealings| dealings[2][32 * 2 + 96 + 32] ^= 1);
    assert!(replies[1].is_empty());
    let outcome = frost::group(&session, &transcript, &replies).err();
    tell("FROST, 2 of 3, a false share", outcome, &[3]);
    replies[2] = replies[2].repeat(2);
    let outcome = frost::group(&session, &transcript, &replies).err();
    tell("FROST, 2 of 3, a false share and a double reply", outcome, &[3]);
}

/// BLS at 3 of 5 up to the logs of the three dealers. A dealer that refuses has an empty log in its place.
fn logs(lie: impl Fn(&mut [Vec<u8>])) -> (bls::Session<MinPk>, Vec<Vec<u8>>) {
    let mut hosts = Vec::from_iter((0..5).map(|i| bls::HostKey::new(&[i; 32])));
    hosts.sort_by_key(bls::HostKey::public);
    let session = bls::Session::new(0, 3, &Vec::from_iter(hosts.iter().map(bls::HostKey::public))).unwrap();
    let (states, dealings): (Vec<_>, Vec<_>) =
        hosts.iter().zip(100..).map(|(host, i)| bls::start(&session, host, &[i; 32]).unwrap()).unzip();
    let routed = bls::route_dealings(&session, &dealings[..3]).unwrap();
    let (mut states, mut answers): (Vec<_>, Vec<_>) =
        states.into_iter().zip(&routed).map(|(state, m)| state.acknowledge(m).unwrap()).unzip();
    lie(&mut answers);
    let routed = bls::route_answers(&session, &answers).unwrap();
    let logs = Vec::from_iter((0..3).map(|i| states[i].log(&routed[i]).unwrap_or_default()));
    (session, logs)
}

#[test]
fn bls_two_cheaters() {
    let (session, mut logs) = logs(|_| {});
    tell("BLS, 3 of 5, no lie", bls::group(&session, &logs, &[0; 32]).err(), &[]);
    (logs[0], logs[2]) = (logs[0].repeat(2), Vec::new());
    tell("BLS, 3 of 5, a double log and an empty one", bls::group(&session, &logs, &[0; 32]).err(), &[1, 3]);
}

/// Dealer 3 gives dealer 2 a false acknowledgement, and dealer 2 then refuses to sign its log.
#[test]
fn bls_one_cheater() {
    let (session, mut logs) = logs(|answers| answers[2][64] ^= 1);
    assert!(logs[1].is_empty());
    logs[2] = logs[2].repeat(2);
    let outcome = bls::group(&session, &logs, &[0; 32]).err();
    tell("BLS, 3 of 5, a false acknowledgement and a double log", outcome, &[3]);
}
