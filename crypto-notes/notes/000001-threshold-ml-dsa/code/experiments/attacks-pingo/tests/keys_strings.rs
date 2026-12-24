//! Strings of step 13, lasting seeds and disks: what a read, a copy, an overwrite or a restore gives.
use attacks_pingo::keys::*;
use attacks_pingo::{expect, forges, say};
use pingo::bound::Form;
use pingo::ext::{KEM, SIGNATURE};
use pingo::{Abort, params, ramp};
use std::collections::BTreeMap;

const FORMS: [Option<Form>; 3] = [None, Some(Form::Bound), Some(Form::Late)];

fn setting(row: (usize, usize, usize), form: Option<Form>) -> (Setting, Vec<Bytes>) {
    let hosts = hosts("strings", row.1);
    (Setting::new(params::row(row.0, row.1, row.2).unwrap(), form, &hosts), hosts)
}

/// A run of honest parties on these bytes, whose certificate the coordinator holds back.
fn held_back(s: &Setting, hosts: &[Bytes], byte: u8) -> Tape {
    run(s, hosts.iter().map(|h| Seat::Honest(*h, [byte; 64])).collect(), &mut |at, _, _| at != At::Sent(5))
}

/// The seeds in the recorded boxes toward party i that open under a lasting seed.
fn boxed(s: &Setting, t: &Tape, i: usize, seed: &Bytes) -> Held {
    let reply = &t.replies[0][i];
    let open = |j| s.unseal(reply, j, i, &decaps(seed, &s.parcel(reply, j, i)[..KEM]));
    (0..s.row.n).filter(|&j| j != i).filter_map(open).flatten().collect()
}

/// Whether these seeds give a forgery, if need be through the fraction.
fn give_the_key(s: &Setting, t: &Tape, held: &Held) -> bool {
    let (g, r) = (t.certified(s, 0).unwrap(), Record::read(t.record(0)));
    from_the_fraction(&r, &s.sum(&r.sid, &r.salt, held)).is_some_and(|s1| forges(&g.public.pk, &s1))
}

/// Parties 0 and 1 are corrupt at 5 of 5, and lack the seed of the holders 2, 3, 4, which party 2 deals. A first run
/// stays unused. In the run that makes the key, party 2 repeats its bytes and all others have new ones. The adversary
/// reads the string that party 3 wrote in the first run.
#[test]
fn a_string_of_another_run_gives_the_missing_seed() {
    cases(&both(&FORMS), |&(form, repeats)| {
        let (s, hosts) = setting((5, 5, 3), form);
        let unused = held_back(&s, &hosts, 0);
        let live = faithful(&s, &hosts, &[0, 1], &|i| [u8::from(i != 2 || !repeats); 64]);
        let mut held = s.read(&unused.stored[3]);
        held.extend(live.seeds(&s, &[0, 1]));
        let (other, forged) = (unused.kid(3) != live.kid(3), give_the_key(&s, &live, &held));
        let [a, b, c] = [repeats, other, forged].map(yes);
        let line = format!("{}, party 2 repeats its bytes: {a}; another kid {b}; a forgery {c}", s.name());
        (line, other && forged == repeats)
    });
}

/// Copies of the last parties take the recorded replies, write the string and sign. The certificate takes their
/// signatures, and they vanish with their disks. The play drops the strings of the originals, which stand for runs that
/// never got the last reply, so these machines hold their lasting seeds alone.
#[test]
fn copies_that_sign_leave_no_signer_set() {
    cases(&[((5, 7, 5), 2), ((5, 7, 5), 3), ((5, 7, 3), 3)], |&(row, lost)| {
        let (s, hosts) = setting(row, Some(Form::Late));
        let (t, left) = (held_back(&s, &hosts, 0), Vec::from_iter(0..7 - lost));
        let mut certificate = t.certificate()[..SIGNATURE * left.len()].to_vec();
        for i in left.len()..7 {
            let step = |run: Step, round: usize| run.0.unwrap().reply(&t.replies[round][i]).unwrap();
            certificate.extend((0..4).fold((Ok(s.start(i, &hosts[i], &[0; 64]).0), Vec::new()), step).1);
        }
        let g = s.verify(&t.kid(0), t.record(0), &certificate).unwrap();
        let disk = |i: usize| if left.contains(&i) { &t.stored[i][..] } else { &[] };
        let loads = |&i: &usize| s.load((&g.kid, i), disk(i), &certificate).is_ok();
        let sets =
            ramp::subsets(7, 5).into_iter().map(|u| Vec::from_iter((0..7).filter(|i| (u >> i) & 1 == 1)));
        let able: Vec<_> = sets.filter(|set| set.iter().all(loads)).collect();
        let signed = able.first().map(|set| signs(&t.load(&s, set), &g, set, &|_, _, _| {}));
        let mut held = t.seeds(&s, &left);
        let pooled = give_the_key(&s, &t, &held);
        held.extend((left.len()..7).flat_map(|i| boxed(&s, &t, i, &hosts[i])));
        let (count, active, again) = (able.len(), row.2, give_the_key(&s, &t, &held));
        let head = format!(
            "5 of 7, T' = {active}, {lost} strings lost: sets that load {count}, signatures {}",
            signed.map_or("none, with no set to ask".into(), told)
        );
        let line = format!(
            "{head}; the key from the other strings {}, with lasting seeds and the recording {}",
            yes(pooled),
            yes(again)
        );
        (
            line,
            count == usize::from(lost == 2)
                && signed.is_none_or(|x| x.is_ok_and(|n| n > 0))
                && pooled == (7 - lost >= active)
                && again,
        )
    });
}

/// Parties 0 and 1 are corrupt at 5 of 7 with three active. The adversary has the recording and reads the lasting seed
/// of party 6, which opens the boxes toward it. With the bytes of the run it also forms the seeds that party 6 dealt.
#[test]
fn a_lasting_seed_opens_a_recording() {
    cases(&both(&FORMS), |&(form, own)| {
        let (s, hosts) = setting((5, 7, 3), form);
        let t = faithful(&s, &hosts, &[0, 1], &|_| [0; 64]);
        let (what, seed) = if own { ("its lasting seed", hosts[6]) } else { ("another seed", [9; 64]) };
        let (opened, truth) = (boxed(&s, &t, 6, &seed), s.read(&t.stored[6]));
        let with = |more: Held| opened.clone().into_iter().chain(more).collect::<Held>();
        let right = |x: &Held| x.iter().filter(|x| truth[x.0] == *x.1).count();
        let forged = give_the_key(&s, &t, &with(t.seeds(&s, &[0, 1])));
        let (one, two, all) =
            (right(&opened), right(&with(Cheater::new(&s, 6, &seed, &[0; 64]).held)), truth.len());
        let line = format!(
            "{}, {what}: {one} of {all} seeds, a forgery {}; with the bytes of the run {two}",
            s.name(),
            yes(forged)
        );
        (line, forged == own && (two == all) == own)
    });
}

/// The coordinator holds the certificate of a first run back, and starts a second run, which it ends once the parties
/// have written their strings. A host that files by the party's number alone writes over the first string.
#[test]
fn a_string_written_over_loses_a_share() {
    let ((s, hosts), set) = (setting((5, 5, 3), Some(Form::Late)), [0, 1, 2, 3, 4]);
    let (one, two) = (held_back(&s, &hosts, 0), held_back(&s, &hosts, 1));
    for by_kid in [false, true] {
        let name = |t: &Tape, i: usize| (by_kid.then(|| t.kid(i)), i);
        let disk: BTreeMap<_, _> =
            [&one, &two].iter().flat_map(|t| set.map(|i| (name(t, i), &t.stored[i]))).collect();
        let loads = set.map(|i| s.load((&one.kid(i), i), disk[&name(&one, i)], one.certificate()));
        let kept = give_the_key(&s, &one, &set.iter().flat_map(|&i| s.read(disk[&name(&one, i)])).collect());
        let (count, filed) = (loads.iter().filter(|x| x.is_ok()).count(), yes(by_kid));
        say!(
            "filed under kid: {filed}; {count} of 5 load the certified key; the strings, pooled, give it: {}",
            yes(kept)
        );
        expect(count == 5 * usize::from(by_kid) && kept == by_kid);
    }
}

/// A disk goes back to an old value of a counter, which stands in 16 of 64 bytes that else repeat, or to before the did
/// was written.
#[test]
fn a_restored_disk() {
    let (s, hosts) = setting((5, 5, 3), None);
    let first = |counter: u128| {
        let mut bytes = [5; 64];
        bytes[..16].copy_from_slice(&counter.to_le_bytes());
        s.start(0, &hosts[0], &bytes).1
    };
    let same = [first(0) == first(0), first(0) == first(1)];
    say!(
        "the old message of round 1 again: on the old counter {}, on the next one {}",
        yes(same[0]),
        yes(same[1])
    );
    let other = Setting::new(s.row, None, &[&hosts[..1], &attacks_pingo::keys::hosts("others", 4)].concat());
    let on = |served| other.start_on(served, 0, &hosts[0], &[2; 64]).err();
    let starts = [on(&s.did), on(&other.did)];
    say!(
        "a run on a second description starts: with the first did on disk {}, with none {}",
        yes(starts[0].is_none()),
        yes(starts[1].is_none())
    );
    expect(same == [true, false] && starts == [Some(Abort::Refused), None]);
}
