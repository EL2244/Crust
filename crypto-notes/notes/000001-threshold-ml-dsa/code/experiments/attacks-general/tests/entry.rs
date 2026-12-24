//! A fault clears a party's point of the key's mask in a batch of majority Moulin. The files variants/entry-*.toml lay
//! the fault, each at another time, at the first party of the signer set. The adversary takes the first message of the
//! key's entry for that party's share. The gain is this share, and beside f cheaters a forgery.
use attacks_general::report;
use attacks_moulin_majority::algebra::{put, through, values};
use attacks_moulin_majority::desk::{At, End, Record, Session, close, keyed, run, wrap};
use attacks_moulin_majority::world::{World, life};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_majority::channel::{empty, single};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::wire::Field;

/// Puts count values of a cheater's entry, from a byte on, on the polynomial through those of the honest places.
fn fit<F: Scalar>(
    sent: &mut [Vec<u8>],
    set: &[u8],
    honest: usize,
    cheater: usize,
    start: usize,
    count: usize,
) {
    let rows = Vec::from_iter(sent[..honest].iter().map(|m| values::<F>(m, start, count)));
    put(&mut sent[cheater], start, &through(&set[..honest], &rows, set[cheater].into()));
}

/// One batch. The places from honest on are corrupt. If they rush, they fit their lists in the check's last step.
/// It gives the first message of the entry from place 0, if it has left, and the end of the run in words.
fn batch(
    w: &World,
    on: &Shared,
    set: &[u8],
    draw: u64,
    honest: usize,
    rush: bool,
) -> (Option<Vec<Fp>>, String) {
    let session = Session::batch(w, on, 0, Task::batch(on, set, 4, 0, 0).unwrap());
    let mut gate = Vec::new();
    let mut cheat = |record: &Record, at: At| {
        let round = record.rounds.last().unwrap();
        let name = &round.fields[0].name[..];
        match at {
            At::Sent(sent) if rush && name == b"gate" => {
                for c in honest..set.len() {
                    fit::<Fp>(sent, set, honest, c, 0, 8);
                    fit::<Fq>(sent, set, honest, c, 44, 16);
                    let deals = round.group.dealers().contains(&c);
                    if deals {
                        fit::<Fp>(sent, set, honest, c, 90, 24);
                        fit::<Fp>(sent, set, honest, c, 222, 8);
                    }
                    let entry = sent[c][..if deals { 266 } else { 90 }].to_vec().into();
                    sent[c] = record.channel(w, c, life(draw)).send(single(round.fields[0].clone(), entry));
                }
                gate = sent.to_vec();
            }
            // The process of a cheater may have stopped. An empty message holds the tags of the echo that commits, and
            // one round later those that open the messages of the others under the layer.
            At::Answers(answers, view) if rush && (name == b"gate" || name == b"locked") => {
                for (c, answer) in answers.iter_mut().enumerate().skip(honest) {
                    let mut ch = record.channel(w, c, life(draw));
                    ch.view = *view;
                    let inner = ch.send(single(Field::echo(&round.group, b"locked", &[]), empty()));
                    *answer = Ok(close(&record.session.task, &ch, record.rounds.len() + 1, &inner));
                }
            }
            _ => {}
        }
    };
    let mut ran = run(w, &session, &vec![life(draw); set.len()], &mut cheat);
    let (record, last) = (&ran.record, ran.record.rounds.last().unwrap());
    let load = record.rounds.iter().any(|round| round.fields[0].name == b"load").then(|| record.loaded(0));
    let end = match ran.end {
        // The coordinator is corrupt, so it hands on lists that fail its own tests.
        End::Desk(r, _) if last.fields[0].name == b"gate" => {
            let (sent, mut view) = (if rush { &gate } else { &last.sent }, last.view);
            let reply =
                wrap(&session.task, &last.group, r, last.relay(sent, true).unwrap(), &last.wire, &mut view);
            let stops = (0..honest).map(|i| ran.processes[i].round(&reply.to(i)).err());
            format!("the check ends with {:?}", Vec::from_iter(stops))
        }
        _ if load.is_some() => "the check passes".into(),
        end => end.told(),
    };
    (load, end)
}

#[test]
fn beside_cheaters() {
    let follow = [(3, 3, 1, false), (3, 3, 1, true), (5, 5, 2, false)].map(|size| (size, false));
    let fit = [
        (3, 3, 1, false),
        (3, 3, 1, true),
        (5, 5, 2, false),
        (5, 5, 2, true),
        (5, 5, 1, false),
        (3, 4, 1, false),
    ];
    for ((t, signers, cheaters, sealed), rush) in follow.into_iter().chain(fit.map(|size| (size, true))) {
        let (w, set) = (World::new("entry", signers, sealed), Vec::from_iter(1..=signers as u8));
        let (on, corrupt) = (keyed(&w, t, signers, 0).0, Vec::from_iter(signers - cheaters..signers));
        corrupt.iter().for_each(|&c| w.corrupt(c));
        let (load, end) = batch(&w, &on, &set, 1, signers - cheaters, rush);
        let full = cheaters == t / 2;
        let share = load.is_some_and(|x| {
            w.right_mod_p(0, &x) == x.len() && (!full || w.forges_from(&on, &[(1, x)], &corrupt))
        });
        let how = if rush { "fit the lists of the check" } else { "follow the steps" };
        let play = format!("T = {t}, {signers} signers, sealed {sealed}, cheaters ({cheaters}) {how}");
        report(&play, share, false, &end);
    }
}

#[test]
fn at_two_parties_in_two_batches() {
    let w = World::new("entry twice", 4, true);
    let on = keyed(&w, 3, 4, 0).0;
    let ran = [[1, 2, 3], [2, 3, 4]].map(|set| (set[0], batch(&w, &on, &set, set[0].into(), 3, false)));
    let read = Vec::from_iter(ran.iter().filter_map(|(i, (load, _))| Some((*i, load.clone()?))));
    let key = read.len() == 2 && w.forges_from(&on, &read, &[]);
    report("3 of 4, sealed true, nobody corrupt, two batches", key, false, &ran[1].1.1);
}
