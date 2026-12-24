//! Findings of an honest coordinator beside cheaters, late parties, faults and salts that repeat.
use crate::{FORMS, made};
use attacks_moulin_majority::algebra::add;
use attacks_moulin_majority::desk::{At, End, Session, close, open, phase, run};
use attacks_moulin_majority::world::{Job, Process, World, life};
use attacks_moulin_majority::{each, framed, play};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Q};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::gauss::sample;
use moulin_core::hash::{Digest, g, g_under};
use moulin_core::lift::residue;
use moulin_majority::Abort;
use moulin_majority::channel::{Channel, chained};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::{Failure, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::group::span;
use moulin_majority::rounding::{Audit, Dithers, seed_commitment};
use moulin_majority::sealed::{HASH, MARK, Preparing, Stop, ZEROS, handed};
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::Batch;
use moulin_majority::suite::{AUDIT, DITHER, ROUND_PAD, VIEW_STREAM};
use moulin_majority::wire::{Cut, Field, Landed, Reply, reply};

/// What cheaters who read the channels see when the messages of a round have been sent. Round 0 holds the disclosures.
struct Seen<'a> {
    round: usize,
    session: &'a Session,
    fields: Vec<Field>,
    view: Digest,
    replies: &'a [Reply],
    processes: &'a [Process],
}

type Wire = Vec<Option<Vec<u8>>>;

impl Seen<'_> {
    fn channel(&self, w: &World, place: usize) -> Channel {
        let s = self.session;
        let mut ch =
            w.channel_inside(s.machines[place], &Job::Batch, &s.task, life(0), &self.replies[0].to(place));
        ch.view = self.view;
        ch
    }

    /// Changes piece n of the message of a corrupt place, inside the layer.
    fn rewrite(&self, w: &World, wire: &mut Wire, place: usize, n: usize, change: impl FnOnce(&mut Vec<u8>)) {
        let (task, all) = (&self.session.task, Vec::from_iter(wire.iter().flatten().cloned()));
        let inner = match task.sealed && self.round >= 3 {
            true => {
                open(VIEW_STREAM, &self.view, &task.group, &span(0, all.len()), &all, place, false).unwrap()
            }
            false => all[place].clone(),
        };
        let cut = Cut::message(&self.fields, place, &inner).unwrap();
        let mut pieces = Vec::from_iter((0..2 * self.fields.len()).map(|k| cut.at(k).to_vec()));
        change(&mut pieces[n]);
        wire[place] = Some(close(task, &self.channel(w, place), self.round, &pieces.concat()));
    }
}

/// A batch on all parties under the crate's coordinator, with tags handed and disclosures asked as it says. A failure
/// gives the findings and the step at which it came.
fn led(
    w: &World,
    on: &Shared,
    attempts: usize,
    salts: [[u8; 64]; 2],
    draw: u64,
    cheat: &mut dyn FnMut(&Seen, &mut Wire),
) -> Result<(Batch, Vec<Process>), (Findings, String)> {
    let set = Vec::from_iter(1..=on.committee.n() as u8);
    let task = Task::batch(on, &set, attempts, 0, 0).unwrap();
    let (session, mut desk) =
        (Session::batch(w, on, 0, task.clone()), <Preparing>::start(on, task, salts, w.sealed).0);
    let (mut processes, mut wire): (Vec<_>, Wire) =
        (0..set.len()).map(|i| session.start(w, i, life(draw)).unwrap()).map(|(p, m)| (p, Some(m))).unzip();
    let (mut replies, mut view) = (Vec::new(), [0; 64]);
    let heard = |abort| if let Abort::Complaint(j) = abort { Some(vec![j]) } else { None };
    loop {
        let (round, fields) = (replies.len() + 1, desk.channel().fields().to_vec());
        cheat(
            &Seen { round, session: &session, fields, view, replies: &replies, processes: &processes },
            &mut wire,
        );
        let (out, done) = match desk.round(&wire) {
            Ok(Turn::Reply(out)) => (out, None),
            Ok(Turn::Done(batch, out)) => (out, Some(batch)),
            Err(Stop::Hand(hand)) => {
                let answers = processes.into_iter().zip(&hand).map(|(p, tags)| heard(p.handed(tags)));
                let found = handed(desk.group(), &set, &hand, &Vec::from_iter(answers));
                return Err((found, format!("tags handed in round {round}")));
            }
            Err(Stop::Failed(Failure::Disclose)) => {
                wire = processes.into_iter().map(Process::disclose).collect();
                let fields = Vec::new();
                cheat(
                    &Seen { round: 0, session: &session, fields, view, replies: &replies, processes: &[] },
                    &mut wire,
                );
                return Err((desk.identify(&wire), format!("disclosure in round {round}")));
            }
            Err(Stop::Failed(Failure::Found(found))) => {
                return Err((found, format!("findings in round {round}")));
            }
            Err(_) => unreachable!(),
        };
        let list = &out.private[0][out.private[0].len() - if w.sealed { HASH * set.len() } else { 0 }..];
        view = chained(&if round == 1 { desk.channel().session } else { view }, &out.common, list);
        wire = each(processes.iter_mut().enumerate(), |(i, p)| p.round(&out.to(i)).map_or_else(heard, Some));
        replies.push(out);
        if let Some(batch) = done {
            return Ok((batch, processes));
        }
    }
}

/// The parties that the selector names on these findings, and the pairs.
fn judged(n: usize, t: usize, (found, step): &(Findings, String)) -> String {
    let mut selector = Selector::new(n, t, 4);
    selector.note(found);
    format!("{step}, named {:?}, pairs {:?}, silent {:?}", selector.named(), selector.pairs(), found.silent)
}

/// Sealed batches at 3 of 3 with nobody hit. Party 3 is corrupt.
#[test]
fn blame_under_the_layer() {
    let w = World::new("blame", 3, true);
    let (on, ..) = made(&w, 3, 3);
    w.corrupt(2);
    let flip = |wire: &mut Wire, at: usize| wire[2].as_mut().unwrap()[at] ^= 1;
    let moves: [(&str, &dyn Fn(&Seen, &mut Wire), &str); 5] = [
        (
            "a false view tag to party 1",
            &|seen, wire| {
                if seen.round == 11 {
                    flip(wire, 0)
                }
            },
            "tags handed in round 11, named [], pairs [(1, 3)], silent []",
        ),
        (
            "a false product, and a false tag on failed to party 1",
            &|seen, wire| match seen.round {
                6 => flip(wire, 2 * MARK + ZEROS),
                0 => flip(wire, 0),
                _ => {}
            },
            "disclosure in round 16, named [], pairs [(1, 3)], silent []",
        ),
        (
            "honest party 2 is late",
            &|seen, wire| {
                if seen.round == 11 {
                    wire[1] = None
                }
            },
            "findings in round 11, named [], pairs [], silent [2]",
        ),
        (
            "a false product, and honest party 2 is late to disclose",
            &|seen, wire| match seen.round {
                6 => flip(wire, 2 * MARK + ZEROS),
                0 => wire[1] = None,
                _ => {}
            },
            "disclosure in round 16, named [], pairs [], silent [2]",
        ),
        (
            "a false tag in an echo, of which party 1 complains",
            &|seen, wire| {
                if seen.round == 3 {
                    seen.rewrite(&w, wire, 2, 3, |tags| tags[0] ^= 1)
                }
            },
            "findings in round 4, named [], pairs [(1, 3)], silent []",
        ),
    ];
    for (k, (name, lie, due)) in moves.into_iter().enumerate() {
        let found =
            led(&w, &on, 4, [[1; 64], [2; 64]], k as u64, &mut |seen, wire| lie(seen, wire)).err().unwrap();
        play(name, judged(3, 3, &found), due);
    }
}

/// At 5 of 7 parties 2 and 3 are corrupt, and the share of party 1 may have been wrong when it was stored. In each set
/// of five with three sound honest parties the cheaters move their shares of the key's entry onto another polynomial
/// through two honest points. It gives the parties that the selector has named when a batch is ready or no
/// set is left.
fn framed_parties(sealed: bool, damaged: bool) -> String {
    let w = World::new("false findings", 7, sealed);
    let (on, ..) = made(&w, 5, 7);
    [1, 2].into_iter().for_each(|c| w.corrupt(c));
    if damaged {
        w.change_disk(0, |share| share.mod_p[0] = share.mod_p[0] + Fp::ONE);
    }
    let mut selector = Selector::new(7, 5, 4);
    for k in 0..12 {
        let Some(pick) = selector.pick(&[1, 2, 3, 4, 5, 6, 7]) else {
            return format!("no set is left, named {:?}", selector.named());
        };
        let (set, session) =
            (&pick.parties, Session::batch(&w, &on, 0, Task::batch(&on, &pick.parties, 4, 0, 0).unwrap()));
        let honest = Vec::from_iter(set.iter().filter(|&&i| i > 3 || i == 1 && !damaged).map(|&i| i as i64));
        let ran = run(&w, &session, &vec![life(k); set.len()], &mut |record, at| {
            if let (At::Sent(sent), 18, false, [a, b, _]) = (at, record.rounds.len(), pick.wide, &honest[..])
            {
                for (place, &c) in set.iter().enumerate().filter(|&(_, &c)| c == 2 || c == 3) {
                    add(
                        &mut sent[place],
                        0,
                        COORDINATES,
                        &[(0, Fp::from_i64((c as i64 - a) * (c as i64 - b)))],
                    );
                }
            }
        });
        match ran.end {
            End::Desk(_, Failure::Found(found)) => selector.note(&found),
            end => return format!("{}, named {:?}", end.told(), selector.named()),
        }
    }
    unreachable!()
}

#[test]
fn false_findings() {
    for (sealed, form) in FORMS {
        play(
            &format!("a wrong stored share at party 1, 2 corrupt, {form}"),
            framed_parties(sealed, true),
            "no set is left, named [1, 6, 7]",
        );
        play(
            &format!("no wrong share, 2 corrupt, {form}"),
            framed_parties(sealed, false),
            "the batch is ready, named []",
        );
    }
    let w = World::new("empty body", 3, false);
    let (on, ..) = made(&w, 3, 3);
    for (name, body, due) in [
        ("hands on an empty body", Some(vec![]), "findings in round 2, named [1], pairs [], silent []"),
        ("hands on nothing", None, "findings in round 2, named [], pairs [], silent [1]"),
    ] {
        let lie = &mut |seen: &Seen, wire: &mut Wire| {
            if seen.round == 2 {
                wire[0] = body.clone()
            }
        };
        let found = led(&w, &on, 4, [[1; 64], [2; 64]], 0, lie).err().unwrap();
        play(
            &format!("the channel of party 1 {name} after a restart, nobody corrupt"),
            judged(3, 3, &found),
            due,
        );
    }
}

/// The salts of an earlier batch, and those of the batch at hand.
fn salts(repeat: bool) -> [[[u8; 64]; 2]; 2] {
    [[[1; 64], [2; 64]], if repeat { [[1; 64], [2; 64]] } else { [[3; 64], [4; 64]] }]
}

/// Three batches at 3 of 3. The cheater adds q/2 to one rounded value of each candidate that the old salt leaves out of
/// the audit.
fn dodged_audit(sealed: bool, repeat: bool) -> String {
    let (w, [old, now], m) = (World::new("dodge", 3, sealed), salts(repeat), framed(b"one"));
    let (on, ..) = made(&w, 3, 3);
    w.corrupt(2);
    w.approve(&[0, 1], &m);
    let (mut attempts, mut signed) = (0, 0);
    for k in 0..3 {
        let made = led(&w, &on, 4, now, k, &mut |seen, wire| {
            if seen.round == 3 {
                let live =
                    Audit::draw(&seen.session.task, &seen.channel(&w, 2).session, &old[1]).unwrap().live;
                let errors =
                    Vec::from_iter(live.iter().map(|c| (COORDINATES * c, Fq::from_i64(Q as i64 / 2))));
                seen.rewrite(&w, wire, 2, 4, |rounded| add(rounded, 0, 8 * COORDINATES, &errors));
            }
        });
        let (mut batch, mut held) = match made {
            Ok(made) => made,
            Err(found) => return judged(3, 3, &found),
        };
        let left = batch.left();
        let done = phase(&mut held, &mut batch, &left, &m, &mut |_, _| {});
        assert!(done.stopped.is_none());
        (attempts, signed) = (attempts + left.len(), signed + done.signatures.len());
    }
    format!("{signed} of {attempts} attempts sign, with no finding")
}

#[test]
fn a_known_salt_dodges_the_audit() {
    for (sealed, form) in FORMS {
        let name = |salts| format!("errors beside the audit, {salts}, {form}");
        play(&name("the salts repeat"), dodged_audit(sealed, true), "0 of 12 attempts sign, with no finding");
        play(
            &name("new salts"),
            dodged_audit(sealed, false),
            "disclosure in round 4, named [3], pairs [], silent []",
        );
    }
}

/// The dithers of a candidate under a seed.
fn dithers(of: &Dithers, seed: &[u8], number: [u8; 2], c: usize) -> Vec<i64> {
    let stream = |j: u16| {
        g_under(seed, DITHER, &[&of.session, &of.salt, &number, &(c as u16).to_le_bytes(), &j.to_le_bytes()])
    };
    let part = |p: u16, count| sample([0, 1, 2, 3].map(|j| stream(4 * p + j)), of.widths[p as usize], count);
    [&part(0, LEN_L)[..], &part(1, LEN_K)[..]].concat()
}

/// The bits of the first subset sum of the audit.
fn first_row(rid: &Digest, salt: &[u8]) -> Vec<u8> {
    let mut stream = g(AUDIT, &[rid, salt]);
    for left in (33..=64u64).rev() {
        stream.draw::<1>(left, 64 - left.leading_zeros());
    }
    stream.bytes::<{ 32 * COORDINATES / 8 }>().to_vec()
}

/// A sealed batch of 32 at 7 of 7. The three cheaters read the deals of round 2 before they send the hashes of their
/// seeds. For each candidate that the old salts audit, each takes the best of 1,500 seeds for the first subset sum, and
/// then follows the protocol on these seeds. Both plays have the same first two rounds, so the search runs once.
fn ground_seeds(repeat: bool, found: &mut Vec<Vec<(i64, [u8; 64])>>) -> String {
    let (w, [old, now]) = (World::new("grind", 7, true), salts(repeat));
    let (on, ..) = made(&w, 7, 7);
    (4..7).for_each(|c| w.corrupt(c));
    let (mut nonces, mut own, mut sum) = (Vec::new(), Vec::new(), 0.0);
    let made = led(&w, &on, 32, now, 0, &mut |seen, wire| {
        let (task, group) = (&seen.session.task, &seen.session.task.group);
        let salted =
            |ch: &Channel, salt: &[u8]| Dithers { salt: salt.to_vec(), ..Dithers::new(task, ch.session) };
        let last = |r: usize| &seen.replies[r].common[seen.replies[r].common.len() - 64..];
        let audited = |ch: &Channel, salt| {
            let live = Audit::draw(task, &ch.session, salt).unwrap().live;
            Vec::from_iter((0..64).filter(|c| !live.contains(c)))
        };
        for c in 4..7 {
            if seen.round == 1 {
                nonces.push(wire[c].clone().unwrap());
            } else if seen.round == 2 {
                let cuts = (0..7).map(|i| Cut::message(&seen.fields, i, wire[i].as_ref().unwrap()).unwrap());
                let dealt = reply(&seen.fields, group, &Vec::from_iter(cuts), &[old[0].to_vec()], &[]);
                let (ch, landed) =
                    (seen.channel(&w, c), Landed::cut(seen.fields.clone(), group, c, &dealt.to(c)).unwrap());
                let deal = Deal { kept: true, counts: [6_130 * 32 + COORDINATES + 8, 64 * COORDINATES + 16] };
                let (kept, weight) =
                    (deal.take(&ch, &deal.send(&ch).0, &landed, 1), group.weight::<Fp>(&group.olds(), c));
                let mut part = Vec::from_iter(kept.0[..64 * COORDINATES].iter().map(|&x| weight * x));
                ch.pad(ROUND_PAD, 0, &group.olds(), &mut part);
                let (with, row, list) =
                    (salted(&ch, &old[0]), first_row(&ch.session, &old[1]), audited(&ch, &old[1]));
                let best = |k: usize| {
                    let lifted = |n: usize| part[COORDINATES * list[k] + n] * Fp::reduce(task.params.lift(n));
                    let counted = (0..COORDINATES).filter(|n| row[352 * k + n / 8] >> (n % 8) & 1 == 1);
                    let counted = Vec::from_iter(counted.map(|n| (n, lifted(n))));
                    let score = |seed: [u8; 64]| {
                        let d = dithers(&with, &seed, group.number(c), list[k]);
                        (counted.iter().map(|&(n, x)| residue(x, d[n].into()).centred()).sum::<i64>(), seed)
                    };
                    (0..1_500u32).map(|n| score(g("try", &[&n.to_le_bytes()]).bytes())).max().unwrap()
                };
                let mut seeds = vec![7; 64 * 64];
                if found.len() == c - 4 {
                    found.push(each(0..4, |t| Vec::from_iter((8 * t..8 * t + 8).map(best))).concat());
                }
                for (k, &(score, seed)) in found[c - 4].iter().enumerate() {
                    seeds[64 * list[k]..64 * (list[k] + 1)].copy_from_slice(&seed);
                    sum += score as f64 / P as f64;
                }
                let hash = |n: usize| {
                    seed_commitment(&seeds[64 * n..64 * (n + 1)], &nonces[c - 4], group.number(c), n)
                };
                seen.rewrite(&w, wire, c, 4, |hashes| *hashes = (0..64).flat_map(hash).collect());
                own.push((seeds, kept, seen.processes[c].early_inside().0));
            } else if seen.round == 3 {
                let (ch, (seeds, kept, _)) = (seen.channel(&w, c), &own[c - 4]);
                let rounded = salted(&ch, last(1)).round(&ch, &task.params, seeds, &kept.0, &kept.1, 64).1;
                seen.rewrite(&w, wire, c, 4, |entry| *entry = rounded.to_vec());
            } else if seen.round == 4 {
                let list = audited(&seen.channel(&w, c), last(2));
                let shown = list.iter().flat_map(|n| own[c - 4].0[64 * n..64 * (n + 1)].to_vec());
                seen.rewrite(&w, wire, c, 2, |seeds| *seeds = shown.collect());
            } else if seen.round == 0 {
                let (body, (new, _, old)) =
                    (&mut wire[c].as_mut().unwrap()[6 * (MARK + HASH) + ZEROS..], &own[c - 4]);
                body.iter_mut().zip(new.iter().zip(old)).for_each(|(x, (a, b))| *x ^= a ^ b);
            }
        }
    });
    let bound = (16.054f64 * 7.0 * 32.0 * COORDINATES as f64).sqrt();
    let part = format!("the cheaters' part of the first sum is {sum:.0} against the bound {bound:.0}");
    made.map_or_else(|found| format!("{part}, {}", judged(7, 7, &found)), |_| "the batch is ready".into())
}

/// Round 4 is that of the audit.
#[test]
fn known_salts_fail_the_audit() {
    let mut found = Vec::new();
    play(
        "ground seeds, the salts repeat",
        ground_seeds(true, &mut found),
        "the cheaters' part of the first sum is 3492 against the bound 3182, disclosure in round 4, named [], pairs [], silent []",
    );
    play("ground seeds, new salts", ground_seeds(false, &mut found), "the batch is ready");
}
