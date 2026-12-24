//! A party's answers to the request to disclose and to handed tags at each step of a batch, pinned for a second
//! implementation. The runs are the wide batches of messages.rs, at a dealer and at the last party, which deals nothing
//! in the plain batch and holds no output in the packed one.
#![allow(clippy::result_large_err)]
mod common;

use common::run::World;
use harness::seed::Seeds;
use harness::vectors::digest;
use harness::{Meter, Vectors, hex};
use moulin_majority::committee::{Share, Task};
use moulin_majority::sealed::{MARK, Prepare, Source};
use moulin_majority::{Abort, prepare};
use std::sync::{Arc, Mutex};

const SEEDS: Seeds = Seeds::Fixed("wide");

/// One machine in one true batch: the number of the run, and the coordinator's messages to it.
struct Seat<'a> {
    machine: usize,
    share: &'a Share,
    run: u64,
    sealed: bool,
    down: Vec<Vec<u8>>,
}

impl Seat<'_> {
    /// The machine once it has taken the messages before this step.
    fn before(&self, step: usize) -> Prepare {
        let seed = SEEDS.get("prepare", self.machine, self.run);
        let mut party = if self.sealed {
            let source = Source::new(&seed, &SEEDS.get("hedge", self.machine, 0), 0);
            Prepare::start(self.share, &self.down[0], &source).unwrap().0
        } else {
            Prepare::unsealed(prepare::Prepare::start(self.share, &self.down[0], &seed).unwrap().0)
        };
        self.down[1..step].iter().for_each(|reply| drop(party.round(reply).unwrap()));
        party
    }

    /// The answers at each step, and after the last message of the coordinator. With cut set, the machine first gets the
    /// message of the step less its last byte.
    fn answers(&self, cut: bool, answer: impl Fn(Prepare) -> String + Sync) -> Vec<(usize, String)> {
        let one = |step: usize| {
            let mut party = self.before(step);
            if cut {
                assert!(party.round(&self.down[step][..self.down[step].len() - 1]).is_err());
            }
            answer(party)
        };
        let steps = if cut { vec![2, 9, 16] } else { Vec::from_iter(1..=self.down.len()) };
        std::thread::scope(|scope| {
            let all = Vec::from_iter(steps.iter().map(|&step| scope.spawn(move || (step, one(step)))));
            Vec::from_iter(all.into_iter().map(|x| x.join().unwrap()))
        })
    }
}

/// The answers on one line, where steps in a row with one answer share an entry.
fn line(answers: &[(usize, String)]) -> String {
    let rows = answers.chunk_by(|a, b| a.0 + 1 == b.0 && a.1 == b.1);
    Vec::from_iter(rows.map(|row| format!("{}-{}:{}", row[0].0, row[row.len() - 1].0, row[0].1))).join(" ")
}

/// The answers to the true message of a step after a disclosure or a complaint. These calls consume the party.
fn after(answers: &[(usize, String)]) -> Vec<(usize, String)> {
    Vec::from_iter(answers.iter().filter(|x| x.1 != "nothing").map(|x| (x.0, "nothing".into())))
}

fn disclosed(party: Prepare) -> String {
    party.disclose().map_or("nothing".into(), |x| format!("{}:{}", x.len(), hex(&digest(&x)[..8])))
}

fn handed(party: Prepare) -> String {
    let tags = vec![0; MARK * (party.early().ch.group.size() - 1)];
    match party.handed(&tags) {
        Abort::Complaint(j) => format!("complaint:{j}"),
        _ => "nothing".into(),
    }
}

fn form(vectors: &mut Vectors, sealed: bool) {
    let mut world = if sealed { World::new(15, SEEDS) } else { World::unsealed(15, SEEDS) };
    let on = world.keygen(&mut Meter::new(15), &world.committee(5, 0, 7), 0).ok().unwrap();
    assert_eq!(world.count, 1);
    let forms = [
        ("plain", 2, Task::batch(&on, &[1, 2, 4, 5, 6, 7], 4, 0, 0), [17, 17]),
        ("packed", 4, Task::batch(&on, &[1, 2, 3, 4, 5, 6, 7], 4, 2, 6), [18, 18]),
    ];
    for (name, run, task, locked) in forms {
        let (mut meter, down) = (Meter::new(15), Arc::new(Mutex::new(vec![Vec::new(); 15])));
        let log = down.clone();
        meter.tamper(move |hop, message| {
            if !hop.from_party {
                log.lock().unwrap()[hop.party].push(message.clone());
            }
            Some(message)
        });
        world.count = run - 1;
        world.prepare(&mut meter, &on, 0, task.unwrap()).ok().unwrap();
        for (machine, locked) in [0, 6].into_iter().zip(locked) {
            let (share, down) =
                (world.nodes[machine].share.as_ref().unwrap(), &down.lock().unwrap()[machine]);
            let seat = Seat { machine, share, run, sealed, down: down.clone() };
            let name = format!("{}wide {name} {machine}", if sealed { "sealed " } else { "" });
            let ends = seat.answers(false, disclosed);
            // A party discloses from step 2 on, and never once its echo locked has left.
            let shows = Vec::from_iter(ends.iter().map(|x| x.1 != "nothing"));
            assert_eq!(shows, Vec::from_iter((1..=down.len()).map(|step| 1 < step && step < locked)));
            vectors.text(&format!("{name} end"), &line(&ends));
            vectors.text(&format!("{name} message after an end"), &line(&after(&ends)));
            vectors.text(&format!("{name} end after a cut"), &line(&seat.answers(true, disclosed)));
            if sealed {
                let tags = seat.answers(false, handed);
                vectors.text(&format!("{name} tags"), &line(&tags));
                vectors.text(&format!("{name} message after tags"), &line(&after(&tags)));
                vectors.text(&format!("{name} tags after a cut"), &line(&seat.answers(true, handed)));
            }
        }
    }
}

#[test]
fn each_answer_to_an_end_or_to_tags_repeats() {
    let head = "The answers of one machine to End, or to handed tags that are zeros of the due length, in the wide batches of messages.txt and messages-sealed.txt.\nEach line names run and machine. An entry gives the first and the last of some steps, at each of which End or the tags replace the message, and the answer. The last step follows the last message to the machine.\nAfter a cut, the machine has first got the message of this step less its last byte. After an end or after tags, it gets the true message of each step at which it has disclosed or complained.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/ends.txt"), head);
    form(&mut vectors, false);
    form(&mut vectors, true);
    vectors.finish();
}
