//! Bytes and times of the relay beside published Simplex, in simulated time. Signatures have the size of
//! ML-DSA-65 and cost no processor time, blocks are not carried, and each uplink is one queue.
//!
//! Arguments: `quick`, cells such as `17-of-25`, and scenes such as `scene=calm`, which then run alone.

#[path = "../tests/scene/mod.rs"]
mod scene;

use bytes::{BufMut, Bytes};
use chain_relay::{
    Lists, Settings,
    core::{Action, Relay},
    wire,
};
use commonware_cryptography::Sha256;
use harness::bench::{Row, Setting, cells, quick};
use scene::{Corrupt, Form, Lies, Outcome, Scene, Toy, Votes, ms, play};
use std::{num::NonZeroU64, sync::Mutex, thread};

fn scenes(n: usize) -> Vec<(&'static str, Scene)> {
    let (warm, end) = (ms(2500), ms(if n > 40 { 9500 } else { 12_500 }));
    let base = Scene { one_queue: true, shuffled: true, warm, end, ..Scene::new(n, Form::Plain) };
    let acting = |votes, lies| Scene { corrupt: Corrupt::Acting(votes, lies), ..base.clone() };
    let draw = Lies { draw: true, ..Lies::default() };
    let withhold = Lies { withhold: true, ..Lies::default() };
    let regions = |a: usize, b: usize| {
        [[2, 35, 70, 110], [35, 2, 45, 80], [70, 45, 2, 120], [110, 80, 120, 2]][a % 4][b % 4]
    };
    let narrow = |scene: Scene| Scene { uplink: |_| 100_000_000, downlink: |_| 100_000_000, ..scene };
    vec![
        ("calm", base.clone()),
        ("regions", Scene { delay: regions, jitter: 1, ..base.clone() }),
        ("narrow", narrow(base.clone())),
        ("silent", Scene { corrupt: Corrupt::Down, ..base.clone() }),
        ("loss", Scene { success: 95, ..base.clone() }),
        ("flood", acting(Votes::Nobody, draw)),
        ("flood-narrow", narrow(acting(Votes::Nobody, draw))),
        ("one-holder", acting(Votes::OneHolder, Lies::default())),
        ("one-holder-flood", acting(Votes::OneHolder, draw)),
        ("one-holder-flood-narrow", narrow(acting(Votes::OneHolder, draw))),
        (
            "one-holder-false",
            Scene { warm: ms(0), ..acting(Votes::OneHolder, Lies { withhold: true, ..draw }) },
        ),
        ("one-holder-false-shown", Scene { warm: ms(0), ..acting(Votes::OneHolderShown, withhold) }),
        ("starved", acting(Votes::Starve((n - 1) / 3), Lies::default())),
        ("starved-primed", acting(Votes::Starve((n - 1) / 3), Lies { prime: true, ..withhold })),
        (
            "starved-far",
            Scene {
                shuffled: false,
                end: ms(2500 + 1000 * n as u64),
                one_turn: true,
                delay: |a, b| if (1..=3).contains(&a) || (1..=3).contains(&b) { 150 } else { 50 },
                ..acting(Votes::StarveAndRest(3), Lies::default())
            },
        ),
    ]
}

/// Processor time of the relay's own steps: an announcement, and both ends of a pull of f signatures.
fn work(t: usize, n: usize) {
    let f = n - t;
    let relay =
        |me| Relay::<_, Sha256>::new(Settings::default(), Lists::ML_DSA_65, 0, n, Some(me), 32, [1; 32]);
    let subject = [&[0, 0, 2, 1][..], &[7; 32]].concat();
    let mut list = subject.clone();
    list.put_u16(n as u16);
    wire::write_bits(&mut list, &(0..n).map(|i| i < t).collect::<Vec<_>>());
    (0..t).for_each(|i| list.put_bytes(i as u8, 3309));
    let list = Bytes::from(list);
    let only = |mut actions: Vec<Action>| match actions.pop() {
        Some(Action::Broadcast(bytes) | Action::Send(_, bytes) | Action::Deliver(_, bytes)) => bytes,
        other => panic!("{other:?}"),
    };
    let announce = || {
        let mut holder = relay(0);
        holder.broadcast(ms(0), list.clone());
        let announced = only(holder.take());
        (holder, announced)
    };
    let setting = Setting::new(t, n, f);
    Row::time("announce-and-pull", &setting, "cpu-announce", announce).print();
    Row::time("announce-and-pull", &setting, "cpu-announce-and-pull", || {
        let ((mut holder, announced), mut asker) = (announce(), relay(n as u32 - 1));
        for i in 0..t - f {
            asker.vote(ms(0), i as u32, &[&subject[..], &[i as u8], &[i as u8; 3309]].concat());
        }
        asker.receive(ms(0), 0, announced);
        asker.tick(ms(100));
        holder.receive(ms(100), n as u32 - 1, only(asker.take()));
        holder.tick(ms(100));
        asker.receive(ms(100), 0, only(holder.take()));
        assert_eq!(only(asker.take()), list);
    })
    .print();
}

/// Whether a form tells something new in a scene.
fn telling(form: &str, scene: &str) -> bool {
    let (flood, narrow) = (scene.contains("flood"), scene.ends_with("narrow"));
    match form {
        "relay-no-pace" => flood && narrow,
        "relay-no-price" => flood,
        "relay-whole" => scene == "one-holder",
        _ => true,
    }
}

fn report(t: usize, name: &str, label: &str, scene: &Scene) {
    let seeds = if quick() || scene.n > 40 { 1 } else { 3 };
    let runs: Vec<Outcome> = (1..=seeds).map(|seed| play::<Toy>(&Scene { seed, ..scene.clone() })).collect();
    assert!(runs.iter().all(|run| !run.framed(scene.n)));
    assert!(!scene.one_turn || runs.iter().all(|run| run.views() == scene.n as f64));
    let setting = Setting::new(t, scene.n, scene.faults()).with_text("scene", name).with_text("form", label);
    let row = |what: &str, unit, figure: fn(&Outcome) -> f64| {
        let each: Vec<(f64, u64)> = runs.iter().map(|run| (figure(run), 1)).collect();
        Row::mean("announce-and-pull", &setting, what, unit, &each).json()
    };
    let rows = [
        row("view-time", "ms", Outcome::view_ms),
        row("blocks", "count", |run| run.blocks() as f64),
        row("views-nullified", "count", |run| run.nullified() as f64 / run.views()),
        row("vote-bytes-view", "B", |run| run.bytes(0).0),
        row("cert-bytes-view", "B", |run| run.bytes(1).0),
        row("cert-bytes-view-busiest", "B", |run| run.bytes(1).1),
        row("spread-longest", "ms", Outcome::longest_spread),
        row("store", "B", |run| run.stored as f64),
    ];
    println!("{}", rows.join("\n"));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let named: Vec<&str> = args.iter().filter_map(|arg| arg.strip_prefix("scene=")).collect();
    for (t, n) in cells(&[(7, 10), (17, 25), (25, 37), (43, 64), (67, 100)]) {
        let all = scenes(n);
        assert!(named.iter().all(|wanted| all.iter().any(|(name, _)| name == wanted)), "no such scene");
        if named.is_empty() {
            work(t, n);
        }
        let mut jobs = Vec::new();
        for (name, scene) in all {
            if if named.is_empty() { quick() && name != "one-holder" } else { !named.contains(&name) } {
                continue;
            }
            // Answers may take half of the uplink.
            let relay = Settings { rate: NonZeroU64::new((scene.uplink)(0) / 16), ..Settings::default() };
            let forms = [
                ("plain", Form::Plain),
                ("relay", Form::Relay(relay)),
                ("relay-no-pace", Form::Relay(Settings::default())),
                ("relay-no-price", Form::Relay(Settings { share: None, ..relay })),
                ("relay-whole", Form::Whole(relay)),
            ];
            for (label, form) in forms.into_iter().filter(|(label, _)| telling(label, name)) {
                // Cheaters have nothing to ask of plain Simplex, and only withhold their votes and lists.
                let corrupt = match (form, scene.corrupt) {
                    (Form::Plain, Corrupt::Acting(votes, _)) => Corrupt::Acting(votes, Lies::default()),
                    (_, corrupt) => corrupt,
                };
                jobs.push((name, label, Scene { form, corrupt, ..scene.clone() }));
            }
        }
        // A run of 100 validators takes up to 13 GB, so few of them run at once.
        let threads = thread::available_parallelism().map_or(1, usize::from).min(400 / n);
        let jobs = Mutex::new(jobs.into_iter());
        let next = || jobs.lock().unwrap().next();
        thread::scope(|scope| {
            for _ in 0..threads {
                scope.spawn(|| {
                    while let Some((name, label, scene)) = next() {
                        report(t, name, label, &scene);
                    }
                });
            }
        });
    }
}
