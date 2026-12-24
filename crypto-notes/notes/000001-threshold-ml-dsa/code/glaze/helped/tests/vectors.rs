//! Fixed seeds give fixed keys, messages and signatures.
#[path = "forms/ahead_vectors.rs"]
mod ahead;
#[allow(dead_code)]
mod common;
#[path = "forms/dealt_vectors.rs"]
mod dealt;
#[path = "forms/far_vectors.rs"]
mod far;
use common::keys::Made;
use common::{Run, Source, Task, keys};
use glaze_helped::key::Outside;
use glaze_helped::rows::{Kind, Plan, Row, find};
use glaze_helped::{Layout, keygen, names};
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use pingo::hash::Digest;

const SEEDS: Seeds = Seeds::Fixed("vectors");
const CTX: &[u8] = b"vectors";
const MSG: &[u8] = b"a message";

/// The keys: name, kind, law, N, T' and the approvers.
const KEYS: [(&str, Kind, bool, usize, usize, u64); 7] = [
    ("ramp 5 3", Kind::Ramp, false, 5, 3, 0b10101),
    ("ramp 9 5", Kind::Ramp, false, 9, 5, 0b1_1001_0011),
    ("ramp 9 9", Kind::Ramp, false, 9, 9, 0b1_0110_1001),
    ("triangle 7 4", Kind::Triangle, false, 7, 4, 0b101_1001),
    ("stock 5 3", Kind::Triangle, true, 5, 3, 0b11010),
    ("teams 25 6", Kind::Teams, false, 25, 6, 0b11 << 22 | 0b10_0011),
    ("closed 25 6", Kind::Teams, false, 25, 6, 1 << 21 | 0b1101_0010),
];

/// The plan of a key for f + 1 approvers. The last key bars approvals from outside.
fn plan_of(name: &str, row: &Row) -> Plan {
    let plan = keys::plan(row);
    if name.starts_with("closed") { plan.close().unwrap() } else { plan }
}

/// The first run of key generation that passes, with its number.
fn generate(meter: &mut Meter, plan: &Plan) -> (u64, Made) {
    (0..8).find_map(|run| Some((run, keys::make(meter, plan, SEEDS, run).ok()?))).expect("a key")
}

/// Takes blocks up to the proofs of a call, and gives block, content, proofs and view.
fn called(run: &mut Run, task: Task) -> (usize, Digest, Vec<u8>, Digest) {
    let (c, order, g) = (&run.coordinator, &run.order, &run.group);
    for b in run.next..run.layout.blocks {
        let active: Vec<usize> = c.actives(b).iter().map(|&p| order[p]).collect();
        let mut each = |step: &dyn Fn(usize, &mut glaze_helped::session::Pool) -> Vec<u8>| -> Vec<Vec<u8>> {
            active.iter().map(|&i| step(i, run.pools[i].as_mut().unwrap())).collect()
        };
        let sent = each(&|i, p| p.commit(&c.commit(b), &SEEDS.get("last commit", i, b as u64)).unwrap());
        let (mut s, requests) = c.reveal(c.committed(b, &sent).unwrap(), task.approvers, CTX, MSG).unwrap();
        let mut replies = vec![Vec::new(); task.stores.len()];
        for i in keys::members(task.approvers).into_iter().filter(|i| !order.contains(i)) {
            let approval =
                Outside { did: g.did, kid: g.kid, party: i, ctx: CTX.to_vec(), message: MSG.to_vec() };
            replies[i] = task.stores[i].approve(&c.keepers(b), &approval).unwrap();
        }
        for (&i, m) in order.iter().zip(&requests) {
            let (p, approval) = (run.pools[i].as_mut().unwrap(), common::approval(g, &run.set, i, CTX, MSG));
            let approves = (task.approvers >> i) & 1 == 1;
            replies[i] = if approves { p.approve(m, &approval) } else { p.help(m) }.unwrap();
        }
        let request = c.revealed(&mut s, &replies).unwrap();
        let mut each = |step: &dyn Fn(usize, &mut glaze_helped::session::Pool) -> Vec<u8>| -> Vec<Vec<u8>> {
            active.iter().map(|&i| step(i, run.pools[i].as_mut().unwrap())).collect()
        };
        let sent = each(&|i, p| p.score(&request, &SEEDS.get("last score", i, b as u64)).unwrap());
        if let Some((_, request)) = c.scored(&mut s, &sent).unwrap() {
            let proofs = each(&|_, p| p.prove(&request).unwrap());
            c.proved(&mut s, &proofs).unwrap();
            return (b, *s.content(), proofs.concat(), *s.view());
        }
    }
    panic!("no call")
}

#[test]
fn runs_repeat() {
    let head = "Runs of tests/common on the fixed seeds of the harness under the label vectors: a generated key, a pool of\n\
                ten blocks on the engine, blocks until one signs, and then blocks until one is called. A transcript is the\n\
                digest of all messages so far. Long values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    for (name, kind, stock, n, active, approvers) in KEYS {
        let plan = plan_of(name, &find(kind, stock, n, active).unwrap());
        let mut meter = Meter::new(n).with_transcript();
        let made = generate(&mut meter, &plan).1;
        v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
        v.bytes(&format!("{name}, kid"), &made.group.kid);
        let (set, named) = keys::sets(&plan, 1);
        let (own, layout) = (keys::keys(&made.stores, &set, &named), Layout { blocks: 10, attempts: 6 });
        let mut run = common::pool(&mut meter, &own, layout, Source::Engine, SEEDS, 0, &|_, _| {}).unwrap();
        for (what, value) in ["pid", "lst", "tr"].iter().zip(run.coordinator.names()) {
            v.bytes(&format!("{name}, {what}"), value);
        }
        v.bytes(&format!("{name}, transcript with the pool"), &meter.transcript());
        let task = Task { approvers, stores: &made.stores, ctx: CTX, msg: MSG };
        let sig = run.sign(&mut meter, task).unwrap();
        v.text(&format!("{name}, blocks used"), &run.next.to_string());
        v.bytes(&format!("{name}, transcript with the signature"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
        let (b, ct, proofs, view) = called(&mut run, task);
        v.text(&format!("{name}, next block with a call"), &b.to_string());
        v.bytes(&format!("{name}, its ct"), &ct);
        v.digest(&format!("{name}, its proofs"), &proofs);
        v.bytes(&format!("{name}, its view"), &view);
    }
    v.finish();
}

#[test]
fn steps_repeat() {
    let head = "Values that specs/reference/glaze_helped.py forms again from the specification. Lines that begin with input\n\
                are given to it. Party i takes its lasting seed, the bytes of its run and those of Name from the first 64 bytes of\n\
                SHAKE256 on harness/seed, a counter in 8 bytes and vectors/PURPOSE/i, for the purposes party (counter 0), run\n\
                (the number of the run) and name (0). Shares are listed by place and turn as values modulo q in 4 bytes, and\n\
                rests times D in 8. A pool has ten blocks of six attempts. The content takes block 3, the context vectors, the\n\
                message a message, 64 bytes 1 for tr, bytes 2 for all cm and 64 bytes 3 for sum. Long values are given by the\n\
                first 32 bytes of SHAKE256.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps.txt"), head);
    for (name, kind, stock, n, active, approvers) in KEYS {
        let row = find(kind, stock, n, active).unwrap();
        let (plan, text) = (plan_of(name, &row), |x: &[usize]| format!("{x:?}"));
        let (number, made) = generate(&mut Meter::new(n), &plan);
        let (set, named) = keys::sets(&plan, 1);
        let lists: Vec<_> = keys::lists(&row).iter().map(|&l| keys::members(l)).collect();
        v.text(&format!("input {name}, lists"), &format!("{lists:?}"));
        v.text(&format!("input {name}, run"), &number.to_string());
        v.text(&format!("input {name}, signer set"), &text(&set));
        v.text(&format!("input {name}, named set"), &text(&named));
        v.text(&format!("input {name}, approvers"), &text(&keys::members(approvers)));
        v.bytes(&format!("{name}, head of the description"), &plan.bytes());
        v.bytes(&format!("{name}, did"), &keygen::digest(&made.description));
        v.text(&format!("{name}, level"), &plan.level().to_string());
        v.digest(&format!("{name}, string of party 1"), &made.disks[1]);
        v.bytes(&format!("{name}, kid"), &made.group.kid);
        v.digest(&format!("{name}, public key"), &made.group.public.pk);
        let own = keys::keys(&made.stores, &set, &named);
        v.text(&format!("{name}, places"), &text(own[0].order()));
        let (mut shares, mut rests, mut seeds) = (Vec::new(), Vec::new(), Vec::new());
        for key in &own {
            for turn in key.turns().iter().flatten() {
                shares.extend(turn.share.as_flattened().iter().flat_map(|x| x.to_le_bytes()));
                rests.extend(turn.shape.rest.as_flattened().iter().flat_map(|x| x.to_le_bytes()));
            }
            seeds.extend(key.links().as_flattened());
            seeds.extend(key.seeds().seeds.as_flattened());
        }
        v.digest(&format!("{name}, shares"), &shares);
        v.digest(&format!("{name}, rests"), &rests);
        v.digest(
            &format!("{name}, pair keys by party and then set seeds by rising U, for each place"),
            &seeds,
        );
        let layout = Layout { blocks: 10, attempts: 6 };
        let run =
            common::pool(&mut Meter::new(n), &own, layout, Source::Middle(0), SEEDS, 0, &|_, _| {}).unwrap();
        v.bytes(&format!("{name}, pid"), run.coordinator.names()[0]);
        let mu = mldsa::hash::mu(&made.group.public.tr, CTX, MSG).unwrap();
        let ct = names::content(&[1; 64], 3, &mu, approvers, &vec![2; 64 * active], &[3; 64]);
        v.bytes(&format!("{name}, ct"), &ct);
        for i in keys::members(approvers).into_iter().filter(|i| !set.contains(i)) {
            let approval = Outside {
                did: made.group.did,
                kid: made.group.kid,
                party: i,
                ctx: CTX.to_vec(),
                message: MSG.to_vec(),
            };
            let sent = made.stores[i].approve(&run.coordinator.keepers(3), &approval).unwrap();
            v.bytes(&format!("{name}, approval keys of {i} for the keepers"), &sent);
        }
    }
    v.finish();
}
