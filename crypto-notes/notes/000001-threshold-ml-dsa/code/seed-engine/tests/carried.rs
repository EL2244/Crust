//! A batch whose name does not read the last digest of the batch that made its carried wires passes false claims.
mod common;

use common::{KID, dealt, parties, terms};
use harness::seed::Seeds;
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Family, Form, Plan, Program, Ring};
use seed_engine::relay::Relay;
use seed_engine::run::Run;

const SEEDS: Seeds = Seeds::Fixed("carried");

fn salts(keys: &[Keys], number: u64) -> Vec<Salt> {
    keys.iter().map(|k| Salt::draw(k, &KID, &SEEDS.get("salt", k.me, number))).collect()
}

fn request(keys: &[Keys], salts: &[Salt], body: &[u8]) -> Request {
    let (setup, salts) = (keys[0].name, salts.iter().map(Salt::bytes).collect());
    Request { kid: KID, setup, preparers: 7, outsiders: 0, body: body.to_vec(), salts }
}

fn drive(
    keys: &[Keys],
    plan: &Plan,
    salts: Vec<Salt>,
    r: &Request,
    before: &mut dyn FnMut(usize, &mut Run),
) -> (Vec<Run>, Vec<Option<Digest>>) {
    let mut relay = Relay::new(plan.clone(), &r.name(b""));
    let start = |(i, s)| Run::start(&keys[i], s, r, b"", plan.clone()).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
    for _ in 0..=plan.rounds() {
        let replies = relay.round(&sent).unwrap();
        for (j, run) in runs.iter_mut().enumerate() {
            run.take(&keys[j], &replies[j]).unwrap();
            before(j, run);
            sent[j] = run.send(&keys[j]).unwrap();
        }
    }
    let replies = relay.round(&sent).unwrap();
    let ends = runs.iter_mut().enumerate().map(|(j, run)| run.finish(&replies[j]).ok()).collect();
    (runs, ends)
}

/// Party 0 inputs x, y and z, and a second batch holds the claim x y + z = 0. It gives the honest passes there.
fn passes(by_digest: bool, cheat: bool) -> usize {
    let (t, parties) = (terms(3, 1), parties(1, 3, 3));
    let (keys, mut p) = (dealt(&t, SEEDS), Program::new(&t, parties));
    let made: Vec<_> = (0..3).map(|_| p.input(0, Ring::Bit, 512, 1)).collect();
    let a = p.source(Family::All, Ring::Bit, 8);
    p.keep(Form::product(a, a, None), 7, 0);
    made.iter().for_each(|&w| p.output(w));
    let (one, mut p) = (p.finish().unwrap(), Program::new(&t, parties));
    let carried: Vec<_> = (0..3).map(|_| p.given(Ring::Bit, 512, 0, 1)).collect();
    p.claim(Form::product(carried[0], carried[1], Some(carried[2])));
    let (two, first, second) = (p.finish().unwrap(), salts(&keys, 1), salts(&keys, 2));
    let r1 = request(&keys, &first, b"make");
    // The coordinator names the second batch ahead, and the cheater fits its errors to the two weights.
    let ahead = request(&keys, &second, &r1.name(b""));
    let mut coins = hash::close(hash::chain(1, &ahead.name(b""))).1;
    let (w0, w1) = (K::draw(&mut coins), K::draw(&mut coins));
    let error = w1.0.iter().chain(&w0.0).map(|e| if cheat { *e } else { 0 });
    let values = [vec![0x1234; 8], vec![0x0ff0; 8], error.map(|e| 0x0230 ^ e).collect()];
    let (runs, ends) = drive(&keys, &one, first, &r1, &mut |j, run| {
        for i in 0..if j == 0 && run.done() == 0 { 3 } else { 0 } {
            run.enter_bits(made[i], values[i].clone());
        }
    });
    let r2 = if by_digest { request(&keys, &second, &ends[1].unwrap()) } else { ahead };
    let ends = drive(&keys, &two, second, &r2, &mut |j, run| {
        for i in 0..if run.done() == 0 { 3 } else { 0 } {
            run.give_bits(carried[i], runs[j].bits(made[i]).to_vec());
            if j == 0 {
                run.enter_bits(carried[i], values[i].clone());
            }
        }
    });
    ends.1[1..].iter().flatten().count()
}

#[test]
fn the_name_must_read_the_last_digest() {
    assert_eq!([passes(false, true), passes(true, true), passes(true, false)], [2, 0, 2]);
}
