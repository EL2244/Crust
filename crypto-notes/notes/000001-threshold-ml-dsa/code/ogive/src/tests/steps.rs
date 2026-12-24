//! Vectors of all steps after the pools, on dealt keys and ideal kits. reference/check.py computes them again.
use crate::{Abort, Coordinator, Form, Keeper, Next, Parties, Plan, lab};
use harness::vectors::Vectors;

type Step = fn(&mut Keeper, &[u8]) -> Result<Vec<u8>, Abort>;

fn each(v: &mut Vectors, name: &str, ks: &mut [Keeper], asks: &[Vec<u8>], step: Step) -> Vec<Vec<u8>> {
    let replies: Vec<_> = ks.iter_mut().zip(asks).map(|(k, x)| step(k, x).unwrap()).collect();
    v.digest(&format!("{name} asks"), &asks.concat());
    v.digest(&format!("{name} replies"), &replies.concat());
    replies
}

/// A run on the form, row, T, N, team and set of a key. It gives the places with no pick that Score passed over.
fn run(v: &mut Vectors, key: (Form, u8, u8, usize, Parties, Parties), plan: Plan, name: &str) -> usize {
    let (form, row, t, n, team, set) = key;
    let label = format!("{name} {row} {form:?}");
    let (g, signers) = lab::deal(&lab::description(form, row, t, n, team), &label);
    let (pools, seen) = lab::ideal(&signers, set, 64, 64, &label);
    let Plan { places, first, later, slots } = plan;
    v.text("run", &format!("{} {row} {t} {n} {team} {set} {places} {first} {later} {slots}", form as u8));
    v.bytes("rho gid sid pid toss", &[&g.pk[..32], &g.gid, &g.sid, &pools[0].pid, &pools[0].toss].concat());
    for s in &signers {
        v.bytes("seeds", &s.seeds.0);
        v.bytes("keys", &s.keys.iter().flat_map(|k| *k.0).collect::<Vec<_>>());
    }
    for p in &pools {
        let kit = |k: &crate::pool::Kit| [&k.mask[..1], &k.bits[0].to_le_bytes()].concat();
        v.bytes("kits", &p.kits.0.iter().flat_map(kit).collect::<Vec<_>>());
    }
    let mut c = Coordinator::new(g, set).unwrap();
    let mut all: Vec<_> = signers.into_iter().map(Some).collect();
    let mut ks: Vec<_> =
        c.places().iter().map(|&i| Keeper::new(all[usize::from(i) - 1].take().unwrap())).collect();
    ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
    let (pool, three, count) = (c.keep(seen).unwrap(), form == Form::Three, ks.len());
    let approvers = crate::sets::members(set)[..t.into()].iter().map(|&i| crate::sets::only(i)).sum();
    let (mut signed, mut passed) = (0, 0);
    while signed < 2 {
        if c.free() < places {
            let (b, ask) = c.commit(&pool, 6).unwrap();
            let r = each(v, "commit", &mut ks, &vec![ask; count], Keeper::commit);
            let (b, asks) = b.committed(&c, &r).unwrap();
            let r = each(v, "open", &mut ks, &asks, Keeper::open);
            let take = b.opened(&mut c, &r).unwrap();
            each(v, "take", &mut ks, &vec![take; count], |k, x| k.take(x).map(|_| Vec::new()));
        }
        let (mut s, ask) = c.list(&pool, approvers, plan, b"ctx", &[signed]).unwrap();
        let list: Step = |k, x| {
            let asked = crate::read_list(x)?;
            k.approve(x, asked.set, &asked.ctx, &asked.msg)
        };
        let mut r = each(v, "list", &mut ks, &vec![ask; count], list);
        loop {
            (s, r) = match s.step(&mut c, &r).unwrap() {
                Next::Test(s, x) => {
                    let r = each(v, "test", &mut ks, &x, if three { Keeper::score } else { Keeper::flags });
                    passed +=
                        if three { usize::from(x[0][16]) - ks[0].lists[0].stage.places.len() } else { 0 };
                    (s, r)
                }
                Next::Call(s, x) => {
                    (s, each(v, "call", &mut ks, &x, if three { Keeper::release } else { Keeper::call }))
                }
                Next::Spent(name) => break ks.iter_mut().for_each(|k| k.close(&name)),
                Next::Released(sig, x) => {
                    let reclaim: Step = |k, x| k.reclaim(x).map(|_| Vec::new());
                    each(v, "free", &mut ks, &x, if three { reclaim } else { Keeper::call });
                    v.digest("signature", sig.as_deref().unwrap_or(&[]));
                    break signed += u8::from(sig.is_some());
                }
            };
        }
    }
    passed
}

#[test]
fn the_steps_meet_their_vectors() {
    let head = "Whole runs after the pools, on dealt keys and ideal kits. Long values are SHAKE256 digests of 32 bytes.";
    let mut v = Vectors::open(format!("{}/vectors/steps.txt", env!("CARGO_MANIFEST_DIR")), head);
    let plan = |places, first, later, slots| Plan { places, first, later, slots };
    run(&mut v, (Form::Three, 3, 3, 5, 0, 0b10110), plan(6, 3, 2, 0), "steps");
    run(&mut v, (Form::Three, 4, 2, 3, 0, 7), plan(6, 2, 2, 0), "steps");
    run(&mut v, (Form::Pairs, 13, 3, 4, 0b1001, 15), plan(6, 2, 2, 0), "steps");
    run(&mut v, (Form::Slots, 14, 4, 5, 0b00101, 0b11101), plan(5, 1, 1, 2), "steps");
    // The name is chosen so that a tested place has no pick, as one of thousands has.
    assert_eq!(run(&mut v, (Form::Three, 7, 2, 3, 0, 7), plan(6, 3, 2, 0), "gap 2588"), 1);
    v.finish();
}
