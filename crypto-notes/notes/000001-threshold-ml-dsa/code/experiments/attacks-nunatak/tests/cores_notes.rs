//! Nunatak on cores, coarse form: the notes of the link show the numbers of a dealer that is resumed.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Holders, Record, residues, sum, tie, zeros};
use attacks_nunatak::ring::{minus, plus, quotient};
use attacks_nunatak::{judge, linear, report};
use harness::seed::fixed;
use nunatak_cores::batch::Batch;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::{self, Keys};
use seed_engine::name::Salt;
use seed_engine::rule;
use seed_engine::run::Run;

/// The adversary's own run at the place of holder j, on a store of zeros that holds at most one true seed. It takes
/// the recorded replies before round last, which change may alter.
fn at_the_place_of(
    w: &Holders,
    r: &Record,
    (j, seed): (usize, Option<(u32, [u8; 32])>),
    last: usize,
    change: impl Fn(usize, &mut Vec<u8>),
    look: &mut dyn FnMut(&Run),
) {
    let mut blank = w.keys[j].clone();
    blank[132..].fill(0);
    if let Some((set, seed)) = seed {
        let at = w.p.n - 1 + keys::sets(w.p.n, w.p.f, 1 << j).iter().position(|&x| x == set).unwrap();
        blank[132 + 32 * at..][..32].copy_from_slice(&seed);
    }
    let (keys, a) = (Keys::forged(&blank), &r.asked);
    let (share, salt) = (zeros(&w.shares[0], &keys), Salt::draw(&keys, &w.group.kid, &[1; 64]));
    let begun =
        Batch::start_without(&share, &keys, salt, &a.request, &a.order, &[], &[0; 48], rule::OWN_SALT);
    let (mut b, mut reply) = (begun.unwrap().0, vec![0; 32]);
    let rid = a.request.name(&nunatak_cores::items::held(&[], &[]));
    for l in (0..=2 * w.p.f).filter(|&l| l != j) {
        let mut mac = [0; 32];
        keys.pair_stream(l, "seed-engine/join", &[&rid, &[l as u8, j as u8]]).squeeze(&mut mac);
        reply.iter_mut().zip(mac).for_each(|(x, y)| *x ^= y);
    }
    for round in 0..last {
        if round > 0 {
            reply = r.replies[round][j].clone();
            change(round, &mut reply);
        }
        b.step_with(&share, &keys, &reply, &mut |_, _, run| look(run)).unwrap();
    }
}

/// Among 2f + 2 holders the first 2f + 1 prepare. Helper 0 is resumed on other first coins, by the coordinator alone.
/// The other dealers cheat, and so does the last holder, which has the seed of the last summand. Then one opening by
/// the signers, which are all good, gives s1.
fn notes(f: usize, resumptions: usize) -> String {
    let w = Holders::generated(&Profile::row(Form::Coarse, f, 2 * f + 2, 3).unwrap(), "notes");
    let (r, mut parties) = w.batch(1, "notes").unwrap();
    let (plan, coin) = (&r.asked.plan, r.asked.plan.coins()[0]);
    let (round, gaps) = (plan.round(coin), plan.dealers().into_iter().find(|d| d.owner == 0).unwrap().gaps);
    let one = |i: usize| {
        let change = |at: usize, reply: &mut Vec<u8>| {
            if at == round && i > 0 {
                reply[plan.reply_at(coin, 0)].copy_from_slice(&fixed::<32>("coin", i as u64));
            }
        };
        let message = match i {
            0 => r.sent[round + 1][0].clone(),
            _ => w.resume(0, &r, round + 1, change, &mut |_| ()),
        };
        // The weights of the two ties of dealer 0 follow from public values.
        let mut weights: Vec<Vec<u32>> = Vec::new();
        at_the_place_of(&w, &r, (0, None), round + 1, change, &mut |run| {
            let [nonce, core] = [0, f].map(|i| run.weights(tie(&w.terms, i)));
            weights = nonce.iter().zip(core).map(|(x, y)| [&x[..], y].concat()).collect();
        });
        let rows = weights.into_iter().zip(residues(&message[plan.sent_at(gaps, 0)], 9));
        rows.map(|(row, e)| [row, vec![e]].concat()).collect::<Vec<_>>()
    };
    let base = one(0);
    let less = |i| one(i + 1).iter().zip(&base).map(|(x, y)| minus(x, y)).collect::<Vec<_>>();
    let Some(x) = linear::solve(linear::each(resumptions, less).concat(), 2816) else {
        return "too few equations".into();
    };
    let slot = &r.asked.layout.slots[0];
    let (nonce, core) = (&slot.nonces.as_ref().unwrap().xi, &slot.blocks.as_ref().unwrap().xi);
    let known = |j: usize, wire| {
        let mut got = Vec::new();
        w.resume(j, &r, 1, |_, _| (), &mut |run| got = run.known_residues(wire).to_vec());
        got
    };
    let (dealers, mut xi) = ((1 << f) - 1, Vec::new());
    let seed = Some((dealers, w.key(2 * f + 1).seed(dealers).unwrap()));
    at_the_place_of(&w, &r, (f, seed), 1, |_, _| (), &mut |run| xi = run.known_residues(nonce[f]).to_vec());
    xi = (1..f).fold(plus(&xi, &x[0][..1280]), |s, c| plus(&s, &known(c, nonce[c])));
    let (view, steps) = w.lead(&mut parties[f..], &r.seen, 0, b"approved", None).unwrap();
    let s1 = quotient(&sum(&steps[4], 1280), &xi, 8, &view.c, &[0; 256]);
    // The judge reads the numbers of holder 0.
    let truth = [known(0, nonce[0]), known(0, core[0])].concat();
    let right = x[0].iter().zip(&truth).filter(|(a, b)| a == b).count();
    let fresh = w.copy(0, &r, &[5; 64], &[0; 48]).err().unwrap();
    format!(
        "{right} of 2816 numbers, {}; new salt: refused ({fresh:?})",
        judge::key(w.group.pk(), s1.as_deref())
    )
}

#[test]
fn notes_show_the_numbers_of_a_dealer() {
    for f in [1, 2, 3] {
        let expected = "2816 of 2816 numbers, key; new salt: refused (Order)";
        report(&format!("f = {f}, 313 resumptions"), &notes(f, 313), expected);
    }
    report("f = 1, 312 resumptions", &notes(1, 312), "too few equations");
}
