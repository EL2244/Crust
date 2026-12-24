//! The dealer's MAC on the top masks of E2 under a pair key that changes (proofs/stateless-keygen.md, section 6).
//!
//! J signs messages as E1. Then it is E1 again in sessions on the nonces that signed, and flips some of its shares,
//! so that the carry that the adder forms depends on the low digits of the hidden index. No such view passes the
//! check, so E2 never unmasks. J changes its pair key with the dealer three times, which the crate's four draw numbers
//! allow, and replays each view to the dealer. The MAC for E2 travels under one pad. If its key is this pair key, each
//! XOR gives 256 equations on the masks of E2, and so on these carries. No party is copied: signers on the same
//! stored keys run side by side only to save time. All sizes are the crate's.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::bits::{System, lines, threads};
use attacks_stateless::{report, roomy};
use nunatak::field::{Field, Gf256};
use nunatak_stateless::adder::Role;
use nunatak_stateless::link::{encrypt_named, eta_mac, words_bytes};
use nunatak_stateless::oracle::{Key, prf};
use nunatak_stateless::party::Party;
use pairs::{Group, J, Judge, Sent, Signed, Talk, answer, difference, open, words};

const ROLES: [usize; 3] = [0, J, 1];
const MESSAGES: usize = 9;
/// The flipped coordinates in one view. Three XORs give 768 equations.
const MOST: usize = 704;

/// The carry into place 17 on plan 0, where bit j of flips flips opening j. Openings 2d - 2 and 2d - 1 are the G of
/// all digits below d and the P of digit d.
fn carry(a: u32, r: u32, flips: u32) -> bool {
    let digit = |d: u32| {
        let (place, size) = if d == 0 { (0, 4) } else { (3 * d - 1, 8) };
        let sum = (a >> place) % size + (r >> place) % size;
        (sum >= size, sum == size - 1)
    };
    let flip = |j: u32| flips >> j & 1 == 1;
    (1..6).fold(digit(0).0, |g, d| digit(d).0 ^ ((g ^ flip(2 * d - 2)) & (digit(d).1 ^ flip(2 * d - 1))))
}

/// The entropy of the classes into which labels part some weights.
fn entropy(labels: &[u32], weights: &[f64]) -> f64 {
    let mut sums = std::collections::BTreeMap::new();
    labels.iter().zip(weights).for_each(|(l, w)| *sums.entry(*l).or_insert(0.0) += w);
    sums.values().map(|&p: &f64| if p > 0.0 { -p * p.log2() } else { 0.0 }).sum()
}

/// One false view: the message, and the flips at each of some coordinates.
#[derive(Default)]
struct View {
    message: usize,
    flips: Vec<(usize, u32)>,
    talk: Option<Talk>,
    /// The masks of E2 if each carry is the true one, and the bits that change at each coordinate if it is not.
    masks: Vec<u8>,
    changes: Vec<u32>,
    /// The pair key and the message of D to E2 in the round of the proofs, under each key.
    sent: Vec<(Key, Vec<u8>)>,
    /// Whether the carry at each of these coordinates differs from the true one, as the equations fix it.
    read: Vec<Option<bool>>,
}

/// I_A and r on the nonce of a message.
fn known(group: &Group, s: &Signed) -> (Vec<u32>, Vec<u32>) {
    let talk = Talk::new(&group.own, &s.session(0, ROLES, &[s.nu]), Default::default());
    (talk.indices(&group.own, 1), talk.shared(&group.own, 1))
}

/// The views on one message. At each coordinate J takes up to three sets of flips that best part the values of the
/// index that the release leaves open. It makes digits 3 to 5 pass the carry on.
fn plan(group: &Group, s: &Signed, message: usize) -> Vec<View> {
    let ((ia, r), mut turns) = (known(group, s), [Vec::new(), Vec::new(), Vec::new()]);
    for c in 0..1280 {
        let choices: Vec<_> = s.choices(c).collect();
        let weights: Vec<f64> =
            choices.iter().map(|x| (-f64::from(x.0).powi(2) / 654.0).exp() / 45.3).collect();
        let (a, r, mut labels) = (ia[c], r[c], vec![0; choices.len()]);
        let at = |flips: u32| choices.iter().map(move |x| carry(a + x.1, r, flips));
        if at(0).any(|b| b) && at(0).any(|b| !b) {
            continue;
        }
        let passes = |d: u32| ((a + choices[196].1) >> (3 * d - 1)) % 8 + (r >> (3 * d - 1)) % 8 == 7;
        let high = (3..6).filter(|&d| !passes(d)).fold(0, |f, d| f | 1 << (2 * d - 1));
        for turn in &mut turns {
            let split =
                |low: u32| at(high | low).zip(&labels).map(|(b, l)| 2 * l + u32::from(b)).collect::<Vec<_>>();
            let scores = (0..16).map(|low| (entropy(&split(low), &weights), low));
            let best = scores.fold((0.0, 0), |best, x| if x.0 > best.0 + 1e-9 { x } else { best });
            if best.0 > entropy(&labels, &weights) + 0.1 {
                labels = split(best.1);
                turn.push((c, high | best.1));
            }
        }
    }
    let mut views: Vec<View> = Vec::new();
    for job in turns.concat() {
        match views.iter_mut().find(|v| v.flips.len() < MOST && v.flips.iter().all(|x| x.0 != job.0)) {
            Some(view) => view.flips.push(job),
            None => views.push(View { message, flips: vec![job], ..View::default() }),
        }
    }
    views
}

/// The first run of a view, up to the round of the proofs, with the false shares of J.
fn run(group: &Group, s: &Signed, signers: &mut [Party], view: &mut View) {
    let (own, (ia, r)) = (&group.own, known(group, s));
    let mut talk = Talk::new(own, &s.session(0, ROLES, &[s.nu]), Default::default());
    let mut adder = talk.adder(own, Role::First, &r);
    let mut planes = vec![0u64; 20 * 11];
    for &(c, flips) in &view.flips {
        (0..10).for_each(|j| planes[20 * j + c / 64] |= u64::from(flips >> j & 1) << (c % 64));
    }
    for e in 0..=6 {
        let mut sent = Sent::default();
        sent[0] = talk.reply(&mut signers[0], 0).expect("a deal");
        sent[2] = talk.reply(&mut signers[1], 2).expect("shares");
        if e == 0 {
            adder.deal_round(&talk.views[0]);
        } else {
            let flipped =
                |shares: Vec<u64>| shares.iter().zip(&planes[40 * (e - 1)..]).map(|(x, f)| x ^ f).collect();
            let (shares, mut bytes): (Vec<u64>, _) = (flipped(adder.open(e, &talk.views[e])), Vec::new());
            words_bytes(&shares, &mut bytes);
            let (pair, name) = (&own.pair[1], &own.names[1]);
            sent[1][2] = Some(encrypt_named(pair, name, &talk.views[e], J, 1, &bytes));
            let theirs = words(&open(own, &talk.views[e], 1, sent[2][1].as_ref().expect("shares")));
            adder.deal_products(e);
            adder.hear(e, &flipped(theirs));
        }
        talk.deliver(&own.kd, sent);
    }
    let mine = adder.top(&talk.views[7]);
    let reply = talk.reply(&mut signers[1], 2).expect("top shares");
    let theirs = words(&open(own, &talk.views[7], 1, reply[1].as_ref().expect("top shares"))[..480]);
    let sums: Vec<u32> = (0..1280).map(|c| (8 + u32::from(s.g[c]) - (r[c] >> 17)) % 8).collect();
    let planes = nunatak_stateless::adder::slice(&sums, 3).concat();
    let masks: Vec<u64> = (0..60).map(|w| planes[w] ^ mine[w] ^ theirs[w] ^ adder.eta_halves()[w]).collect();
    words_bytes(&masks, &mut view.masks);
    for &(c, _) in &view.flips {
        let step = if carry(ia[c] + s.choices(c).next().expect("a value").1, r[c], 0) { 7 } else { 1 };
        view.changes.push(sums[c] ^ ((sums[c] + step) % 8));
    }
    view.talk = Some(talk);
}

/// Solves for the carries. The MAC is the sum of block j times Delta^(16 - j), j = 0 to 14, and a rest.
fn solve(view: &mut View) {
    let at = &view.talk.as_ref().expect("a run").views[7];
    let powers = |key: &Key| {
        let delta = Gf256::draw(&mut prf(key, b"eta-mac", at));
        let up = std::iter::successors(Some(delta), move |p| Some(p.mul(delta)));
        up.take(16).collect::<Vec<_>>()
    };
    let field = |bytes: &[u8]| Gf256::from_bytes(bytes).expect("32 bytes");
    let mut system = System::new(3, view.flips.len());
    let (first, low) = (&view.sent[0], powers(&view.sent[0].0));
    for (block, (key, sent)) in view.sent[1..].iter().enumerate() {
        let (high, xor) = (powers(key), difference(&first.1, sent));
        let shifts = |j: usize| {
            std::iter::successors(Some(low[15 - j].add(high[15 - j])), |p| Some(p.mul(Gf256::node(2))))
        };
        let unit: Vec<Gf256> = (0..15).flat_map(|j| shifts(j).take(256)).collect();
        let column = |(&(c, _), change): (&(usize, u32), &u32)| {
            (0..3).filter(|i| change >> i & 1 == 1).fold(Gf256::zero(), |v, i| v.add(unit[1280 * i + c])).0
        };
        let columns: Vec<_> = view.flips.iter().zip(&view.changes).map(column).collect();
        let macs = field(&eta_mac(&first.0, at, &view.masks)).add(field(&eta_mac(key, at, &view.masks)));
        system.put(block, &lines(&columns, &macs.add(field(&xor[xor.len() - 32..])).0));
    }
    let solved = system.solve(1);
    view.read = solved.values.into_iter().map(|v| v.filter(|_| solved.fits)).collect();
}

/// A step on each view, with signers on the present keys.
fn each(group: &Group, views: &mut [View], step: impl Fn(&mut [Party], &mut View) + Sync) {
    std::thread::scope(|scope| {
        for part in views.chunks_mut(views.len().div_ceil(threads())) {
            let work = || {
                let mut signers = [group.signer(0), group.signer(1)];
                part.iter_mut().for_each(|view| step(&mut signers, view));
            };
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).expect("a thread");
        }
    });
}

#[test]
fn false_views_under_four_keys() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let judge = Judge::of(&group);
        let signed: Vec<Signed> = (0..MESSAGES).map(|m| group.sign(&format!("message {m}"))).collect();
        let mut views: Vec<View> = (0..MESSAGES).flat_map(|m| plan(&group, &signed[m], m)).collect();
        each(&group, &mut views, |signers, view| run(&group, &signed[view.message], signers, view));
        for draw in 0..4 {
            if draw > 0 {
                group.change_key(0, draw);
            }
            each(&group, &mut views, |signers, view| {
                let talk = view.talk.as_ref().expect("a run");
                let reply = answer(&mut signers[0], &talk.replay(0, 7), &talk.session.message);
                view.sent.push((group.own.pair[0], reply.expect("a MAC").out[2].take().expect("a MAC")));
            });
        }
        each(&group, &mut views, |_, view| solve(view));
        let (mut seen, mut right, mut all) = (Vec::new(), 0, 0);
        for (m, s) in signed.iter().enumerate() {
            let ((ia, r), hidden) = (known(&group, s), judge.hidden(s));
            let mut facts = vec![Vec::new(); 1280];
            for view in views.iter().filter(|v| v.message == m) {
                all += view.flips.len();
                for (&(c, flips), read) in view.flips.iter().zip(&view.read) {
                    facts[c].extend(read.map(|differs| (flips, differs)));
                }
            }
            let holds = |c: usize, index: u32, &(flips, differs): &(u32, bool)| {
                (carry(ia[c] + index, r[c], flips) != carry(ia[c] + index, r[c], 0)) == differs
            };
            right +=
                (0..1280).map(|c| facts[c].iter().filter(|f| holds(c, hidden[c], f)).count()).sum::<usize>();
            seen.push(s.seen(|c, index| !facts[c].is_empty() && facts[c].iter().all(|f| holds(c, index, f))));
        }
        let outcome = format!("carries on flipped shares read {right} of {all}");
        report(
            &format!("{} false views under four keys", views.len()),
            &outcome,
            &format!("carries on flipped shares read 0 of {all}"),
        );
        for n in [4, 8, MESSAGES] {
            let play = format!("the releases of {n} messages");
            report(&play, &judge.on(&seen[..n]), "polynomials of s1 0 of 5, forgery false");
        }
    })
}
