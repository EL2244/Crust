//! A small ledger, one-bit changes to postings, attacks, and the rank of a session's view.
//!
//! The table has 2^16 rows and a batch has 4 slots, with 2^13 positions and 14 zero bits on them.
//! Everything else is as at P1.

use crate::aggregator::*;
use crate::field::*;
use crate::note::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::*;
use crate::seed_tree::*;
use crate::sigma::Lie;
use crate::table::Row;
use crate::transcript::*;
use crate::validator::*;
use crate::wallet::*;
use crate::wire::*;
use crate::world::*;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};

const SMALL: Shape = Shape { folds: [16, 8, 8], top_bits: 6, contracted: 2 };
const CLEAR: usize = 0;
const COMPRESSED: usize = 1;
const EITHER: usize = 2;
const OUT: [u64; 2] = [35_000, 200_557];
type Notes = Vec<[(usize, usize); 2]>;

fn world(seeded: bool, off: Option<Check>) -> (World, Notes) {
    let set = |s| Params { off, ..Params::new(SMALL, 2, s, seeded, 13, 14) };
    let mut w = World::new([Session::Clear, Session::Compressed, Session::Either].map(set).to_vec(), 60_000);
    w.new_wallets(4);
    let notes = w.fund(!seeded);
    (w, notes)
}

fn spends(w: &mut World, number: usize, notes: &Notes) -> Vec<Spend> {
    let one = |i: usize| {
        let payment = w.payment(notes[i], OUT, 10);
        w.spend(number, i, payment)
    };
    (0..4).map(one).collect()
}

fn form(number: usize) -> Posting {
    if number == CLEAR { Posting::Clear } else { Posting::Compressed }
}

/// A cheat in slot 0.
fn cheat(w: &mut World, number: usize, inputs: [(usize, usize); 2], values: [u64; 2], exit: u64) -> Spend {
    let payment = w.payment(inputs, values, exit);
    Spend { honest: false, ..w.spend(number, 0, payment) }
}

/// A corrupt aggregator posts every slot that releases, and needs slot 0 among them.
fn post_all(w: &mut World, number: usize, s: &mut [Spend], owners: [usize; 4], adversary: Adversary) -> Res<()> {
    let batch = w.run(s, adversary);
    let first = w.release(&batch, &mut s[0], owners[0])?;
    let others: Vec<_> = (1..4).filter_map(|i| Some((i, w.release(&batch, &mut s[i], owners[i]).ok()?))).collect();
    w.post(&batch.post(number, form(number), &[vec![(0, first)], others].concat()).bytes).map(|_| ())
}

const OWN: [usize; 4] = [0, 1, 2, 3];

static FAILED: AtomicBool = AtomicBool::new(false);

fn verdict(good: bool) -> &'static str {
    FAILED.fetch_or(!good, Ordering::Relaxed);
    if good { "PASS" } else { "FAIL" }
}

/// The attack must fail, and must succeed once the named check is off.
fn attack(name: &str, check: Option<Check>, numbers: &[usize], run: &dyn Fn(Option<Check>, usize) -> Res<()>) {
    for &number in numbers {
        let (on, off) = (run(None, number), check.map(|c| run(Some(c), number)));
        let verdict = verdict(on.is_err() && off.is_none_or(|r| r.is_ok()));
        let off = off.map_or(String::new(), |r| format!("; with {:?} off: {r:?}", check.unwrap()));
        println!("{verdict} {name}, {:?}: {on:?}{off}", form(number));
    }
}

/// Runs all tests, and says whether they passed.
pub fn all() -> bool {
    oracles();
    unsigned_ledger();
    seeded_ledger();
    supply_attacks();
    proof_attacks();
    table_attacks();
    authority_attacks();
    step_eight();
    constraint_attacks();
    sigma_attacks();
    grinding_attacks();
    ledger_rules();
    wallet_rules();
    hash_inputs();
    second_opening();
    rank();
    !FAILED.load(Ordering::Relaxed)
}

fn oracles() {
    let (key, message) = ([1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12]);
    let mut reference =
        blake3::Hasher::new_keyed(bytes(&key).try_into().unwrap()).update(bytes(&message)).finalize_xof();
    let (mut expected, mut many) = ([0u8; 64], [0; 8]);
    reference.set_position(64 * ((Type::Leaf as u64) << 32 | 9));
    reference.fill(&mut expected);
    blocks(&key, Type::Leaf, 1, |_| (9, message), |_, o| many = o);
    let same = bytes(&many) == expected && bytes(&block(&key, Type::Leaf, 9, &message)) == &expected[..32];
    println!("{} block calls agree with the blake3 crate", verdict(same));
}

fn state(w: &World, what: &str) {
    let l = &w.ledger;
    println!(
        "LEDGER {what}: height {}, rows {}, nullifiers {}, pool {}",
        l.tip().height,
        l.tip().rows,
        l.nullifiers.len(),
        l.pool
    );
}

/// Flips one bit at many places, and counts the reasons for rejection.
fn tamper(w: &World, what: &str, posting: &[u8], step: usize) {
    let flip = |i: usize| {
        let mut changed = posting.to_vec();
        changed[i] ^= 1 << (i % 8);
        w.ledger.verify(&changed).err().unwrap_or("ACCEPTED")
    };
    let places: Vec<usize> = (0..200).chain((200..posting.len()).step_by(step)).collect();
    let mut reasons = BTreeMap::new();
    for reason in places.par_iter().map(|&i| flip(i)).collect::<Vec<_>>() {
        *reasons.entry(reason).or_insert(0) += 1;
    }
    let all_refused = verdict(!reasons.contains_key("ACCEPTED"));
    println!("{all_refused} {} one-bit changes to {what} of {} bytes: {reasons:?}", places.len(), posting.len());
    let (cut, longer) =
        (w.ledger.verify(&posting[..posting.len() - 1]).err(), w.ledger.verify(&[posting, &[0]].concat()).err());
    println!("{} the same cut by a byte: {cut:?}, extended: {longer:?}", verdict(cut.is_some() && longer.is_some()));
}

/// Wallet i pays wallet i + 1 and takes its change, on fresh invoices.
fn ring(w: &mut World, number: usize, notes: &Notes) -> (Vec<Spend>, Notes) {
    let seeded = w.ledger.allowed[0].seeded;
    let next: Notes = w.wallets.iter_mut().map(|x| [(x.issue(seeded, 1), 0), (x.issue(seeded, 1), 0)]).collect();
    let one = |i: usize| {
        let outputs = [(w.invoice((i + 1) % 4, next[(i + 1) % 4][0]), OUT[0]), (w.invoice(i, next[i][1]), OUT[1])];
        w.spend(number, i, Payment { inputs: notes[i], outputs, exit: 10, memo: vec![] })
    };
    ((0..4).map(one).collect(), next)
}

fn opened(w: &World) -> Vec<usize> {
    w.wallets.iter().map(|x| x.families[0].opened).collect()
}

fn unsigned_ledger() {
    let (mut w, notes) = world(false, None);
    let p = &w.ledger.allowed[COMPRESSED];
    println!(
        "t {}, n_f {}, s {}; Sigma: packing 2^{}, {} queries",
        p.shown, p.wires, p.multiplier, p.log_pack, p.queries
    );
    state(&w, "mint");
    let (mut s, _) = ring(&mut w, COMPRESSED, &notes);
    s[2].leaves_at = 3;
    let batch = w.run(&mut s, HONEST);
    let admitted: Vec<bool> = (0..4).map(|i| batch.admits(i).is_ok()).collect();
    let good = verdict(admitted == [true, true, false, true] && opened(&w) == [0; 4]);
    println!("{good} abandoned before the release: admitted {admitted:?}, trees opened {:?}", opened(&w));
    let (mut s, _) = ring(&mut w, COMPRESSED, &notes);
    let batch = w.run(&mut s, HONEST);
    let releases = w.releases(&batch, &mut s);
    w.empty_blocks(WINDOW);
    let late = w.post(&batch.post(COMPRESSED, Posting::Compressed, &releases).bytes).err();
    let good = verdict(late == Some("expired") && opened(&w) == [1; 4]);
    println!("{good} released and withheld: {late:?}, trees opened {:?}", opened(&w));
    let (mut s, next) = ring(&mut w, COMPRESSED, &notes);
    let batch = w.run(&mut s, HONEST);
    let other = w.wallets[0].issue(false, 2);
    w.fund(false);
    let releases = w.releases(&batch, &mut s);
    w.post(&batch.post(COMPRESSED, Posting::Compressed, &releases).bytes).unwrap();
    state(&w, "a mint, then four payments on the next trees against the older prefix");
    println!(
        "{} unpaid notes are not credited",
        verdict(w.wallets[0].families[other].notes.iter().all(|n| n.credit.is_none()))
    );

    // The received notes are spent again, with an exit and a message. One wallet leaves.
    let again = |i: usize| {
        let payment = Payment { memo: vec![9; 20], ..w.payment(next[i], [100, 0], OUT[0] + OUT[1] - 100) };
        w.spend(EITHER, i, payment)
    };
    let mut s: Vec<Spend> = (0..4).map(again).collect();
    s[3].leaves_at = 7;
    let batch = w.run(&mut s, HONEST);
    let releases = w.releases(&batch, &mut s);
    let [whole, lone, short] = [
        batch.post(EITHER, Posting::Clear, &releases),
        batch.post(EITHER, Posting::Hinted, &releases[2..]),
        batch.post(EITHER, Posting::Compressed, &releases[..2]),
    ];
    tamper(&w, "a clear posting", &whole.bytes, 11);
    tamper(&w, "a lone slot with hints", &lone.bytes, 5);
    tamper(&w, "a compressed posting", &short.bytes, 29);
    w.post(&short.bytes).unwrap();
    state(&w, "two slots in compressed form");
    w.post(&lone.bytes).unwrap();
    state(&w, "a third slot of the same session, alone in clear form");
    let again = [w.post(&whole.bytes).err(), w.post(&lone.bytes).err()];
    println!("{} posted again: {again:?}", verdict(again == [Some("nullifier used"); 2]));
}

fn seeded_ledger() {
    let (mut w, notes) = world(true, None);
    let (mut s, _) = ring(&mut w, CLEAR, &notes);
    let batch = w.run(&mut s, HONEST);
    let releases = w.releases(&batch, &mut s);
    let posted = batch.post(CLEAR, Posting::Clear, &releases);
    tamper(&w, "a seeded clear posting", &posted.bytes, 97);
    w.post(&posted.bytes).unwrap();
    state(&w, "seeded: four payments");
    // Every wallet loses all but its seed.
    let first = w.table.len() - w.sides.len();
    let mut notes = Notes::new();
    for wallet in &mut w.wallets {
        *wallet = Wallet::new(wallet.seed, coins(&w.coins.words()));
        for (i, side) in w.sides.iter().enumerate() {
            wallet.recover(first + i, &w.table.row(first + i, w.table.len()), side);
        }
        let unspent = |f: &usize| !w.ledger.nullifiers.contains(&wallet.families[*f].notes[0].h);
        let found: Vec<usize> = (0..wallet.families.len()).filter(unspent).collect();
        notes.push([(found[0], 0), (found[1], 0)]);
    }
    let found: Vec<usize> = w.wallets.iter().map(|x| x.families.len()).collect();
    println!("{} restored from seeds: {found:?} notes found", verdict(found == [4; 4]));
    // Someone who has read an invoice pays dust to it, with a valid tag.
    let (invoice, before) = (w.invoice(0, notes[0][0]), *credit(&mut w, &notes, 0));
    let dust = row_on(&invoice.alpha, 1, &w.coins.triple());
    w.wallets[0].recover(w.table.len(), &dust, &Side { tag: tag(&invoice.credit_key, &dust), nonce: invoice.nonce });
    let kept = w.wallets[0].families.len() == 4 && *credit(&mut w, &notes, 0) == before;
    println!("{} dust on a restored invoice makes no second note and is not credited", verdict(kept));
    let again = |i: usize| {
        let payment = w.payment(notes[i], [OUT[0], OUT[1] - 7], 7);
        w.spend(COMPRESSED, i, payment)
    };
    let mut s: Vec<Spend> = (0..4).map(again).collect();
    let batch = w.run(&mut s, HONEST);
    let releases = w.releases(&batch, &mut s);
    w.post(&batch.post(COMPRESSED, Posting::Compressed, &releases).bytes).unwrap();
    state(&w, "seeded: the restored notes are spent");
}

const BOTH: &[usize] = &[CLEAR, COMPRESSED];

/// Slot 0 cheats, after change has altered its wallet and edit its witness.
fn false_slot(
    (off, number): (Option<Check>, usize),
    (values, exit): ([u64; 2], u64),
    change: &dyn Fn(&mut World, &Notes),
    edit: &dyn Fn(&mut Spend),
    adversary: Adversary,
) -> Res<()> {
    let (mut w, notes) = world(false, off);
    change(&mut w, &notes);
    let mut s = spends(&mut w, number, &notes);
    s[0] = cheat(&mut w, number, notes[0], values, exit);
    edit(&mut s[0]);
    post_all(&mut w, number, &mut s, OWN, adversary)
}

fn credit<'a>(w: &'a mut World, notes: &Notes, wallet: usize) -> &'a mut (usize, u64) {
    let (family, note) = notes[wallet][0];
    w.wallets[wallet].families[family].notes[note].credit.as_mut().unwrap()
}

fn supply_attacks() {
    let more = (OUT, 5010);
    attack("an exit that the inputs do not cover", Some(Check::Net), BOTH, &|off, n| {
        false_slot((off, n), more, &|_, _| {}, &|_| {}, HONEST)
    });
    attack("Y made for a smaller exit than the release shows", Some(Check::Net), BOTH, &|off, n| {
        false_slot((off, n), more, &|_, _| {}, &|_| {}, &|stage, s, _, _| {
            if stage == Stage::Linked {
                let excess = s[0].linked.as_ref().unwrap().coefficients[LINK - 1] * 5000;
                s[0].link.y[0] -= excess;
            }
        })
    });
    attack("the last V absorbs the excess", Some(Check::Exponent), BOTH, &|off, n| {
        false_slot((off, n), more, &|_, _| {}, &|s| s.f[s.p.input(0).v + LANES - 1] += fp(5000), HONEST)
    });
    attack("the copy of the mask absorbs the excess", None, BOTH, &|off, n| {
        false_slot((off, n), more, &|_, _| {}, &|s| s.f[s.p.input(0).mask] += fp(5000), HONEST)
    });
    attack("an output of value -5", Some(Check::Digits), BOTH, &|off, n| {
        false_slot((off, n), ([P - 5, OUT[0] + OUT[1] + 5], 10), &|_, _| {}, &|_| {}, HONEST)
    });
    attack("an input counted at a larger value", None, BOTH, &|off, n| {
        false_slot((off, n), ([OUT[0] + 1, OUT[1]], 10), &|w, notes| credit(w, notes, 0).1 += 1, &|_| {}, HONEST)
    });
    attack("a row of padding spent", None, BOTH, &|off, n| {
        false_slot((off, n), (OUT, 10), &|w, notes| credit(w, notes, 0).0 = 65_535, &|_| {}, HONEST)
    });
    attack("another wallet's row under the cheat's note", None, BOTH, &|off, n| {
        false_slot((off, n), (OUT, 10), &|w, notes| credit(w, notes, 0).0 = credit(w, notes, 1).0, &|_| {}, HONEST)
    });
    attack("the same, with Y adjusted so that steps 1 to 7 pass", None, BOTH, &|off, number| {
        let (mut w, notes) = world(false, off);
        let (own, other) = (credit(&mut w, &notes, 0).0, credit(&mut w, &notes, 1).0);
        credit(&mut w, &notes, 0).0 = other;
        let mut s = spends(&mut w, number, &notes);
        s[0] = cheat(&mut w, number, notes[0], OUT, 10);
        let (a, b) = (w.table.row(own, own + 1), w.table.row(other, other + 1));
        let shift: Vec<L> = (0..3).map(|c| b[3 + c] - b[c] * FUNDS[0] - (a[3 + c] - a[c] * FUNDS[0])).collect();
        let batch = w.run(&mut s, &|stage, s, ch, _| {
            if stage == Stage::Linked {
                s[0].link.y[0] += dot(&ch.rho0[3..], &shift);
            }
        });
        assert!(batch.admits(0).is_ok());
        let release = w.release(&batch, &mut s[0], 0)?;
        w.post(&batch.post(number, form(number), &[(0, release)]).bytes).map(|_| ())
    });
    attack("a nullifier again in a later block, on the next tree", Some(Check::Nullifiers), BOTH, &|off, number| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        post_all(&mut w, number, &mut s, OWN, HONEST).unwrap();
        let mut s = spends(&mut w, number, &notes);
        post_all(&mut w, number, &mut s, OWN, HONEST)
    });
    attack("a nullifier twice in one batch, on two trees", Some(Check::Nullifiers), BOTH, &|off, number| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        w.wallets[0].families[0].opened = 1;
        s[1] = cheat(&mut w, number, notes[0], OUT, 10);
        w.wallets[0].families[0].opened = 0;
        post_all(&mut w, number, &mut s, [0, 0, 2, 3], HONEST)
    });
}

/// Slot 0 takes 5000 more than its inputs cover. After the session, edit may change what the
/// aggregator holds.
fn excess(off: Option<Check>, number: usize, adversary: Adversary, edit: &dyn Fn(&mut Batch, &Spend)) -> Res<()> {
    let (mut w, notes) = world(false, off);
    let mut s = spends(&mut w, number, &notes);
    s[0] = cheat(&mut w, number, notes[0], OUT, 5010);
    let mut batch = w.run(&mut s, adversary);
    edit(&mut batch, &s[0]);
    let release = w.release(&batch, &mut s[0], 0)?;
    w.post(&batch.post(number, form(number), &[(0, release)]).bytes).map(|_| ())
}

/// What Pi(zeta) lacks for the check at zeta. Gamma(f) is lambda_1 theta^(tau + 1) 5000, and the
/// cheat's Pi interpolates Gamma(f) / X.
fn lacking(batch: &Batch, s: &Spend) -> L {
    let (ch, link) = (&batch.session.ch, s.linked.as_ref().unwrap().coefficients[LINK - 1]);
    let at: Vec<L> = (1..=16).map(|x| ch.lambda[0] * link * 5000 * inv(x)).collect();
    ch.lambda[0] * link * 5000 * ch.zeta.inv() - horner(&batch.p.pi_coefficients.coefficients(&at), ch.zeta)
}

/// Attacks on the three algebraic checks and on the steps of Sigma.
fn proof_attacks() {
    attack("a false constraint", Some(Check::Zeta), &[CLEAR], &|off, n| excess(off, n, HONEST, &|_, _| {}));
    attack("the copy of the mask changed once theta is known", Some(Check::Columns), BOTH, &|off, n| {
        let late: Adversary = &|stage, s, _, _| {
            let (wire, linked) = (s[0].p.input(0).mask, s[0].linked.as_ref());
            let excess = linked.map_or(ZERO, |l| l.coefficients[LINK - 1] * 5000);
            match stage {
                Stage::Linked => s[0].f[wire] += excess,
                Stage::Before(MESSAGES) => s[0].f[wire] -= excess,
                _ => {}
            }
        };
        excess(off, n, late, &|_, _| {})
    });
    attack("z made from another f_0 than the leaves hold", Some(Check::Columns), BOTH, &|off, n| {
        false_slot((off, n), (OUT, 10), &|_, _| {}, &|_| {}, &|stage, s, _, _| match stage {
            Stage::Before(Z) => s[0].f0[0] = add(s[0].f0[0], 1),
            Stage::Before(1) => s[0].f0[0] = sub(s[0].f0[0], 1),
            _ => {}
        })
    });
    attack("Pi changed after zeta, so that the checks hold", None, BOTH, &|off, n| {
        excess(off, n, HONEST, &|batch, s| {
            let lacking = lacking(batch, s);
            batch.messages[0][PI][0] += lacking;
            assert!(batch.admits(0).is_ok());
        })
    });
    attack("the same, keeping both out-of-domain answers", Some(Check::SigmaColumns), &[COMPRESSED], &|off, n| {
        excess(off, n, HONEST, &|batch, s| {
            let (a, b, zeta) =
                (batch.session.samples[2 * PI].1[0], batch.session.samples[2 * PI + 1].1[0], batch.session.ch.zeta);
            let scale = lacking(batch, s) * ((zeta - a) * (zeta - b)).inv();
            batch.messages[0][PI].iter_mut().zip([a * b, -(a + b), ONE]).for_each(|(c, x)| *c += scale * x);
            assert!(batch.admits(0).is_ok());
        })
    });
    let steps = [Check::SigmaSlots, Check::SigmaWires, Check::SigmaEvaluation, Check::SigmaColumns];
    for (depth, check) in steps.into_iter().enumerate() {
        attack(
            &format!("a false constraint, carried past {depth} checks of Sigma"),
            Some(check),
            &[COMPRESSED],
            &|off, n| excess(off, n, HONEST, &|batch, _| batch.lie = Lie { depth, ..Default::default() }),
        );
    }
}

fn table_attacks() {
    let invent = |w: &mut World, notes: &Notes| {
        let i = credit(w, notes, 0).0;
        let row = w.table.row(i, i + 1);
        (0..3).for_each(|c| w.table.z[i][c] += row[c] * 777);
        credit(w, notes, 0).1 += 777;
    };
    attack("an invented row in the aggregator's table", Some(Check::Sketch), BOTH, &|off, n| {
        let only_the_cheat: Adversary = &|_, s, _, _| s[1..].iter_mut().for_each(|x| x.leaves_at = 0);
        false_slot((off, n), ([OUT[0] + 777, OUT[1]], 10), &invent, &|_| {}, only_the_cheat)
    });
    attack("the same, alone with hints", Some(Check::Sketch), &[CLEAR], &|off, n| {
        let (mut w, notes) = world(false, off);
        invent(&mut w, &notes);
        let mut s = spends(&mut w, n, &notes);
        s[0] = cheat(&mut w, n, notes[0], [OUT[0] + 777, OUT[1]], 10);
        let batch = w.run(&mut s, HONEST);
        let release = w.release(&batch, &mut s[0], 0)?;
        w.post(&batch.post(n, Posting::Hinted, &[(0, release)]).bytes).map(|_| ())
    });
    attack(
        "the same, posted with a contraction of the true table",
        Some(Check::SigmaTable),
        &[COMPRESSED],
        &|off, n| {
            let (mut w, notes) = world(false, off);
            let true_table = w.table.clone();
            invent(&mut w, &notes);
            let mut s = spends(&mut w, n, &notes);
            s[0] = cheat(&mut w, n, notes[0], [OUT[0] + 777, OUT[1]], 10);
            let mut batch = w.run(&mut s, HONEST);
            batch.lie.contracted = Some(true_table.fold(&batch.p, &batch.session.ch, batch.prefix.rows));
            let release = w.release(&batch, &mut s[0], 0)?;
            w.post(&batch.post(n, form(n), &[(0, release)]).bytes).map(|_| ())
        },
    );
    for (entry, name) in
        [(3, "a false entry of F_J, far from the wallets' own"), (58, "a false entry of F_J, their own")]
    {
        attack(name, None, &[CLEAR], &|off, number| {
            let (mut w, notes) = world(false, off);
            let mut s = spends(&mut w, number, &notes);
            w.run(&mut s, &|stage, _, _, folded| {
                if stage == Stage::Folded {
                    folded[entry] += ONE;
                }
            });
            s.iter().any(|x| !x.sent[PI].is_empty()).then_some(()).ok_or("no wallet sends Pi")
        });
    }
}

/// The payer of both inputs reads a release and learns mu and V. It then runs a session of its
/// own for other outputs, and reuses the opening.
fn reuse_opening(off: Option<Check>, number: usize, seeded: bool) -> Res<()> {
    let (mut w, notes) = world(seeded, off);
    let mut s = spends(&mut w, number, &notes);
    let batch = w.run(&mut s, HONEST);
    w.release(&batch, &mut s[0], 0).unwrap();
    let delta = s[0].linked.as_ref().unwrap().delta;
    w.wallets[0].families.iter_mut().for_each(|f| f.opened = 0);
    let mut thief = spends(&mut w, number, &notes);
    thief[0].honest = false;
    let batch = w.run(&mut thief, &|stage, s, ch, _| {
        if stage == Stage::Linked {
            let (old, masks) = (s[0].linked.clone().unwrap(), s[0].statement.masks());
            let new = Linked::new(&s[0].p, old.ed, delta, old.theta);
            for (i, input) in s[0].inputs.clone().iter().enumerate() {
                let q: Vec<L> = (0..LANES).map(|j| input.v[j] + encode(&input.note.mu)[j] * delta[j] as u64).collect();
                s[0].link.y[i] = new.fingerprint(ch, &s[0].statement, i, masks.input[i], &q);
            }
            s[0].linked = Some(new);
        }
    });
    w.post(&batch.post(number, form(number), &[(0, thief[0].opening(&delta))]).bytes).map(|_| ())
}

fn authority_attacks() {
    attack("a released opening under other outputs", Some(Check::Delta), BOTH, &|off, n| reuse_opening(off, n, false));
    attack("a release moved to another slot of its session", None, BOTH, &|off, number| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        s[1] = Spend { honest: false, ..s[0].clone() };
        let batch = w.run(&mut s, &|stage, s, _, _| {
            if stage == Stage::Linked {
                (s[1].link, s[1].linked) = (s[0].link.clone(), s[0].linked.clone());
            }
        });
        let release = w.release(&batch, &mut s[0], 0).unwrap();
        w.post(&batch.post(number, form(number), &[(1, release)]).bytes).map(|_| ())
    });
    attack("a thief with all secrets but the signing keys", Some(Check::Signature), &[COMPRESSED], &|off, number| {
        let (mut w, notes) = world(true, off);
        let mut s = spends(&mut w, number, &notes);
        let batch = w.run(&mut s, HONEST);
        let honest = w.release(&batch, &mut s[0], 0).unwrap();
        let mut thief = spends(&mut w, number, &notes);
        let batch = w.run(&mut thief, HONEST);
        // The best that it has are the signatures of the honest release.
        let mut release = w.release(&batch, &mut thief[0], 0).unwrap();
        let (len, input) =
            (crate::signature::SIGNATURE_BYTES, 1 + 16 * LANES + 160 + crate::signature::SIGNATURE_BYTES);
        for back in [0, input] {
            let (a, b) = (release.len() - back, honest.len() - back);
            release[a - len..a].copy_from_slice(&honest[b - len..b]);
        }
        w.post(&batch.post(number, form(number), &[(0, release)]).bytes).map(|_| ())
    });
}

/// Can an aggregator obtain a release that no ledger will accept?
fn step_eight() {
    let burn = |off, number, adversary: Adversary, edit: &dyn Fn(&mut Vec<u8>), wait: usize| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        let batch = w.run(&mut s, adversary);
        let mut part = batch.part(&[0], true);
        edit(&mut part);
        w.empty_blocks(wait);
        s[0].release(&mut w.wallets[0], &PAYEE, &part, w.ledger.tip().height).map(|_| ())
    };
    let check = Some(Check::StepEight);
    attack("release after rho_0 = 0", check, BOTH, &|off, n| {
        burn(off, n, &|_, _, ch, _| ch.rho0 = [ZERO; 6], &|_| {}, 0)
    });
    attack("release after a chosen zeta", check, BOTH, &|off, n| {
        burn(off, n, &|_, _, ch, _| ch.zeta = ONE, &|_| {}, 0)
    });
    attack("release under another st_2", check, BOTH, &|off, n| {
        burn(off, n, &|_, _, ch, _| ch.st2[0] ^= 1, &|_| {}, 0)
    });
    attack("release with a false sibling of sd", check, BOTH, &|off, n| burn(off, n, HONEST, &|b| b[0] ^= 1, 0));
    attack("release with a false path under R_0", check, BOTH, &|off, n| {
        burn(off, n, HONEST, &|b| *b.last_mut().unwrap() ^= 1, 0)
    });
    attack("release under the slot number i + n, which has the paths of slot i", check, BOTH, &|off, n| {
        let alias: Adversary = &|stage, s, ch, _| {
            if stage == Stage::Before(1) {
                s[0].link(ch, 4);
            }
        };
        burn(off, n, alias, &|_| {}, 0)
    });
    attack("release late in the window", check, BOTH, &|off, n| burn(off, n, HONEST, &|_| {}, WINDOW / 2 + 1));

    let (mut w, notes) = world(false, None);
    let (mut a, mut b) = (spends(&mut w, CLEAR, &notes), spends(&mut w, CLEAR, &notes));
    let (first, second) = (w.run(&mut a, HONEST), w.run(&mut b, HONEST));
    w.release(&first, &mut a[0], 0).unwrap();
    attack("two sessions on one tree both release", None, &[CLEAR], &|_, _| {
        let mut wallet = Wallet {
            coins: coins(&[0; 4]),
            families: w.wallets[0].families.clone(),
            ..Wallet::new([0; 4], coins(&[0; 4]))
        };
        b[0].clone().release(&mut wallet, &PAYEE, &second.part(&[0], true), w.ledger.tip().height).map(|_| ())
    });
    attack("one invoice paid twice by one release", None, &[CLEAR], &|off, number| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        let mut payment = w.payment(notes[0], OUT, 10);
        payment.outputs[1].0 = payment.outputs[0].0.clone();
        s[0] = w.spend(number, 0, payment);
        post_all(&mut w, number, &mut s, OWN, HONEST)
    });
    attack("a second answer in step 6", None, &[CLEAR], &|_, _| {
        a[1].clone().show_wires(&first.session.ch).map(|_| ()).ok_or("out of turn")
    });
}

/// The result must be this refusal and no other.
fn refused<T>(name: &str, result: Res<T>, reason: &str) {
    let result = result.err();
    println!("{} {name}: {result:?}", verdict(result == Some(reason)));
}

/// Puts rows on the ledger, as earlier batches could have posted them.
fn add_rows(w: &mut World, rows: &[Row]) -> usize {
    w.ledger.block(rows);
    w.append(rows, &vec![Side::default(); rows.len()])
}

/// An honest session in which every slot releases.
fn released(w: &mut World, number: usize, notes: &Notes) -> (Vec<Spend>, Batch, Vec<(usize, Vec<u8>)>) {
    let mut s = spends(w, number, notes);
    let batch = w.run(&mut s, HONEST);
    let releases = w.releases(&batch, &mut s);
    (s, batch, releases)
}

/// One forgery for each kind of constraint in step 5.
fn constraint_attacks() {
    // The cheat has paid its own invoice the values 0 to 2047 in one batch. The folds of these rows
    // are affine in each digit of the index, so a digit out of range points to a larger value.
    for (digit, step) in [1, 16, 128, 1024].into_iter().enumerate() {
        let (name, check) = match digit {
            FOLDS => ("a bit of e set to 5000".to_string(), Check::Bits),
            l => (format!("beta_{} set to 5000", l + 1), Check::Folds),
        };
        attack(&name, Some(check), BOTH, &|off, n| {
            let fill = |w: &mut World, notes: &Notes| {
                let (alpha, chi) = (w.invoice(0, notes[0][0]).alpha, w.coins.triple());
                add_rows(w, &vec![[ZERO; 6]; 60 * 1024 - w.table.len()]);
                let first = add_rows(w, &(0..2048).map(|v| row_on(&alpha, v, &chi)).collect::<Vec<_>>());
                *credit(w, notes, 0) = (first, 5000 * step);
            };
            let edit = |s: &mut Spend| s.f[s.p.input(0).beta + digit] = fp(5000);
            false_slot((off, n), ([5000 * step, FUNDS[1] - 10], 10), &fill, &edit, HONEST)
        });
    }
    attack("an output row above its digits", Some(Check::Outputs), BOTH, &|off, n| {
        false_slot(
            (off, n),
            ([OUT[0] + 5000, OUT[1]], 10),
            &|_, _| {},
            &|s| set_digits(OUT[0], &mut s.f[s.p.output(0)..]),
            HONEST,
        )
    });
    for j in 0..6 {
        attack(&format!("output equation {j} false"), Some(Check::Outputs), &[CLEAR], &|off, n| {
            false_slot((off, n), (OUT, 10), &|_, _| {}, &|s| s.f[s.p.output(j / 3) + DIGITS + j % 3] += ONE, HONEST)
        });
    }
    for (name, group) in [("first input", 0), ("second input", 1), ("first output", 2), ("second output", 3)] {
        attack(&format!("a digit above 15 in the {name}"), Some(Check::Digits), &[CLEAR], &|off, n| {
            let carry = |s: &mut Spend| {
                let digits = if group < 2 { s.p.input(group).digits } else { s.p.output(group - 2) };
                s.f[digits] += fp(16);
                s.f[digits + 1] -= ONE;
            };
            false_slot((off, n), (OUT, 10), &|_, _| {}, &carry, HONEST)
        });
    }
    attack("the second input counted at a larger value", None, BOTH, &|off, n| {
        let more = |w: &mut World, notes: &Notes| {
            let (family, note) = notes[0][1];
            w.wallets[0].families[family].notes[note].credit.as_mut().unwrap().1 += 1;
        };
        false_slot((off, n), ([OUT[0] + 1, OUT[1]], 10), &more, &|_| {}, HONEST)
    });
    attack("one note as both inputs of a slot", Some(Check::Nullifiers), BOTH, &|off, number| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, number, &notes);
        s[0] = cheat(&mut w, number, [notes[0][0]; 2], [FUNDS[0]; 2], 0);
        post_all(&mut w, number, &mut s, OWN, HONEST)
    });
    let forms = [(CLEAR, Posting::Clear), (CLEAR, Posting::Hinted), (COMPRESSED, Posting::Compressed)];
    for ((number, form), check) in forms.into_iter().zip([Check::Zeta, Check::Zeta, Check::SigmaSlots]) {
        attack(
            &format!("a false constraint in the last slot of a {form:?} posting"),
            Some(check),
            &[number],
            &|off, n| {
                let (mut w, notes) = world(false, off);
                let mut s = spends(&mut w, n, &notes);
                let payment = w.payment(notes[3], OUT, 5010);
                s[3] = Spend { honest: false, ..w.spend(n, 3, payment) };
                let batch = w.run(&mut s, HONEST);
                let releases: Vec<_> = (0..4).map(|i| (i, w.release(&batch, &mut s[i], i).unwrap())).collect();
                w.post(&batch.post(n, form, &releases).bytes).map(|_| ())
            },
        );
    }
    let (mut w, notes) = world(false, None);
    let (_, batch, _) = released(&mut w, CLEAR, &notes);
    let ((link, linked), p) = (batch.links[0].as_ref().unwrap(), &batch.p);
    let changed = |j: usize| {
        let mut columns = batch.columns[0].clone().unwrap();
        columns[j / 5].0[j % 5] = add(columns[j / 5].0[j % 5], 1);
        Relation::new(p, &batch.session.ch)
            .check(&batch.messages[0], link, linked, &columns, |_, e| Ok(mle(&batch.folded, e)))
    };
    let all = (0..5 * p.shown).all(|j| changed(j) == Err("column check"));
    println!("{} each of the {} entries of the shown columns is checked", verdict(all), 5 * p.shown);
    let (width, positions) = (p.positions / p.shown, &batch.session.ch.positions);
    let offsets: BTreeSet<usize> = positions.iter().map(|x| x % width).collect();
    let spread = positions.iter().enumerate().all(|(s, x)| x / width == s) && 2 * offsets.len() > p.shown;
    println!("{} one position in each stratum, at {} different offsets", verdict(spread), offsets.len());
}

/// What a corrupt aggregator can try inside Sigma.
fn sigma_attacks() {
    attack("two false slots whose errors cancel", Some(Check::SigmaWeights), &[COMPRESSED], &|off, n| {
        let (mut w, notes) = world(false, off);
        let mut s = spends(&mut w, n, &notes);
        for (i, value) in [(0, OUT[0] + 5000), (1, OUT[0] - 5000)] {
            let payment = w.payment(notes[i], [value, OUT[1]], 10);
            s[i] = Spend { honest: false, ..w.spend(n, i, payment) };
            let digits = s[i].p.output(0);
            set_digits(OUT[0], &mut s[i].f[digits..]);
        }
        post_all(&mut w, n, &mut s, OWN, HONEST)
    });
    attack("a false constraint, moved into the table sum and W", Some(Check::SigmaW), &[COMPRESSED], &|off, n| {
        excess(off, n, HONEST, &|batch, _| batch.lie.slot_sum = true)
    });
    attack(
        "words that are codewords on three quarters of the domain",
        Some(Check::SigmaColumns),
        &[COMPRESSED],
        &|off, n| {
            let (mut w, notes) = world(false, off);
            w.ledger.allowed[n].spoiled = true;
            let mut s = spends(&mut w, n, &notes);
            post_all(&mut w, n, &mut s, OWN, HONEST)
        },
    );
    for l in [0, 2 * MESSAGES - 1] {
        attack(&format!("out-of-domain answer {l} false"), Some(Check::SigmaAnswers), &[COMPRESSED], &|off, n| {
            let (mut w, notes) = world(false, off);
            let mut s = spends(&mut w, n, &notes);
            post_all(&mut w, n, &mut s, OWN, &|stage, _, _, answers| {
                if stage == Stage::Answered && answers.len() == l / 2 * 2 + 2 {
                    answers[l] += ONE;
                }
            })
        });
    }
    let (mut w, notes) = world(false, None);
    let (_, mut batch, releases) = released(&mut w, COMPRESSED, &notes);
    for (b, keep) in [(0, false), (1, false), (0, true), (1, true)] {
        batch.lie.pair = Some((b, keep));
        let result = w.ledger.verify(&batch.post(COMPRESSED, Posting::Compressed, &releases).bytes);
        let (name, reason) = match keep {
            true => ("changed within its evaluation claim", "Sigma: column claim"),
            false => ("changed", "Sigma: evaluation claim"),
        };
        refused(&format!("array {b} of the pair {name}"), result, reason);
    }
    batch.lie.pair = None;
    // What the aggregator sends enters the next challenge, also where a check would come first.
    let (posted, p) = (batch.post(COMPRESSED, Posting::Compressed, &releases), &batch.p);
    let round = posted.bytes.len() - posted.table + 8 + 16;
    let at_w = round + 40 * p.top_bits;
    let values = at_w + 16 + 8 + (16 * (p.degree + 1) + 8) * p.log_slots;
    let forms = Relation::new(p, &batch.session.ch).forms.len() + 2 * MESSAGES;
    let rows: usize = p.widths().iter().map(|w| w.div_ceil(1 << p.log_pack)).sum();
    let pair = values + 16 * forms + 8 + 40 * p.log_pack + 16 * rows;
    let places =
        [("a round", round, None), ("W", at_w, None), ("the values of the forms", values, Some(Check::SigmaSlots))];
    let last = [
        ("the values of the rows", pair - 16, Some(Check::SigmaRows)),
        ("the pair", pair, Some(Check::SigmaEvaluation)),
    ];
    for (name, at, off) in places.into_iter().chain(last) {
        let (mut ledger, mut changed) = (w.ledger.clone(), posted.bytes.clone());
        ledger.allowed[COMPRESSED].off = off;
        changed[at] ^= 1;
        refused(
            &format!("a change to {name} in Sigma, with {off:?} off"),
            ledger.verify(&changed),
            "challenge not valid",
        );
    }
    let first_counter = |set: [usize; 2]| {
        let posted = batch.post(COMPRESSED, Posting::Compressed, &set.map(|i| releases[i].clone()));
        Reader::new(&posted.bytes[posted.bytes.len() - posted.table..]).int(8).unwrap()
    };
    let (a, b) = (first_counter([0, 1]), first_counter([0, 2]));
    println!("{} the weights of the slots follow the set of slots: counters {a} and {b}", verdict(a != b));
}

/// Sessions that skip the grinding, and challenges outside the allowed set.
fn grinding_attacks() {
    let types = [Type::Rho, Type::Lambda, Type::Zeta, Type::Positions, Type::Delta, Type::Sigma, Type::Queries];
    for (i, ty) in types.into_iter().enumerate() {
        let numbers = if i < 5 { BOTH } else { &[COMPRESSED] };
        attack("a session without grinding", Some(Check::Zeros(ty)), numbers, &|off, n| {
            let (mut w, notes) = world(false, Some(Check::Zeros(ty)));
            let (_, batch, releases) = released(&mut w, n, &notes);
            w.ledger.allowed[n].off = off;
            w.post(&batch.post(n, form(n), &releases).bytes).map(|_| ())
        });
    }
    let (mut w, notes) = world(false, None);
    let (s, batch, _) = released(&mut w, CLEAR, &notes);
    let (p, ch) = (&batch.p, &batch.session.ch);
    let lazy = Params { z_lambda: 0, ..p.clone() };
    let valid = |o: usize, c: u64| {
        batch.session.transcript.clone().after(&lazy, o, &mut ch.clone(), &mut Reader::new(bytes(&[c, 0])))
    };
    let passing: Vec<usize> = (0..=FOLDS).map(|o| (0..256).filter(|&c| valid(o, c).is_ok()).count()).collect();
    let few = passing.iter().zip([p.z_rho0].iter().chain(&p.z_fold)).all(|(n, z)| *n < 512 >> z);
    println!("{} valid counters among 256 for rho_0 to rho_3: {passing:?}", verdict(few));
    let delta = |mut a: Answer| unpack_delta(bytes(&a.words::<3>()));
    let ed = s[0].linked.as_ref().unwrap().ed;
    let counter = grind(Type::Delta, p.class(), &ed, p.z_delta, |a| copath(&delta(a)).len() > COPATH);
    let long = delta(challenge(Type::Delta, p.class(), &ed, counter, p.z_delta).unwrap());
    let link = Link { counter: counter as u32, ..s[0].link.clone() };
    refused("a Delta with zero bits and a long co-path", link.challenge(p, ch, 0, &s[0].sd), "Delta not valid");
    let opening = s[0].trees[0].2.open(&long);
    refused("a tree opened there", SeedTree::read_opening(&mut Reader::new(&opening), &long), "co-path too long");
}

/// The rules of the ledger, and fields out of range.
fn ledger_rules() {
    let (mut w, notes) = world(false, None);
    let (s, batch, releases) = released(&mut w, CLEAR, &notes);
    let posting = batch.post(CLEAR, Posting::Clear, &releases).bytes;
    let with = |at: usize, new: &[u8]| {
        let mut b = posting.clone();
        b[at..at + new.len()].copy_from_slice(new);
        b
    };
    // header, Delta, link, and in the release the flags, sigma, the exit and one tree
    let (link, release) = (39 + DELTA_BYTES, 39 + DELTA_BYTES + 164);
    let place = release + 40 + 32 * (1 + copath(&s[0].linked.as_ref().unwrap().delta).len() + LANES);
    refused("a clear session posted in compressed form", w.ledger.verify(&with(1, &[2])), "form");
    refused("a compressed session posted in clear form", w.ledger.verify(&with(0, &[COMPRESSED as u8])), "form");
    refused("no slot", w.ledger.verify(&with(38, &[0])), "set of slots");
    refused("p as a field element", w.ledger.verify(&with(link + 36, bytes(&[P]))), "not canonical");
    refused("a message of 33 bytes", w.ledger.verify(&with(release, &[66])), "out of range");
    refused("label 8", w.ledger.verify(&with(place, &[posting[place] & 0xf0 | 8])), "out of range");
    let lone = batch.post(CLEAR, Posting::Hinted, &releases[..1]);
    for input in 0..2 {
        let mut changed = lone.bytes.clone();
        changed[lone.bytes.len() - lone.table + input * lone.table / 2] ^= 1;
        refused(&format!("a change to the hint of input {input}"), w.ledger.verify(&changed), "false table");
    }
    w.empty_blocks(1);
    let moved = w.ledger.verify(&with(2, &[2])).err();
    println!("{} a posting moved to a later prefix with the same rows: {moved:?}", verdict(moved.is_some()));
    w.empty_blocks(WINDOW - 2);
    println!("{} accepted in the last block of the window", verdict(w.ledger.verify(&posting).is_ok()));

    let (mut w, notes) = world(false, None);
    let (_, batch, releases) = released(&mut w, CLEAR, &notes);
    refused("a mint of 2^52", w.ledger.mint(&[([ONE; 3], 1 << 52)]), "out of range");
    let room = w.ledger.sketch.room();
    add_rows(&mut w, &vec![[ZERO; 6]; room - 7]);
    refused(
        "eight rows for seven places",
        w.ledger.verify(&batch.post(CLEAR, Posting::Clear, &releases).bytes),
        "table full",
    );
    refused("the same by a mint", w.ledger.mint(&[([ONE; 3], 1); 8]), "out of range");

    let (mut w, notes) = world(false, None);
    let large = (1 << 52) - 1;
    for (family, note) in notes[0] {
        let row = row_on(&w.invoice(0, (family, note)).alpha, large, &w.coins.triple());
        w.wallets[0].families[family].notes[note].credit = Some((add_rows(&mut w, &[row]), large));
    }
    let mut s = spends(&mut w, CLEAR, &notes);
    s[0] = cheat(&mut w, CLEAR, notes[0], [large - 1, 0], 1 << 52);
    refused("a covered exit of 2^52", post_all(&mut w, CLEAR, &mut s, OWN, HONEST), "out of range");
}

/// What a wallet and an honest aggregator refuse.
fn wallet_rules() {
    let (mut w, notes) = world(false, None);
    let (invoice, chi) = (w.invoice(0, notes[0][0]), w.coins.triple());
    let (row, mut off_line) = (row_on(&invoice.alpha, 5000, &chi), row_on(&invoice.alpha, 5000, &chi));
    off_line[5] += ONE;
    let tagged = |row: Row| (row, tag(&invoice.credit_key, &row));
    let offers = [(row, [0; 2]), tagged(off_line), tagged(row_on(&invoice.alpha, 1 << 52, &chi)), tagged(row)];
    let note = &w.wallets[0].families[notes[0][0].0].notes[notes[0][0].1];
    let credited = offers.map(|(row, tag)| note.clone().offer(0, &row, &Side { tag, nonce: NO_DIGEST }));
    let good = verdict(credited == [false, false, false, true]);
    println!("{good} credited without the tag, off the line, at 2^52 and with all in order: {credited:?}");

    let fresh = spends(&mut w, CLEAR, &notes);
    let batch = w.run(&mut fresh.clone(), &|_, _, ch, _| ch.zeta = ZERO);
    println!(
        "{} no wires are shown at zeta = 0",
        verdict(batch.messages.iter().all(|m| m[F_BAR].iter().all(|x| *x == ZERO)))
    );
    let more: Adversary = &|stage, _, ch, _| ch.positions.extend((stage == Stage::Before(MESSAGES)).then_some(0));
    let outside: Adversary = &|_, s, ch, _| ch.positions.iter_mut().take(1).for_each(|x| *x = s[0].p.positions);
    let shown = [more, outside].map(|a| w.run(&mut fresh.clone(), a).columns.iter().any(|c| c.is_some()));
    println!("{} columns shown at t + 1 positions, or outside the set: {shown:?}", verdict(shown == [false; 2]));
    let cancelling: Adversary = &|stage, _, _, folded| {
        if stage == Stage::Folded {
            (folded[3], folded[4]) = (folded[3] + ONE, folded[4] - ONE);
        }
    };
    let mut s = fresh.clone();
    w.run(&mut s, cancelling);
    println!(
        "{} no wallet sends Pi for two false entries of F_J with a true sum",
        verdict(s.iter().all(|x| x.sent[PI].is_empty()))
    );
    let mut s = fresh.clone();
    let digit = s[0].p.output(0);
    s[0].f[digit] += ONE;
    w.run(&mut s, HONEST);
    println!("{} nor for a payment that does not balance", verdict(s[0].sent[PI].is_empty()));

    let mut s = fresh.clone();
    let mut batch = w.run(&mut s, HONEST);
    let (p, ch) = (batch.p.clone(), batch.session.ch.clone());
    let longer = [&batch.folded[..], &[ONE]].concat();
    println!(
        "{} a longer F_J is refused",
        verdict(!w.sketch.accepts(&w.sketch.fold(&p, &ch, batch.prefix.rows), &[], &longer))
    );
    let (part, height) = (batch.part(&[0], true), batch.prefix.height);
    refused("a longer session part in step 8", s[0].check(&PAYEE, &[&part[..], &[0]].concat(), height), "too long");
    println!("{} a release at half of the window", verdict(s[0].check(&PAYEE, &part, height + WINDOW / 2).is_ok()));
    let release = w.release(&batch, &mut s[0], 0).unwrap();
    batch.links[0].as_mut().unwrap().0.y[1] += ONE;
    refused("the aggregator, on a release that gives another Y", batch.accepts(0, &release), "release does not match");
    batch.columns[1].as_mut().unwrap()[0].1[1] ^= 1;
    refused("the aggregator, on a false salt", batch.admits(1), "columns do not match the leaves");
    for o in 0..2 {
        let mut again = spends(&mut w, CLEAR, &notes);
        let mut payment = w.payment(notes[0], OUT, 10);
        payment.outputs[o].0 = s[0].payment.outputs[0].0.clone();
        again[0] = w.spend(CLEAR, 0, payment);
        let result = post_all(&mut w, CLEAR, &mut again, OWN, HONEST);
        refused(&format!("an invoice paid again by output {o} of a later release"), result, "invoice already paid");
    }
    let mut twice = spends(&mut w, CLEAR, &notes);
    let payment = w.payment([notes[0][0]; 2], [FUNDS[0]; 2], 0);
    twice[0] = w.spend(CLEAR, 0, payment);
    refused(
        "a release with one note as both inputs",
        post_all(&mut w, CLEAR, &mut twice, OWN, HONEST),
        "one note twice",
    );
}

/// Changes base in each listed way. Every change must change what digest returns.
fn binds<T: Clone, D: PartialEq>(name: &str, base: &T, digest: &dyn Fn(&T) -> D, changes: &[&dyn Fn(&mut T)]) {
    let differs = |change: &&dyn Fn(&mut T)| {
        let mut other = base.clone();
        change(&mut other);
        digest(&other) != digest(base)
    };
    println!("{} {name} changes with each of {} changes", verdict(changes.iter().all(differs)), changes.len());
}

/// The inputs of the hashes of Sections C, F.1 and H.
fn hash_inputs() {
    let (mut w, notes) = world(true, None);
    let mut s = spends(&mut w, EITHER, &notes);
    let batch = w.run(&mut s, HONEST);
    let (p, ch, s) = (&batch.p, &batch.session.ch, &s[0]);
    let start = |x: &(Params, Prefix, [Digest; 3])| Transcript::start(&x.0, &x.1, &x.2[0], &x.2[1], &x.2[2]).state;
    binds(
        "st_1",
        &(p.clone(), batch.prefix, [NO_DIGEST; 3]),
        &start,
        &[
            &|x| x.1.height += 1,
            &|x| x.1.rows += 1,
            &|x| x.1.root[3] ^= 1,
            &|x| x.2[0][3] ^= 1,
            &|x| x.2[1][3] ^= 1,
            &|x| x.2[2][3] ^= 1,
            &|x| x.0.seeded = false,
            &|x| x.0.session = Session::Clear,
            &|x| x.0.folds.swap(0, 1),
            &|x| x.0.wires += 1,
            &|x| x.0.multiplier += 1,
            &|x| x.0.shown += 1,
            &|x| x.0.positions += 1,
            &|x| x.0.queries += 1,
            &|x| x.0.z_rho0 += 1,
            &|x| x.0.z_delta += 1,
            &|x| x.0.z_fold[2] += 1,
            &|x| x.0.z_lambda += 1,
            &|x| x.0.z_zeta += 1,
            &|x| x.0.z_x += 1,
            &|x| x.0.z_sigma += 1,
            &|x| x.0.z_q += 1,
        ],
    );
    let lazy = Params { z_fold: [0; FOLDS], z_lambda: 0, ..p.clone() };
    let lambda = |counters: &[u64; 2]| {
        let mut ch = ch.clone();
        batch.session.transcript.clone().after(&lazy, FOLDS, &mut ch, &mut Reader::new(bytes(counters))).unwrap();
        ch.lambda
    };
    binds("lambda, given the counters of rho_J and its own,", &[0, 0], &lambda, &[&|c| c[0] = 1, &|c| c[1] = 1]);
    binds(
        "sd",
        &s.statement,
        &|x| x.digest(),
        &[
            &|x| x.sigma[3] ^= 1,
            &|x| x.inputs[0].0[3] ^= 1,
            &|x| x.inputs[1].0[3] ^= 1,
            &|x| x.inputs[0].1 ^= 1,
            &|x| x.inputs[1].1 ^= 1,
            &|x| x.inputs[0].2[2] += ONE,
            &|x| x.inputs[1].2[2] += ONE,
            &|x| x.inputs.swap(0, 1),
            &|x| x.exit += 1,
            &|x| x.memo.push(0),
        ],
    );
    binds(
        "ed",
        &(s.link.clone(), ch.clone(), 0, s.sd),
        &|x| x.0.ed(p, &x.1, x.2, &x.3),
        &[
            &|x| x.1.st2[3] ^= 1,
            &|x| x.2 += 1,
            &|x| x.3[3] ^= 1,
            &|x| x.1.chi[2] += ONE,
            &|x| x.1.rho0[5] += ONE,
            &|x| x.0.r[3] ^= 1,
            &|x| x.0.z[1][2] += ONE,
            &|x| x.0.side[1].tag[1] ^= 1,
            &|x| x.0.side[1].nonce[3] ^= 1,
        ],
    );
    binds(
        "the digest of step 3",
        &(s.link.clone(), s.linked.clone().unwrap()),
        &|x| x.0.digest(p, &x.1),
        &[
            &|x| x.1.ed[3] ^= 1,
            &|x| x.0.counter += 1,
            &|x| x.1.delta[LANES - 1] ^= 1,
            &|x| x.1.theta += ONE,
            &|x| x.0.y[0] += ONE,
            &|x| x.0.y[1] += ONE,
        ],
    );
    binds(
        "a leaf",
        &(s.sd, 0, ([0; 5], [0; 2])),
        &|x| leaves(&x.0, 1, |_| (x.1, x.2)),
        &[
            &|x| x.0[3] ^= 1,
            &|x| x.1 += 1,
            &|x| x.2.0[0] += 1,
            &|x| x.2.0[1] += 1,
            &|x| x.2.0[2] += 1,
            &|x| x.2.0[3] += 1,
            &|x| x.2.0[4] += 1,
            &|x| x.2.1[0] += 1,
            &|x| x.2.1[1] += 1,
        ],
    );
    for o in 0..MESSAGES {
        let last = p.widths()[o] - 1;
        binds(
            &format!("the digest of message {o}"),
            &s.sent[o],
            &|m| message_digest(o, m),
            &[&|m| m[0] += ONE, &|m| m[last] += ONE],
        );
    }
    let tree = &s.trees[0].2;
    binds("hc", tree, &|t| t.hc(), &[&|t| t.iv[3] ^= 1, &|t| *t = SeedTree::from_root(t.iv, NO_DIGEST)]);
    binds("a stream", &0, &|label| tree.sums(*label), &[&|label| *label += 1]);
    let copy = |x: &(Digest, u8, [L; LANES])| copy_digest(&x.0, x.1, &x.2);
    binds("l", &(NO_DIGEST, 0, [ZERO; LANES]), &copy, &[&|x| x.0[3] ^= 1, &|x| x.1 += 1, &|x| x.2[LANES - 1] += ONE]);
    let signed = |x: &[Digest; 2]| x_of(&nullifier(x[0], Some(x[1])));
    binds("X(h) of a signed note", &[NO_DIGEST; 2], &signed, &[&|x| x[0][3] ^= 1, &|x| x[1][3] ^= 1]);
    binds(
        "a tag",
        &(NO_DIGEST, [ZERO; 6]),
        &|x| tag(&x.0, &x.1),
        &[&|x| x.0[3] ^= 1, &|x| x.1[2] += ONE, &|x| x.1[5] += ONE],
    );
    binds(
        "the digest of a row",
        &[ZERO; 6],
        &|x| row_digests(&[*x]),
        &[&|x| x[0] += ONE, &|x| x[1] += Y, &|x| x[2] += ONE, &|x| x[5] += Y],
    );
    let mint = |x: &([L; 3], u64)| w.ledger.clone().mint(&[*x]).unwrap()[0][0];
    binds(
        "the challenge of a mint",
        &([ZERO; 3], 0),
        &mint,
        &[&|x| x.0[0] += ONE, &|x| x.0[1] += Y, &|x| x.0[2] += Y, &|x| x.1 += 1],
    );
    binds(
        "a node",
        &(Name::Note, 1),
        &|x| x.0.node(x.1, &NO_DIGEST, &NO_DIGEST),
        &[&|x| x.0 = Name::Rows, &|x| x.1 += 1],
    );
    let under = |x: &Name| x.node(1, &NO_DIGEST, &NO_DIGEST);
    binds("a node over messages", &Name::Messages(0), &under, &[&|x| *x = Name::Messages(1), &|x| *x = Name::Sigma(0)]);
}

/// Proposition 4(a): a wallet that is rolled back opens a tree twice, and anyone finds the row.
fn second_opening() {
    let (mut w, notes) = world(false, None);
    let mut shown = vec![];
    for _ in 0..2 {
        w.wallets[0].families[0].opened = 0;
        let mut s = spends(&mut w, CLEAR, &notes);
        let batch = w.run(&mut s, HONEST);
        shown.push((s[0].linked.clone().unwrap().delta, w.release(&batch, &mut s[0], 0).unwrap()));
    }
    // From each release: the opened tree, and the label and corrections of the first input.
    let read = |(delta, release): &(Delta, Vec<u8>)| {
        let mut r = Reader::new(&release[40..]);
        let tree = SeedTree::read_opening(&mut r, delta).unwrap();
        let (label, c) = (r.int(1).unwrap() as u8 & 15, r.exts(LANES).unwrap());
        (
            tree.q(delta, label, &c),
            Opened::read(&w.ledger.allowed[0], &mut Reader::new(release), *delta).unwrap().statement,
        )
    };
    let ((q, statement), (q2, _), d, d2) = (read(&shown[0]), read(&shown[1]), shown[0].0, shown[1].0);
    let lanes: Vec<usize> = (0..LANES).filter(|&j| d[j] != d2[j]).take(3).collect();
    let code = |j: usize| (q[j] - q2[j]) * inv(sub(d[j] as u64, d2[j] as u64));
    let mut mu = [ZERO; 3];
    for &j in &lanes {
        let others: Vec<u64> = lanes.iter().filter(|&&i| i != j).map(|&i| i as u64 + 1).collect();
        let scale = code(j) * inv(mul(sub(j as u64 + 1, others[0]), sub(j as u64 + 1, others[1])));
        mu[0] += scale * mul(others[0], others[1]);
        mu[1] -= scale * (others[0] + others[1]);
        mu[2] += scale;
    }
    let alpha = mu[0] + statement.inputs[0].2[0];
    let value = |i: usize| (w.table.row(i, i + 1)[3] - alpha) * w.table.row(i, i + 1)[0].inv();
    let found: Vec<_> =
        (0..w.table.len()).map(|i| (i, value(i))).filter(|(_, v)| v.1 == 0).map(|(i, v)| (i, v.0)).collect();
    let shown = verdict(found == [*credit(&mut w, &notes, 0)]);
    println!("{shown} two openings of one tree give the row and its value: {found:?}");
}

fn matrix_rank(mut m: Vec<Vec<u64>>) -> usize {
    let mut rank = 0;
    for c in 0..m[0].len() {
        if let Some(i) = (rank..m.len()).find(|&i| m[i][c] != 0) {
            m.swap(rank, i);
            let (above, below) = m.split_at_mut(rank + 1);
            let (pivot, inverse) = (&above[rank], inv(above[rank][c]));
            below.par_iter_mut().filter(|x| x[c] != 0).for_each(|x| {
                let t = mul(x[c], inverse);
                (c..x.len()).for_each(|j| x[j] = sub(x[j], mul(t, pivot[j])));
            });
            rank += 1;
        }
    }
    rank
}

/// With f-bar and all challenges fixed, the view of a session is affine in the wallet's other
/// randomness. It must fill the space that the checks leave, and that space must hold the view of
/// another witness. This tests the bijection of Theorem 6, with t + 1 columns shown.
fn rank() {
    let (mut w, notes) = world(false, None);
    let fresh = spends(&mut w, CLEAR, &notes);
    let mut s = fresh.clone();
    let batch = w.run(&mut s, HONEST);
    let (p, ch, f_bar) = (&batch.p, &batch.session.ch, w.coins.exts(batch.p.wires));
    let positions = [&ch.positions[..], &[ch.positions[0] ^ 1]].concat();
    let (linked, link, inverse) = (s[0].linked.clone().unwrap(), s[0].link.clone(), ch.zeta.inv());
    let linked_state = |base: &Spend| {
        let mut x = base.clone();
        x.test_degrees(ch);
        x.link(ch, 0);
        x
    };
    let bases = [linked_state(&fresh[0]), linked_state(&fresh[1])];
    let view = |base: usize, f: &[L], f0: &[u64], y: [L; 2]| {
        let mut x = Spend { f: f.to_vec(), f0: f0.to_vec(), ..fresh[base].clone() };
        x.f_prime = f_bar.iter().zip(f).map(|(u, f)| (*u - *f) * inverse).collect();
        let mut seen: Vec<u64> = x.test_degrees(ch).unwrap().iter().map(|c| c.0).collect();
        let mut x = Spend { f: x.f, f0: x.f0, f_prime: x.f_prime, linked: Some(linked.clone()), ..bases[base].clone() };
        for o in 0..2 {
            let value = horner(&f[p.output(o)..][..DIGITS], fp(16));
            x.link.z[o] = std::array::from_fn(|c| f[p.output(o) + DIGITS + c] + ch.chi[c] * value);
        }
        x.link.y = y;
        let mut sent = [&y[..], x.link.z.as_flattened()].concat();
        (0..FOLDS).for_each(|l| sent.extend(x.fold(ch, l, &w.table).unwrap()));
        sent.extend(x.combine(ch, &batch.folded, &w.sketch).expect("a true witness"));
        seen.extend(sent.iter().flat_map(|c| [c.0, c.1]));
        seen.extend(x.columns(&positions).iter().flat_map(|c| c.0));
        seen
    };
    let (a, b) = (&fresh[0], &fresh[1]);
    let origin = view(0, &a.f, &a.f0, link.y);
    let from_origin = |v: Vec<u64>| v.iter().zip(&origin).map(|(x, o)| sub(*x, *o)).collect::<Vec<u64>>();

    // Another witness with other rows and values, and the same released data.
    let mut other = b.f.clone();
    for i in 0..2 {
        let wires = p.input(i);
        (0..3).for_each(|c| other[wires.mu + c] += b.statement.inputs[i].2[c] - a.statement.inputs[i].2[c]);
        let (old, new) = (encode(&a.f[wires.mu..]), encode(&other[wires.mu..]));
        (0..LANES).for_each(|j| other[wires.v + j] = a.f[wires.v + j] + (old[j] - new[j]) * linked.delta[j] as u64);
        other[wires.mask] = a.f[wires.mask];
        let out = p.output(i);
        set_digits([OUT[0] + 500, OUT[1] - 500][i], &mut other[out..]);
        (0..3).for_each(|c| other[out + DIGITS + c] = a.f[out + DIGITS + c] + ch.chi[c] * [P - 500, 500][i]);
    }
    let mut masked = other.clone();
    masked[p.input(0).mask] += fp(3);
    masked[p.output(0) + DIGITS] += fp(4);
    let released = from_origin(view(1, &other, &b.f0, link.y));
    let unreleased = from_origin(view(1, &masked, &b.f0, [link.y[0] + fp(3), link.y[1]]));

    // Directions: f_0, the zone, omega, the pads, and last the masks that a release shows.
    let mut wires: Vec<usize> = (0..=p.shown).chain(p.omega()..p.wires).collect();
    (0..2).for_each(|i| wires.extend(p.input(i).pads[0]..p.input(i + 1).v));
    let (hidden, first) = (wires.len(), a.f0.len());
    (0..2).for_each(|i| wires.extend([p.input(i).mask].into_iter().chain(p.output(i) + DIGITS..p.output(i + 1))));
    let direction = |j: usize| {
        let (mut f, mut f0, mut y) = (a.f.clone(), a.f0.clone(), link.y);
        if j < first {
            f0[j] = add(f0[j], 1);
        } else {
            let (wire, unit) = (wires[(j - first) / 2], [ONE, Y][(j - first) % 2]);
            f[wire] += unit;
            (0..2).filter(|&i| wire == p.input(i).mask).for_each(|i| y[i] += unit);
        }
        from_origin(view(0, &f, &f0, y))
    };
    let directions: Vec<Vec<u64>> = (0..first + 2 * wires.len()).into_par_iter().map(direction).collect();
    let show = |what: &str, m: Vec<Vec<u64>>, witness: &Vec<u64>, full: usize, hides: bool| {
        let (alone, with) = (matrix_rank(m.clone()), matrix_rank([m, vec![witness.clone()]].concat()));
        let good = verdict(if hides { alone == full && with == full } else { with > alone });
        println!("{good} rank {what}: {alone}, with the other witness {with}, free dimensions {full}");
    };
    let full = origin.len() - 2 - 3 * positions.len();
    let after = &directions[..first + 2 * hidden];
    show("before the release", directions.clone(), &unreleased, full, true);
    show("after the release", after.to_vec(), &released, full - 16, true);
    let zone = 2 * (p.shown + 1);
    let without =
        [("a wire of the zone", 0), ("a mask omega", zone + 6), ("a pad", zone + 40)].map(|(s, j)| (s, first + j));
    for (what, j) in without.into_iter().chain([("the top of f_0", first - 2)]) {
        let m = [&after[..j], &after[j + 2..]].concat();
        show(&format!("without {what}, which must leak"), m, &released, full - 16, false);
    }
}
