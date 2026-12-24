//! Robust Frazil under repeated bytes (new processes on the store and the 64 bytes of a holder, with real batches) and
//! under read shares. A cheater runs honest code here, and the play reads its store.
#[path = "../../../frazil-robust/tests/common/mod.rs"]
mod common;
mod robust_rig;

use attacks_frazil::{each, forges, outcome, quotient, solve};
use common::World;
use common::play::{Play, values};
use frazil_robust::batch::{self, Layout, Opening};
use frazil_robust::items::{Name, Source};
use frazil_robust::letter::{JOIN, PLACES, QUESTION, SALT, STEP};
use frazil_robust::{Abort, Order, Party, draw};
use harness::seed::fixed;
use mldsa::{Poly, ring};
use robust_rig::{gain, lanes, made, recorded, started};
use seed_engine::firm::fit::{At, read};
use seed_engine::firm::{Data, tally::Birth};
use seed_engine::hash::{Digest, digest};
use seed_engine::name::Request;
use seed_engine::program::{Ring, members};
use seed_engine::relay::Relay;
use seed_engine::{Set, fq, large, wire};

fn signs(w: &World, s: &[u32]) -> bool {
    forges(w.parties[0].group().pk(), w.parties[0].group().t(), s)
}

fn poly(c: &[i64]) -> Poly {
    core::array::from_fn(|i| ring::reduce_signed(c[i]))
}

/// A signer starts again, takes the letters of the batch and the list that has passed, a false coin and the old number.
/// The accept key that has shown then calls for its bare points.
fn resumed(
    mut x: Party,
    letters: &[Vec<u8>],
    w: &World,
    (first, false_coin): (&Play, &Play),
    rank: usize,
) -> Result<Vec<u8>, Abort> {
    letters.iter().try_for_each(|y| x.take(None, y).map(drop))?;
    let mut y = Play::new(w, first.signers, &first.message, first.coin, &first.positions);
    x.take(y.approval(w), &y.out)?;
    y.step(w, 1, &false_coin.shown);
    x.take(None, &y.out)?;
    y.step(w, 0, &false_coin.reply);
    x.take(None, &y.out)?;
    x.take(None, &first.show(PLACES, 0, rank, &[]))
}

fn bare_points(&f: &usize) -> Vec<String> {
    let mut w = made(f);
    let (signers, cheaters) = (w.p.arc(0, w.p.t), w.p.arc(f + 1, f));
    let letters = recorded(&mut w, |_, _, _| {});
    let [attempts, kits, coins] = [0, 1, 2].map(|kind| w.coordinator.take(kind));
    let one = |i: usize| {
        let mut x = Play::new(&w, signers, b"approved", coins[i], &[(attempts[i], kits[i])]);
        x.round(&mut w).and_then(|_| x.go(&mut w, 1)).ok()?;
        let number = x.reply.clone();
        x.go(&mut w, 0).ok().and(x.passed()).map(|_| (x, number))
    };
    let (first, number) = (0..coins.len()).find_map(one).unwrap();
    let try_coin = |k| {
        let mut y = Play::new(&w, signers, &first.message, first.coin, &first.positions);
        y.step(&w, 1, &fixed::<64>("false coin", k));
        y.reply = number.clone();
        y.picks[0].is_some().then_some(y)
    };
    let other = (0..).find_map(try_coin).unwrap();
    let (c, d) = (poly(first.c(0)), poly(other.c(0)));
    let old: Vec<_> =
        (0..=f).map(|j| w.parties[j].take(None, &first.show(PLACES, 0, j, &[])).unwrap()).collect();
    let mut again = |j: usize, bytes| {
        let x = started(&mut w, j, bytes);
        resumed(x, &letters[j], &w, (&first, &other), j)
    };
    let (new, refused): (Vec<_>, _) = ((0..=f).map(|j| again(j, 0).unwrap()).collect(), again(0, 1));
    // Place i of the difference is coefficient i of (d - c) times the points of holder 0 in the lane of i.
    let mut beside = |cheaters| {
        let (parts, gap): (_, Vec<_>) =
            (lanes(&mut w, 0, cheaters), (0..256).map(|i| other.c(0)[i] - first.c(0)[i]).collect());
        let known =
            draw::response(&parts.iter().map(|x| x.1.clone()).collect::<Vec<_>>(), other.c(0), &[0; 1280]);
        let less =
            draw::response(&parts.iter().map(|x| x.1.clone()).collect::<Vec<_>>(), first.c(0), &[0; 1280]);
        let [a, b] = [&new[0], &old[0]].map(|x| wire::take_residues(x, 1280).unwrap());
        let row = |i: usize| {
            let factor = |k| if i % 256 >= k { gap[i % 256 - k] } else { -gap[256 + i % 256 - k] };
            let left = (0..256)
                .map(|k| ring::mul(parts[i % parts.len()].0, ring::reduce_signed(factor(k))))
                .collect();
            (left, ring::sub(ring::sub(a[i], b[i]), ring::sub(known[i], less[i])))
        };
        let part = |l: usize| {
            let (m, b) = (256 * l..256 * (l + 1)).map(row).unzip();
            solve(m, b).unwrap_or_default()
        };
        let s: Vec<_> = (0..5).flat_map(part).collect();
        gain(signs(&w, &s))
    };
    let ends = [beside(cheaters), beside(cheaters & (cheaters - 1))];
    let alone = |count: usize| {
        let [a, b] = [&new, &old].map(|x| values(&w, (1 << count) - 1, &x[..count]));
        gain(quotient(&a, &b, &d, &c).is_some_and(|s| signs(&w, &s)))
    };
    vec![
        format!(
            "{} of {}, one release, then one resumption and one more approval at each signer whose bytes repeat",
            w.p.t, w.p.n
        ),
        format!("  one such signer beside f cheaters: {}; beside f - 1: {}", ends[0], ends[1]),
        format!("  f + 1 such signers and no cheater: {}; f of them: {}", alone(f + 1), alone(f)),
        format!("  a start on new bytes refuses the old letters: {:?}", refused.err().unwrap()),
    ]
}

/// A new process takes the approval of the released message again. A copy from after List needs none.
#[test]
fn repeated_bytes_show_bare_points_twice() {
    outcome("robust-bare-points", &each(&[1, 2], bare_points).concat());
}

/// A batch of 36 attempts that all hold, with what the coordinator keeps of it.
struct Held {
    w: World,
    letters: Vec<Vec<Vec<u8>>>,
    /// The number of the letter with the last list of the tally.
    lock: usize,
    source: Source,
    layout: Layout,
    kits: Vec<Name>,
}

impl Held {
    fn new(f: usize) -> Held {
        let (mut w, mut from, mut lengths) = (made(f), None, Vec::new());
        w.size = 36;
        let letters = recorded(&mut w, |j, x, sent| {
            from = from.take().or(x.ahead().filter(|_| j == 3 * f).map(|a| a.source.clone()));
            lengths.extend((j == 0).then_some(sent.len()));
        });
        // The answer at the lock has a preimage and a root.
        let (lock, source) = (lengths.iter().position(|n| *n == 96).unwrap(), from.unwrap());
        let layout = Layout::new(&w.p, &w.parties[0].inside().0.keys.terms, &source).unwrap().0;
        let kits = w.coordinator.take(1);
        Held { w, letters, lock, source, layout, kits }
    }

    /// Holder j starts again, takes the old letters and then a false list, and opens the batch. Its claims show its
    /// points of the scaled masks. It answers 32 questions, so each 32 kits take one resumption.
    fn claims(&mut self, j: usize, bytes: u64, false_list: bool) -> Result<Vec<Vec<u64>>, Abort> {
        let (mut out, mut last) = (Vec::new(), self.letters[j][self.lock].clone());
        *last.last_mut().unwrap() ^= false_list as u8;
        for kits in self.kits.chunks(32) {
            let mut x = started(&mut self.w, j, bytes);
            self.letters[j][..self.lock].iter().chain([&last]).try_for_each(|y| x.take(None, y).map(drop))?;
            for kit in kits {
                let (l, m) =
                    (&self.layout.kits[self.source.slot(kit.index)], x.inside().0.keys.terms.small().m);
                let ask = [
                    3,
                    l.covered.number(),
                    kit.index / self.source.slots,
                    0,
                    l.circle.len() + l.low.len() + 1,
                ];
                let sent = x.take(
                    None,
                    &[&[QUESTION, 2, 1], ask.map(|n| (n as u32).to_le_bytes()).as_flattened()].concat(),
                )?;
                let own = sent[sent.len() - 3 * m..]
                    .chunks(3)
                    .map(|b| u32::from_le_bytes([b[0], b[1], b[2], 0]) as u64);
                out.push(own.collect());
            }
        }
        Ok(out)
    }

    /// The same points of a cheater, from its seeds.
    fn own(&mut self, c: usize) -> Vec<Vec<u64>> {
        let (all, keys): (Vec<_>, _) =
            (self.kits.iter().map(|x| x.index).collect(), &self.w.parties[c].inside().0.keys);
        let drawn = draw::items(keys, &self.w.p, (&self.source.rid, self.source.slots), &[], &all).1;
        let one = |x: &draw::OfKit| {
            x.scaled[..keys.terms.small().m].iter().map(|y| *y as u64 % (1 << 22)).collect()
        };
        drawn.iter().map(one).collect()
    }

    /// The judge reads each mask from all stores, and counts the readings within 8 of the 2^22 steps of the circle.
    fn near(&mut self, from: Set, points: &[Vec<Vec<u64>>]) -> String {
        let (w, mut count) = (&mut self.w, 0);
        for (i, kit) in self.kits.iter().enumerate() {
            let (terms, these): (_, Vec<_>) = (
                w.parties[0].inside().0.keys.terms,
                points.iter().map(|x| Data::Wide(x[i].clone())).collect(),
            );
            let scaled =
                read(&terms, Ring::Z(22), 1, from, &these, At::Slot(self.source.slot(kit.index))).wide()[0];
            let guess = scaled + w.parties[w.p.n - 1].inside().1.kit(kit).unwrap().0.0.told.shown as u64;
            let part = |j: usize| {
                large::mul(large::lagrange(w.p.all(), j), w.parties[j].inside().1.kit(kit).unwrap().0.0.mask)
            };
            let mask = ((0..w.p.n).map(part).fold(0, large::add) as u128) << 22;
            count += (guess.wrapping_sub((mask / large::P as u128) as u64).wrapping_add(8) % (1 << 22) <= 16)
                as usize;
        }
        format!("{count} of {} masks", self.kits.len())
    }
}

#[test]
fn repeated_bytes_open_a_batch_that_others_hold() {
    let play = |&f: &usize| {
        let (mut x, cheaters) = (Held::new(f), (1 << (3 * f + 1)) - (1 << (2 * f + 1)));
        let theirs: Vec<_> = members(cheaters).into_iter().map(|c| x.own(c)).collect();
        let copies: Vec<_> = (0..=f).map(|j| x.claims(j, 0, true).unwrap()).collect();
        let zeros = vec![copies[0].iter().map(|y| vec![0; y.len()]).collect()];
        let refused = [x.claims(0, 0, false), x.claims(0, 1, true)].map(|y| y.err().unwrap());
        vec![
            format!(
                "{} holders, masks of kits within 8 steps, after {} resumptions of each such holder",
                3 * f + 1,
                x.kits.len().div_ceil(32)
            ),
            format!(
                "  one holder whose bytes repeat, beside f cheaters: {}",
                x.near(cheaters | 1, &[&copies[..1], &theirs].concat())
            ),
            format!(
                "  the cheaters with zeros for its claims: {}",
                x.near(cheaters | 1, &[zeros, theirs].concat())
            ),
            format!(
                "  f + 1 such holders and no cheater: {}; f of them: {}",
                x.near((2 << f) - 1, &copies),
                x.near((1 << f) - 1, &copies[..f])
            ),
            format!(
                "  on the true list the questions end with {:?}, and on new bytes Join ends with {:?}",
                refused[0], refused[1]
            ),
        ]
    };
    outcome("robust-opened-batch", &each(&[1, 2], play).concat());
}

type Messages = Vec<Vec<u8>>;

/// What the coordinator has seen of a batch among 2f + 1 preparers, up to round 1 of its run for u.
struct Seen {
    salts: Messages,
    /// The messages as sent, from Join on.
    sent: Vec<Messages>,
    /// e_u by attempt, if the preparers have come so far.
    shown: Vec<Vec<u32>>,
}

/// How a run differs from the true one: bits that the coordinator flips in the first message of a round, and the
/// entries of the last tally that it has seen in an earlier run.
#[derive(Default)]
struct Lies<'a> {
    flips: Option<(usize, &'a [usize])>,
    entries: Option<&'a Messages>,
    /// A good preparer, and the record that stands in for it.
    good: Option<(usize, &'a Seen)>,
}

fn source(w: &World, salts: &Messages) -> (Request, Source) {
    let (g, body) =
        (w.parties[0].group(), Order { attempts: 5, kits: 0, coins: 0, short: true, late: [1; 32] }.encode());
    let salts = salts.iter().map(|x| x[..].try_into().unwrap()).collect();
    let request =
        Request { kid: g.kid, setup: g.setup, preparers: w.p.arc(0, w.p.t), outsiders: 0, body, salts };
    let source = Source::new(g, Birth::of(&request, &[])).unwrap();
    (request, source)
}

/// Entries of the other preparers that cancel this one: 32 bytes in K, 256 values of 22 bits and a salt.
fn around(entry: &[u8], count: usize) -> Messages {
    let (values, mut out) =
        (wire::take_values(&entry[32..entry.len() - 32], 256, 22).unwrap(), entry[..32].to_vec());
    wire::put_values(&mut out, &Vec::from_iter(values.iter().map(|x| x.wrapping_neg() % (1 << 22))), 22);
    out.resize(entry.len(), 0);
    [vec![out], vec![vec![0; entry.len()]; count - 1]].concat()
}

/// The root toward preparer j, on its own commit and on these entries of the others.
fn root(rid: &Digest, view: &Digest, (j, own): (usize, &[u8]), others: &Messages) -> Digest {
    let name = digest("seed-engine/firm-tally", &[rid, &[0; 4]]);
    let commit = |(i, x): (usize, &Vec<u8>)| {
        digest("seed-engine/firm-commit", &[&name, view, &[(i + (i >= j) as usize) as u8], x])
    };
    let mut all: Vec<_> = others.iter().enumerate().map(commit).collect();
    all.insert(j, own.try_into().unwrap());
    digest("seed-engine/firm-root", &[&name, view, all.as_flattened()])
}

/// New processes of all preparers on their old bytes run the batch under these lies.
fn run(w: &mut World, lies: Lies) -> Seen {
    let (t, terms, group) = (w.p.t, w.parties[0].inside().0.keys.terms, w.parties[0].group().clone());
    let mut all: Vec<_> = (0..t).map(|j| started(w, j, 0)).collect();
    let salts = all.iter_mut().map(|x| x.take(None, &[SALT]).unwrap()).collect();
    let (request, source) = source(w, &salts);
    let (plan, mut seen) =
        (Layout::new(&w.p, &terms, &source).unwrap().1, Seen { salts, sent: Vec::new(), shown: Vec::new() });
    let (rounds, mut relay) = (plan.rounds(), Relay::new(plan, &source.rid));
    let mut letters = vec![[&[JOIN], &request.encode()[..]].concat(); t];
    for step in 0.. {
        let one = |j: usize| match lies.good {
            Some((good, old)) if good == j => old.sent[step][j].clone(),
            _ => all[j].take(None, &letters[j]).unwrap_or_default(),
        };
        let mut sent: Messages = (0..t).map(one).collect();
        seen.sent.push(sent.clone());
        // Join takes two steps, so round r comes in at step r + 1. The preimages of the lock follow the last round.
        let replies = if step == rounds + 3 {
            let (opening, plan) = Opening::new(&terms, &source).unwrap();
            let mut run = Relay::open(plan, &batch::name(&group, &source, &relay.digest()));
            if run.round_with(&sent, &[0]).is_ok() {
                seen.shown = (0..5).map(|a| opening.shown(&source, &run, a)).collect();
            }
            return seen;
        } else if step == rounds + 2 {
            if sent.iter().any(Vec::is_empty) {
                return seen;
            }
            (0..t)
                .map(|j| (0..t).filter(|&l| l != j).flat_map(|l| sent[l][..32].to_vec()).collect())
                .collect()
        } else {
            let bits = lies.flips.filter(|x| x.0 == step).map_or(&[][..], |x| x.1);
            bits.iter().for_each(|b| sent[0][b / 8] ^= 1 << (b % 8));
            let view = relay.digest();
            let mut replies = relay.round_firm(&sent).unwrap_or_else(|_| vec![Vec::new(); t]);
            for (j, entry) in lies.entries.iter().flat_map(|x| x.iter().enumerate()) {
                if step == rounds {
                    let own = &sent[j][sent[j].len() - 64..];
                    *replies[j].last_chunk_mut().unwrap() =
                        root(&source.rid, &view, (j, own), &around(entry, t - 1));
                } else if step == rounds + 1 {
                    replies[j] = around(entry, t - 1).concat();
                }
            }
            replies
        };
        letters = replies.iter().map(|x: &Vec<u8>| [&[STEP], &x[..]].concat()).collect();
    }
    unreachable!()
}

/// The step in which the replies under bit 0 of x_1 come in, and the first bit of this place in a message. The
/// coordinator finds them by running its own code on the record with marked bytes.
fn place(w: &mut World, old: &Seen) -> (usize, usize) {
    let (terms, source) = (w.parties[0].inside().0.keys.terms, source(w, &old.salts).1);
    let first = |marked: usize, shift: usize| {
        let (layout, plan) = Layout::new(&w.p, &terms, &source).unwrap();
        let mut relay = Relay::new(plan, &source.rid);
        let reply = |(step, sent): (usize, &Messages)| {
            let mut sent = sent.clone();
            sent[0]
                .iter_mut()
                .enumerate()
                .filter(|_| step == marked)
                .for_each(|(i, x)| *x ^= (i >> shift) as u8);
            relay.round_firm(&sent).ok().unwrap();
            Some((step, *relay.public(layout.nonces[0][0][0].kept.unwrap()).words().first()? as usize & 255))
        };
        old.sent.iter().enumerate().find_map(reply).unwrap()
    };
    let (step, plain) = first(usize::MAX, 0);
    (step, 8 * (0..3).map(|k| (first(step, 8 * k).1 ^ plain) << (8 * k)).sum::<usize>())
}

/// One flip in polynomial a of attempt a moves x there by 1 or -1, so e_u moves by s_a* or its negative.
fn from_shown(w: &World, old: &Seen, new: &Seen) -> &'static str {
    if new.shown.is_empty() {
        return "no run for u";
    }
    let gap = |a: usize, i: usize| (new.shown[a][i].wrapping_sub(old.shown[a][i]) << 15) as i32 >> 15;
    let signed = |signs: u32| {
        let one = |i: usize| {
            gap(i / 256, (256 - i % 256) % 256)
                * if (signs >> (i / 256) & 1 == 1) == i.is_multiple_of(256) { 1 } else { -1 }
        };
        (0..1280).map(|i| ring::from_signed(one(i))).collect::<Vec<_>>()
    };
    gain((0..32).any(|signs| self::signs(w, &signed(signs))))
}

fn rewound(&f: &usize) -> Vec<String> {
    let mut w = made(f);
    let old = run(&mut w, Lies::default());
    let (step, at) = place(&mut w, &old);
    let bits: Vec<_> = (0..5).map(|a| at + 1280 * a + 256 * a).collect();
    let flips = Some((step, &bits[..]));
    let entries = |x: &Seen| x.sent[old.sent.len() - 3].clone();
    let once = run(&mut w, Lies { flips, ..Lies::default() });
    let twice = run(&mut w, Lies { flips, entries: Some(&entries(&once)), good: None });
    let guess = run(&mut w, Lies { flips, entries: Some(&entries(&old)), good: None });
    let good = Some((w.p.t - 1, &old));
    let beside = run(&mut w, Lies { flips, entries: None, good });
    let beside = run(&mut w, Lies { flips, entries: Some(&entries(&beside)), good });
    vec![
        format!(
            "{} of {} prepare five attempts, the others are good, and five replies are flipped",
            w.p.t, w.p.n
        ),
        format!("  all preparers resumed twice: {}", from_shown(&w, &old, &twice)),
        format!(
            "  once, on true lists: {}; on lists for the old entries: {}",
            from_shown(&w, &old, &once),
            from_shown(&w, &old, &guess)
        ),
        format!(
            "  old messages in place of one preparer, the others resumed twice: {}",
            from_shown(&w, &old, &beside)
        ),
    ]
}

/// All preparers of a batch are resumed, and a cheater would send what such a process sends. A first resumption on false
/// replies shows the entry of each in the last tally, and in a second one each passes on entries that are made to fit.
/// No list runs and nothing is approved.
#[test]
fn a_rewound_tally_gives_the_key_with_no_message() {
    outcome("robust-rewound-tally", &each(&[1, 2], rewound).concat());
}

/// The points of s_1 in lane 0, read from the stores of a set of holders.
#[test]
fn shares_of_f_plus_one_holders_give_the_key() {
    let play = |&f: &usize| {
        let mut w = made(f);
        let mut read = |set: Set| {
            let mut s = vec![0; 1280];
            for j in members(set) {
                let (by, x) = (fq::lagrange_at(set, j, 1), &w.parties[j].inside().0.share.points().0[0]);
                (0..1280).for_each(|i| s[i] = ring::add(s[i], ring::mul(by, x[i])));
            }
            signs(&w, &s)
        };
        let mut count = |size| {
            let all = seed_engine::keys::sets(3 * f + 1, size, 0);
            format!("{} of {}", all.iter().filter(|s| read(**s)).count(), all.len())
        };
        format!(
            "{} holders: the key from {} sets of f + 1 shares, and from {} sets of f",
            3 * f + 1,
            count(f + 1),
            count(f)
        )
    };
    outcome("robust-shares", &each(&[1, 2], play));
}
