//! The aggregator: it runs a session, checks the slots and assembles postings.

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::*;
use crate::seed_tree::pack_delta;
use crate::sigma::{self, Committed, Lie};
use crate::table::*;
use crate::transcript::*;
use crate::validator::*;
use crate::wallet::Spend;
use crate::wire::*;
use rayon::prelude::*;
use std::time::Instant;

/// Points at which a test's adversary may act.
#[derive(Clone, Copy, PartialEq)]
pub enum Stage {
    /// before the wallets hear the challenges for message o, or for the columns
    Before(usize),
    Linked,
    Folded,
    /// after the out-of-domain answers for a message are computed
    Answered,
}

/// The adversary sees the wallets, the challenges that they will hear, and the F_J that they get
/// or the out-of-domain answers.
pub type Adversary<'a> = &'a (dyn Fn(Stage, &mut [Spend], &mut Challenges, &mut Vec<L>) + Sync);
pub const HONEST: Adversary = &|_, _, _, _| {};

/// The steps of a wallet and the tasks of the aggregator, for timing.
pub const WALLET_STEPS: [&str; 6] = ["commit", "degrees", "link", "folds", "combine", "show"];
pub const TASKS: [&str; 4] = ["trees over leaves", "pass over the table", "commitments to messages", "grinding"];

pub struct Batch {
    pub p: Params,
    pub prefix: Prefix,
    pub payee: Digest,
    pub session: Replayed,
    statements: Vec<Digest>,
    over_statements: Tree,
    over_links: Tree,
    over_messages: Vec<Tree>,
    over_positions: Tree,
    at_positions: Vec<Tree>,
    shown_leaves: Vec<Vec<Digest>>,
    committed: Vec<Committed>,
    counters: Vec<Vec<u8>>,
    pub messages: Vec<Messages>,
    pub links: Vec<Option<(Link, Linked)>>,
    pub columns: Vec<Option<Vec<Column>>>,
    pub folded: Vec<L>,
    /// For tests: how a corrupt aggregator departs from Sigma.
    pub lie: Lie,
    pub upload: usize,
    pub wallet_seconds: [f64; 6],
    pub seconds: [f64; 4],
    pub calls: u64,
}

fn timed<T>(seconds: &mut f64, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = f();
    *seconds += start.elapsed().as_secs_f64();
    result
}

fn each<T: Send>(spends: &mut [Spend], f: impl Fn(usize, &mut Spend) -> T + Sync) -> Vec<T> {
    spends.par_iter_mut().enumerate().map(|(i, s)| f(i, s)).collect()
}

/// The root of the tree over the slots at every position.
fn roots_over_slots(p: &Params, uploads: &[Vec<Digest>]) -> Vec<Digest> {
    let chunk = |c: usize| {
        let range = 256 * c..p.positions.min(256 * (c + 1));
        let mut level: Vec<Vec<Digest>> = uploads.iter().map(|u| u[range.clone()].to_vec()).collect();
        for l in 1..=p.log_slots {
            level = level.chunks(2).map(|pair| Name::Slots.nodes(l, &pair[0], &pair[1])).collect();
        }
        level.remove(0)
    };
    let mut roots: Vec<Digest> = (0..p.positions.div_ceil(256)).into_par_iter().flat_map_iter(chunk).collect();
    roots.resize(1 << p.log_positions, NO_DIGEST);
    roots
}

impl Batch {
    /// Steps 1 to 7. A message that is missing or has the wrong length is filled with zeros.
    pub fn run(
        p: &Params,
        payee: Digest,
        table: &Table,
        sketch: &Sketch,
        spends: &mut [Spend],
        adv: Adversary,
    ) -> Batch {
        let (prefix, mut wallet, mut seconds) = (spends[0].prefix, [0.0; 6], [0.0; 4]);
        let uploads = timed(&mut wallet[0], || each(spends, |_, s| s.commit()));
        let statements: Vec<Digest> = spends.iter().map(|s| s.sd).collect();
        let over_statements = Tree::new(Name::Statements, statements.clone());
        let over_positions =
            timed(&mut seconds[0], || Tree::new(Name::Positions(p.log_slots), roots_over_slots(p, &uploads)));
        let mut transcript = Transcript::start(p, &prefix, &payee, &over_statements.root(), &over_positions.root());
        let mut ch = transcript.multipliers(p);
        let mut messages = vec![Messages::default(); p.slots()];
        let (mut links, mut over_links, mut folded, mut grinder) = (vec![], None, vec![], Grinder::default());
        let (mut over_messages, mut committed, mut counters) = (vec![], vec![], vec![]);
        let (mut roots, mut samples, mut answers) = (vec![], vec![], vec![]);
        for o in 0..MESSAGES {
            let mut heard = ch.clone();
            adv(Stage::Before(o), spends, &mut heard, &mut folded);
            if o == 1 {
                timed(&mut wallet[2], || each(spends, |i, s| s.link(&heard, i)));
                adv(Stage::Linked, spends, &mut heard, &mut folded);
                links = spends.iter().map(|s| Some((s.link.clone(), s.linked.clone()?))).collect();
                let digest = |l: &Option<(Link, Linked)>| l.as_ref().map_or(NO_DIGEST, |(a, b)| a.digest(p, b));
                over_links = Some(Tree::new(Name::Links(p.class()), links.iter().map(digest).collect()));
            }
            if o == PI {
                folded = timed(&mut seconds[1], || table.fold(p, &heard, prefix.rows));
                adv(Stage::Folded, spends, &mut heard, &mut folded);
            }
            let sent = timed(&mut wallet[[1, 3, 3, 3, 4, 5][o]], || {
                each(spends, |_, s| match o {
                    Z => s.test_degrees(&heard),
                    PI => s.combine(&heard, &folded, sketch),
                    F_BAR => s.show_wires(&heard),
                    _ => s.fold(&heard, o - 1, table),
                })
            });
            for (m, sent) in messages.iter_mut().zip(sent) {
                m[o] = sent.filter(|x| x.len() == p.widths()[o]).unwrap_or_else(|| vec![ZERO; p.widths()[o]]);
            }
            timed(&mut seconds[2], || {
                let mut digests = vec![];
                if p.has_clear() {
                    let leaves = messages.par_iter().map(|m| message_digest(o, &m[o])).collect();
                    over_messages.push(Tree::new(Name::Messages(o), leaves));
                    digests.push(over_messages[o].root());
                }
                if o == 1 {
                    digests.push(over_links.as_ref().unwrap().root());
                }
                if p.has_sigma() {
                    committed.push(Committed::new(p, o, &messages));
                    roots.push(committed[o].root());
                    digests.push(roots[o]);
                }
                transcript.advance(bytes(&digests));
                if p.has_sigma() {
                    samples.extend(transcript.samples(p, o));
                    answers.extend(samples[2 * o..].iter().map(|s| sigma::answer(o, s, &messages)));
                    adv(Stage::Answered, spends, &mut heard, &mut answers);
                    transcript.advance(bytes(&answers[2 * o..]));
                }
            });
            transcript.after(p, o, &mut ch, &mut grinder).unwrap();
            counters.push(std::mem::take(&mut grinder.written));
        }
        let mut heard = ch.clone();
        adv(Stage::Before(MESSAGES), spends, &mut heard, &mut folded);
        let columns = timed(&mut wallet[5], || each(spends, |_, s| s.show_columns(&heard)));
        let at = |&x: &usize| Tree::new(Name::Slots, uploads.iter().map(|u| u[x]).collect());
        let at_positions = timed(&mut seconds[0], || ch.positions.iter().map(at).collect());
        let sent: usize = (0..MESSAGES).map(|o| message_bytes(o, &messages[0][o]).len()).sum();
        seconds[3] = grinder.seconds;
        Batch {
            p: p.clone(),
            prefix,
            payee,
            shown_leaves: uploads.iter().map(|u| ch.positions.iter().map(|&x| u[x]).collect()).collect(),
            session: Replayed { ch, transcript, roots, samples, answers },
            statements,
            over_statements,
            over_links: over_links.unwrap(),
            over_messages,
            over_positions,
            at_positions,
            committed,
            counters,
            messages,
            links,
            columns,
            folded,
            lie: Lie::default(),
            upload: 32 * (1 + p.positions) + sent + Link::default().shown(p).len() + 32 + COLUMN_BYTES * p.shown,
            wallet_seconds: wallet,
            seconds,
            calls: grinder.calls,
        }
    }

    /// What replay reads for a set of slots. With clear set, the reader holds their messages.
    pub fn part(&self, set: &[usize], clear: bool) -> Vec<u8> {
        let mut b = bytes(&self.over_statements.open(set)).to_vec();
        b.extend(bytes(&self.over_positions.root()));
        for o in 0..MESSAGES {
            if let Some(tree) = self.over_messages.get(o) {
                b.extend(bytes(&if clear { tree.open(set) } else { vec![tree.root()] }));
            }
            if o == 1 {
                b.extend(bytes(&self.over_links.open(set)));
            }
            if self.p.has_sigma() {
                b.extend([bytes(&self.session.roots[o]), bytes(&self.session.answers[2 * o..2 * o + 2])].concat());
            }
            b.extend(&self.counters[o]);
        }
        self.at_positions.iter().for_each(|t| b.extend(bytes(&t.open(set))));
        b.extend(bytes(&self.over_positions.open(&self.session.ch.positions)));
        b
    }

    /// The direct check of a slot's messages.
    pub fn admits(&self, i: usize) -> Res<()> {
        let (p, ch) = (&self.p, &self.session.ch);
        let (link, columns) = (&self.links[i].as_ref().ok_or("left")?.0, self.columns[i].as_ref().ok_or("left")?);
        if columns.len() != p.shown
            || leaves(&self.statements[i], p.shown, |x| (ch.positions[x], columns[x])) != self.shown_leaves[i]
        {
            return Err("columns do not match the leaves");
        }
        let linked = link.challenge(p, ch, i, &self.statements[i])?;
        Relation::new(p, ch).check(&self.messages[i], link, &linked, columns, |_, e| Ok(mle(&self.folded, e)))
    }

    /// Does a release match what the slot sent in the session?
    pub fn accepts(&self, i: usize, release: &[u8]) -> Res<()> {
        let (link, linked) = self.links[i].as_ref().ok_or("left")?;
        let (mut r, mut rebuilt) = (Reader::new(release), link.clone());
        let opened = Opened::read(&self.p, &mut r, linked.delta)?;
        r.finish()?;
        opened.signed(&self.p, &opened.link(&self.p, &self.session.ch, i, &mut rebuilt)?.ed)?;
        (opened.sd == self.statements[i] && rebuilt.y == link.y).then_some(()).ok_or("release does not match")
    }

    /// Posts the released slots. number is the place of the parameters among the allowed sets.
    pub fn post(&self, number: usize, form: Posting, releases: &[(usize, Vec<u8>)]) -> Posted {
        let (p, set) = (&self.p, releases.iter().map(|r| r.0).collect::<Vec<_>>());
        let clear = form != Posting::Compressed;
        let mut b = vec![number as u8, form as u8];
        b.extend([bytes(&[self.prefix.height as u32]), bytes(&self.payee), &bitmap(p.slots(), &set)].concat());
        let (header, mut messages) = (b.len(), 0);
        for (i, release) in releases {
            let (link, linked) = self.links[*i].as_ref().unwrap();
            b.extend([pack_delta(&linked.delta), link.shown(p), release.clone()].concat());
            self.columns[*i].iter().flatten().for_each(|(c, salt)| b.extend([bytes(c), bytes(salt)].concat()));
            let before = b.len();
            (0..MESSAGES).filter(|_| clear).for_each(|o| b.extend(message_bytes(o, &self.messages[*i][o])));
            messages += b.len() - before;
        }
        let slots = b.len() - header - messages;
        let part = self.part(&set, clear);
        b.extend(&part);
        let (before, mut grinding) = (b.len(), (0.0, 0));
        match form {
            Posting::Clear => b.extend(bytes(&self.folded)),
            Posting::Hinted => {
                for (i, input) in set.iter().flat_map(|&i| [(i, 0), (i, 1)]) {
                    let low = &self.messages[i][F_BAR][p.input(input).e..][..p.contracted];
                    b.extend(bytes(&contract(&self.folded, low)));
                }
            }
            Posting::Compressed => {
                let data = |&slot: &usize| {
                    let (link, linked) = self.links[slot].as_ref().unwrap();
                    sigma::Clear { slot, link, linked, columns: self.columns[slot].as_ref().unwrap() }
                };
                let posted: Vec<_> = set.iter().map(data).collect();
                let proof =
                    sigma::prove(p, &self.session, &self.committed, &self.messages, &posted, &self.folded, &self.lie);
                b.extend(&proof.written);
                grinding = (proof.seconds, proof.calls);
            }
        }
        Posted { slots, messages, session: header + part.len(), table: b.len() - before, grinding, bytes: b }
    }
}

/// A posting, with the bytes of its parts.
pub struct Posted {
    pub bytes: Vec<u8>,
    pub slots: usize,
    pub messages: usize,
    /// header, siblings, commitments, counters and paths
    pub session: usize,
    /// F_J, hints, or steps 2 to 6 of Sigma with a contraction
    pub table: usize,
    pub grinding: (f64, u64),
}
