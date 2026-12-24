//! Batches of one attempt of Serac, on the rows with one line.
use crate::link::{self, Hit, Process, Record};
use crate::{each, residues};
use harness::seed::fixed;
use mldsa::{Poly, Q, ring};
use seed_engine::keys::{Long, Terms};
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::{Set, wire};
use serac::attempts::{self, Layout};
use serac::coordinator::Want;
use serac::dealer::{self, Known};
use serac::key::{Group, Share};
use serac::order::{Name, Order, Task};
use serac::party::{NEXT, REPLY, START};
use serac::profile::{CORE, Kind, NONCE, Profile};
use serac::view::{Limits, View};
use serac::{Approval, Coordinator, Party};

/// T, N, f and the stages, the signers, the turn, the dealer with a copy and the cheaters.
pub type Setting = ([usize; 4], Set, usize, usize, &'static [usize]);

/// The settings of the report. In the last one a good dealer comes before the copy.
pub const SETTINGS: [Setting; 7] = [
    ([2, 3, 1, 3], 0b110, 0, 0, &[1]),
    ([3, 3, 1, 1], 0b111, 2, 2, &[0]),
    ([3, 4, 1, 2], 0b1011, 0, 2, &[0]),
    ([3, 5, 2, 3], 0b11100, 0, 1, &[0, 3]),
    ([5, 5, 2, 2], 0b11111, 1, 1, &[0, 3]),
    ([5, 7, 2, 3], 0b1010111, 0, 3, &[1, 6]),
    ([5, 5, 2, 2], 0b11111, 1, 2, &[0, 3]),
];

struct World {
    signers: Set,
    order: Vec<usize>,
    keys: Vec<Vec<u8>>,
    shares: Vec<Vec<u8>>,
    group: Group,
    /// The requests and replies of the batches of kits and nonces.
    before: Vec<(Vec<u8>, link::Rounds)>,
    kit: Name,
    layout: Layout,
    record: Record,
    /// The last digest, and J'.
    seen: ([u8; 64], Vec<u32>),
}

fn party(keys: &[u8], share: &[u8], signers: Set) -> Party {
    let mut x = Party::new(Share::decode(share).unwrap(), link::read(keys)).unwrap();
    x.admit_signers(&[signers]);
    x
}

fn ask<T>(parties: &mut [Party], call: impl Fn(usize, &mut Party) -> Result<T, serac::Abort>) -> Vec<T> {
    parties.iter_mut().enumerate().map(|(j, x)| call(j, x).unwrap()).collect()
}

/// A dealt key on a dealt set-up, honest batches of one kit, one nonce and one attempt, and all parties after these.
/// The sealed form takes no dealer, so there the shares of a plain deal are written into its stores by hand.
fn world(p: Profile, signers: Set, turn: usize) -> (World, Vec<Party>) {
    let (n, all) = (p.cores.n, (1 << p.cores.n) - 1);
    let ((kems, holders), plain) = (link::holders(n), Profile { sealed: false, ..p });
    let terms = Terms { n, f: p.cores.f, holders, long: Long::Aes, slots: p.cores.slots };
    let (keys, bare) = (link::stores(&terms, p.sealed, "serac"), link::stores(&terms, false, "serac"));
    let setup = link::read(&keys[0]).name;
    let deal = |i| dealer::deal(&plain, &terms, &kems, (&setup, &[9; 64]), &fixed("key", i)).ok();
    let strings = (0..4).find_map(deal).unwrap();
    let known = Known { profile: plain, kems, setup: Some(link::DEALER.to_vec()), dealer: [9; 64] };
    let share = |j: usize| {
        let mut b = dealer::take(&known, &[], &link::read(&bare[j]), &strings[j], &[3; 32]).unwrap().encode();
        b[4] = p.encode()[4];
        let mut share = Share::decode(&b).unwrap();
        share.forge(&link::read(&keys[j]));
        share.encode().to_vec()
    };
    let shares: Vec<_> = (0..n).map(share).collect();
    let mut parties: Vec<_> = (0..n).map(|j| party(&keys[j], &shares[j], signers)).collect();
    let group = parties[0].group().clone();
    let (mut lead, mut before) = (Coordinator::new(&group, &terms, signers).unwrap(), Vec::new());
    for (i, want) in [(0, Want::Kits), (1, Want::Nonces)] {
        let request =
            lead.request(want, 1, &ask(&mut parties, |_, x| x.salt(&fixed("salt", i), &[]))).unwrap();
        let (mut sent, mut replies) = (ask(&mut parties, |_, x| x.join(&[1; 48], &request)), Vec::new());
        loop {
            let (now, last) = lead.batch(&sent).unwrap();
            sent = ask(&mut parties, |j, x| if last { x.verdict(&now[j]) } else { x.step(&now[j]) });
            replies.push(now);
            if last {
                break lead.passed(&sent).unwrap();
            }
        }
        before.push((request, replies));
    }
    let (nonces, kits) = lead.free(0);
    let mut names = vec![None; 1 + p.cores.stages];
    names[0] = Some(nonces[0]);
    let (layout, plan) = Layout::new(&p, &terms, (signers, all, turn), &[names.clone()]).unwrap();
    let salts = ask(&mut parties, |_, x| x.salt(&fixed("salt", 2), &[]));
    let (body, salts) = (
        Order { signers, task: Task::Attempts(turn, vec![names]) }.encode(),
        salts.iter().map(|s| s[..].try_into().unwrap()).collect(),
    );
    let request = Request { kid: group.kid, setup, preparers: all, outsiders: 0, body, salts };
    let mut relay = Relay::new(plan.clone(), &request.name(&[]));
    let (mut sent, mut replies) =
        (vec![ask(&mut parties, |_, x| x.join(&[1; 48], &request.encode()))], Vec::new());
    for r in 0..=plan.rounds() {
        replies.push(relay.round(&sent[r]).unwrap());
        sent.push(ask(&mut parties, |j, x| x.step(&replies[r][j])));
    }
    let last = relay.round(sent.last().unwrap()).unwrap();
    ask(&mut parties, |j, x| x.verdict(&last[j]));
    let (void, difference) = attempts::seen(&p, &layout, &relay).swap_remove(0);
    assert!(!void);
    let order = p.roles(signers, all, turn).unwrap().order;
    let new = layout.slots.iter().map(|s| s.blocks.as_ref().unwrap());
    let ties = new.flat_map(|x| (0..x.inputs.len()).map(|i| (order[i], x.xi[i]))).collect();
    let (record, seen) =
        (Record { plan, request, held: Vec::new(), sent, replies, ties }, (relay.digest(), difference));
    (World { signers, order, keys, shares, group, before, kit: kits[0], layout, record, seen }, parties)
}

impl World {
    /// A signer first replays the batch of its nonce, and that of the pool if the nonce names one.
    fn again(&self, j: usize) -> Process {
        let mut x = party(&self.keys[j], &self.shares[j], self.signers);
        for (i, (request, replies)) in self.before.iter().enumerate() {
            let (last, rounds) = replies.split_last().unwrap();
            x.salt(&fixed("salt", i as u64), &[]).unwrap();
            if self.signers >> j & 1 == 1 && (i == 1 || self.group.profile.kind == Kind::First) {
                x.join(&[1; 48], request).unwrap();
                rounds.iter().for_each(|r| drop(x.step(&r[j]).unwrap()));
                x.verdict(&last[j]).unwrap();
            }
        }
        x.salt(&fixed("salt", 2), &[]).unwrap();
        x.join(&[1; 48], &self.record.request.encode()).unwrap();
        Box::new(move |reply| x.step(reply))
    }

    /// The signers open all stages on one approval, after replies that the coordinator makes up where the true ones
    /// could close the attempt. It gives the challenge and the sums, by place.
    fn opening(&self, parties: &mut [Party]) -> (Poly, Vec<u32>) {
        let (p, s) = (self.group.profile, members(self.signers));
        let (a, limits) = (Approval::new(&self.group, self.signers, b"", b"m").unwrap(), Limits::new(&p));
        let entry = |kind, more: &[u8]| [&[kind], &self.seen.0[..8], &[0], more].concat();
        let mut ask = |e: Vec<u8>| s.iter().map(|&j| parties[j].sign(&a, &e).unwrap()).collect::<Vec<_>>();
        let (parts, n, mut reply) = (p.parts(self.signers), p.cores.block(), Vec::new());
        let openers = |set: Set| s.iter().enumerate().filter(move |x| set >> x.1 & 1 == 1).map(|x| x.0);
        let (tops, mut at) = (ask(entry(START, &[])), vec![0; s.len()]);
        for part in &parts {
            let mut sum = vec![0; limits.top_bytes(part)];
            for i in openers(part.2) {
                sum.iter_mut().zip(&tops[i][at[i]..]).for_each(|(x, y)| *x ^= y);
                at[i] += sum.len();
            }
            reply.extend(sum);
        }
        let mu = mldsa::hash::mu(self.group.tr(), b"", b"m").unwrap();
        let mut view = View::new(&limits, &self.seen.1, &mu, self.signers);
        while !view.take(&limits, 0, &reply).unwrap() {
            reply[0] = reply[0].wrapping_add(1);
        }
        let (cell, mut sums) = (16 * ((Q - 1) >> p.cores.middle >> 4), vec![0; CORE]);
        for stage in 0..p.cores.stages {
            let kit = [&self.kit.batch[..8], &(self.kit.index as u16).to_le_bytes()].concat();
            let more = if stage + 1 == p.cores.stages { &kit[..] } else { &[] };
            for (i, m) in ask([entry(REPLY, &reply), entry(NEXT, more)].concat()).iter().enumerate() {
                let own = parts.iter().filter(|x| x.2 >> s[i] & 1 == 1).flat_map(|x| x.0..x.0 + x.1);
                let count = own.clone().count();
                let values = wire::take_residues(&m[..wire::bytes(count, 23)], count).unwrap();
                own.zip(values).for_each(|(l, x)| sums[stage * n + l] = ring::add(sums[stage * n + l], x));
            }
            let made =
                self.seen.1[stage * n..][..n].iter().map(|&j| ring::sub(Q / 2, ring::mul(cell % Q, j)));
            reply.clear();
            wire::put_values(&mut reply, &made.collect::<Vec<_>>(), 23);
        }
        (view.c, sums)
    }

    /// The place of each number of a dealer.
    fn places(&self) -> Vec<usize> {
        let c = self.group.profile.cores;
        let runs = self.layout.slots.iter().map(|s| s.runs[1][0]);
        runs.flat_map(|(from, len)| (0..c.stages * len).map(move |l| l / len * c.block() + from + l % len))
            .collect()
    }

    /// The summands of the blocks but that of the hit dealer, from the seeds of the cheaters.
    fn others(&self, hit: &Hit) -> Vec<u32> {
        let keys: Vec<_> = hit.cheaters.iter().map(|&c| link::read(&self.keys[c])).collect();
        let mut out = vec![0; CORE];
        for (i, &j) in self.order[..=self.group.profile.cores.f].iter().enumerate().filter(|x| *x.1 != hit.me)
        {
            let run = self.record.drawn(link::pooled(&keys, j));
            let wires = self.layout.slots.iter().map(|s| s.blocks.as_ref().unwrap().xi[i]);
            out.iter_mut()
                .zip(wires.flat_map(|w| run.known_residues(w)))
                .for_each(|(a, b)| *a = ring::add(*a, *b));
        }
        out
    }

    fn forges(&self, s1: &[Poly]) -> bool {
        residues::forges(self.group.pk(), self.group.matrix(), self.group.t(), s1)
    }

    /// The opening writes each number as known + 16 c (t - A s_1), so that each note is an equation on s_1.
    fn through_t(&self, notes: &[Vec<u32>], c: &Poly, known: &[u32]) -> bool {
        let places = self.places();
        let times = |v: &[Poly; 6]| {
            let all = v.map(|x| ring::multiply(c, &x).map(|y| ring::mul(y, 16)));
            places.iter().map(|&l| all[l / 256][l % 256]).collect::<Vec<_>>()
        };
        let column = |k: usize| {
            let (mut unit, mut image) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[k / 256][k % 256] = 1;
            self.group.matrix().times(&unit, &mut image);
            times(&image)
        };
        let mut columns: Vec<_> = (0..NONCE).map(column).collect();
        columns.push(times(self.group.t()).iter().zip(known).map(|(a, b)| ring::add(*a, *b)).collect());
        let row = |w: &Vec<u32>| {
            let dot = |x: &Vec<u32>| x.iter().zip(w).map(|(a, b)| *a as u64 * *b as u64).sum::<u64>();
            let mut out: Vec<_> = columns.iter().map(|x| (dot(x) % Q as u64) as u32).collect();
            out[NONCE] = ring::sub(out[NONCE], w[CORE]);
            out
        };
        residues::solve(each(notes, row)).is_some_and(|s| self.forges(s.as_chunks().0))
    }
}

fn name(w: &World, hit: &Hit) -> String {
    let (p, dealers) = (w.group.profile, &w.order[..w.group.profile.cores.f]);
    let row = format!("{} of {}, slots {}, stages {}", p.t, p.cores.n, p.cores.slots, p.cores.stages);
    format!("{row}, dealers {dealers:?}, copy of {}, cheaters {:?}", hit.me, hit.cheaters)
}

/// The numbers in three ways, and the key from one opening: s_2 from all numbers and then s_1 from t, or s_1 from fewer
/// notes.
pub fn play(&([t, n, f, stages], signers, turn, me, cheaters): &Setting) -> String {
    let (w, mut parties) = world(Profile::row(t, n, f, stages).unwrap(), signers, turn);
    let hit = Hit { record: &w.record, me, cheaters, again: &|j| w.again(j) };
    let (line, found, notes) = hit.three_ways(&w.keys[me]);
    let ((c, sums), others, places) = (w.opening(&mut parties), w.others(&hit), w.places());
    let known: Vec<_> = places.iter().zip(&others).map(|(&l, x)| ring::sub(sums[l], *x)).collect();
    let key = |x: &[u32]| {
        let mut gap = vec![0; CORE];
        places.iter().enumerate().for_each(|(i, &l)| gap[l] = ring::sub(x[i], known[i]));
        let s2 = residues::quotient(&gap, 16, &c);
        residues::first_half(w.group.matrix(), w.group.t(), &s2).is_some_and(|s| w.forges(&s))
    };
    let (keys, fewer) = (found.map(|x| x.is_some_and(|x| key(&x))), NONCE.div_ceil(9));
    let on_s1 = w.through_t(&notes[..9 * fewer], &c, &known);
    let end =
        format!("by {fewer} notes as equations on s1 {on_s1}, and with no resumption {}", key(&[0; CORE]));
    format!("{}: {line}. Key {keys:?}, {end}", name(&w, &hit))
}

/// The forms and the cheaters of the plays on seals. In the last one no guard is good.
pub const SEALS: [(bool, &[usize]); 3] = [(false, &[0, 3]), (true, &[0, 3]), (true, &[2, 3, 4])];

/// The equations of four resumptions on each coin that hold on the true values.
pub fn seals(&(sealed, cheaters): &(bool, &[usize])) -> String {
    let p = Profile::row(3, 5, 2, 3).unwrap();
    let w = world(if sealed { p.sealed() } else { p }, 0b11100, 0).0;
    let hit = Hit { record: &w.record, me: 1, cheaters, again: &|j| w.again(j) };
    format!("{}, {}", name(&w, &hit), hit.holding(&w.keys[1]))
}
