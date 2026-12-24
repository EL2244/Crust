//! Batches, runs for u, Commit and audits, against the values in the clear and beside lies.
use frazil::{sources, view};
use frazil_robust::Abort::{Malformed, Order as Order_};
use frazil_robust::ahead::{Ahead, Nonce, Stage};
use frazil_robust::batch::DESCRIBED;
use frazil_robust::holder::{Holder, Holders, key_for_claims, signer};
use frazil_robust::ideal::{self, Clear};
use frazil_robust::items::{Order, Source};
use frazil_robust::stock::{Mark, Stock};
use frazil_robust::watch::{self, Next, Stored, Watch};
use frazil_robust::{Profile, audit, commit, draw, letter, rule};
use mldsa::ring;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::fit::{At, read};
use seed_engine::firm::tally::Birth;
use seed_engine::keys::{Keys, Long, Terms, deal};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Ring, members};
use seed_engine::relay::Relay;
use seed_engine::rule::CHECKS;
use seed_engine::run::{Run, firm::Phase};
use seed_engine::{hash, large, wire};

struct Rig {
    p: Profile,
    holders: Vec<Holder>,
    stocks: Vec<Stock>,
    keys: Vec<Keys>,
    secret: Vec<i32>,
    runs: u8,
    /// Whether the coordinator names attempt 1 to holders 0 and 1, and attempt 0 to the others. It then forms the roots
    /// and lists of the run's tally itself.
    split: bool,
    /// The holders whose own test of this tally has failed.
    failed: Set,
    /// Whether each holder gets a malformed reply in the run.
    refuse: bool,
    /// The points of x and mu of each nonce, as the roots go out.
    seen: Vec<(Vec<Data>, Vec<Data>)>,
    /// What holder 2 does to each nonce before its root, and whether it takes the change back before the sums.
    bend: Option<(Bend, bool)>,
    /// The count of nonces that it changes.
    bent: usize,
    /// The audited sets that the coordinator held before the first reply of the run, and from this reply on.
    sets: [Vec<Vec<usize>>; 2],
    /// The salts of the last batch on the engine.
    salts: Vec<[u8; 64]>,
}

/// The end of a batch in accounts or in a search. Late holders stand from bit 16 on.
const ACCOUNTS: Set = 1 << 31;

type Bend = fn(&mut Nonce);
/// A change of the answer of a holder to a part of this kind.
type Lie<'a> = &'a mut dyn FnMut(u8, usize, &mut Vec<u8>);

/// The root of the run's tally under the view of one holder, where reveals that came early stand for their commits.
fn root(run: &Run, commits: &[Option<Vec<u8>>], early: &[Option<Vec<u8>>]) -> [u8; 64] {
    let (name, view) =
        (hash::digest("seed-engine/firm-tally", &[&run.views()[0], &[0; 4]]), &run.views()[run.done()]);
    let one = |j: usize| match &early[j] {
        Some(entry) => hash::digest("seed-engine/firm-commit", &[&name, view, &[j as u8], entry]),
        None => *commits[j].as_ref().unwrap().last_chunk().unwrap(),
    };
    let all: Vec<_> = (0..commits.len()).map(one).collect();
    hash::digest("seed-engine/firm-root", &[&name, view, all.as_flattened()])
}

impl Rig {
    fn new(f: usize, rules: u64) -> Rig {
        let p = Profile::robust(f).unwrap();
        let claims: Vec<_> = (0..p.n).map(|j| key_for_claims(&[j as u8; 32]).unwrap()).collect();
        let claims = Holders::new(&[7; 64], &claims).unwrap();
        let terms = Terms { n: p.n, f, holders: claims.digest(), long: Long::Aes, slots: p.slots };
        let (keys, again) =
            (deal(&terms, &[5; 64], &[1; 64]).unwrap(), deal(&terms, &[5; 64], &[1; 64]).unwrap());
        let (shares, secret) = frazil::lab::deal(&p, &keys, &[2; 64]);
        let one = |(j, (s, k))| Holder::new(s, k, (&[j as u8; 32], &claims), &[9; 64]).unwrap();
        let mut holders: Vec<_> = shares.into_iter().zip(again).enumerate().map(one).collect();
        holders.iter_mut().for_each(|h| h.without.0 = rules);
        Rig {
            p,
            holders,
            stocks: (0..p.n).map(|_| Stock::default()).collect(),
            keys,
            secret,
            runs: 0,
            split: false,
            failed: 0,
            refuse: false,
            seen: Vec::new(),
            bend: None,
            bent: usize::MAX,
            sets: Default::default(),
            salts: Vec::new(),
        }
    }

    /// Goes on from a step of the coordinator to the end, and gives the commitments to all preparers.
    fn drive(
        &mut self,
        watch: &mut Watch,
        all: &mut [Ahead],
        mut next: Next,
        lie: Lie,
    ) -> Result<Stored, Set> {
        let (who, mut before) = (members(watch.source.preparers()), Vec::new());
        loop {
            match next {
                Next::Send(kind, _, mut bodies) => {
                    let sent = match &watch.stage {
                        watch::Stage::Batch(..) => false,
                        watch::Stage::Run(r, _) => !r.views().is_empty(),
                        _ => true,
                    };
                    self.sets[sent as usize].push(watch.audited.clone());
                    if self.split && matches!(&watch.stage, watch::Stage::Run(r, _) if r.views().len() == 2) {
                        (0..bodies.len()).for_each(|i| *bodies[i].last_mut().unwrap() = 1 + (i < 2) as u8);
                    }
                    let mut got = vec![None; self.p.n];
                    for (i, &j) in who.iter().enumerate() {
                        if let (true, Stage::Run(run, _)) = (self.split, &all[i].stage)
                            && run.done() + 2 == run.plan().rounds()
                        {
                            *bodies[i].last_chunk_mut().unwrap() = root(run, &before, &got);
                        }
                        let (body, h) = (&bodies[i % bodies.len()], &mut self.holders[j]);
                        got[j] = match kind {
                            letter::STEP => all[i].step(h, &mut self.stocks[j], body),
                            letter::SUMS => all[i].sums(h, body),
                            _ => all[i].keys(h, body),
                        }
                        .ok();
                        if got[j].as_ref().is_some_and(|m| m.len() == 96)
                            && matches!(all[i].stage, Stage::Batch(..))
                        {
                            self.seen.resize_with(all[i].nonces.len(), Default::default);
                            for (n, seen) in all[i].nonces.iter().flatten().zip(&mut self.seen) {
                                seen.0.push(Data::Wide(n.x.to_vec()));
                                seen.1.push(Data::Residues(n.drawn.mask.clone()));
                            }
                        }
                        let closed = matches!(&all[i].stage, Stage::Run(r, _) if r.phase() == Phase::Closed);
                        self.failed |= (closed as Set) << j;
                        got[j].iter_mut().for_each(|x| lie(kind, j, x));
                        got[j].take_if(|x| x == b"none");
                        if self.refuse && matches!(all[i].stage, Stage::Run(..)) {
                            assert!(!all[i].nonces.is_empty());
                            assert!(all[i].step(h, &mut self.stocks[j], &[]).is_err());
                            assert!(all[i].nonces.is_empty() && matches!(all[i].stage, Stage::Over));
                        }
                    }
                    let last = |r: &Relay| r.views().len() == r.plan().rounds();
                    next = if self.split && matches!(&watch.stage, watch::Stage::Run(r, _) if last(r)) {
                        let from = |v, j: &usize| got[*j].clone().filter(|_| j != v).unwrap_or_default();
                        watch.stage = watch::Stage::Over;
                        let list = |v| who.iter().flat_map(|j| from(v, j)).collect();
                        Next::Send(kind, 0, who.iter().map(list).collect())
                    } else {
                        watch.round((self.holders[0].group(), &self.holders[0].roster), self.p.all(), &got)
                    };
                    before = got;
                }
                Next::Done(stored, body) => {
                    let open = who.iter().zip(all).filter(|_| !body.is_empty());
                    open.for_each(|(&j, a)| a.take(&mut self.stocks[j], &body).unwrap());
                    return Ok(*stored);
                }
                Next::End(named, late) => return Err(named | late << 16),
                Next::Accounts(..) | Next::After(..) => return Err(ACCOUNTS),
            }
        }
    }

    /// A dealt batch.
    fn dealt(
        &mut self,
        preparers: Set,
        attempts: usize,
        audited: &[usize],
        lie: Lie,
    ) -> (Result<Stored, Set>, Clear) {
        self.runs += 1;
        let source = self.source(preparers, attempts);
        self.dealt_on(&source, audited, lie)
    }

    fn source(&self, preparers: Set, attempts: usize) -> Source {
        let group = self.holders[0].group();
        let body = Order { attempts, kits: 3, coins: 1, short: false, late: [self.runs; 32] }.encode();
        let birth =
            Birth { kid: group.kid, setup: group.setup, preparers, body, held: [0; 64], salts: [0; 64] };
        Source::new(group, birth).unwrap()
    }

    fn dealt_on(&mut self, source: &Source, audited: &[usize], lie: Lie) -> (Result<Stored, Set>, Clear) {
        let (group, who) = (self.holders[0].group().clone(), members(source.preparers()));
        let (dealt, clear) = ideal::deal(&self.keys, &self.p, &self.secret, source, audited);
        let mut watch = Watch::dealt(&self.keys[0].terms, &dealt[0].told, &[self.runs; 32]);
        watch.without = self.holders[0].without.0;
        watch.described = vec![vec![0; DESCRIBED]; source.order.attempts];
        let (mut all, mut sent) = (Vec::new(), Vec::new());
        for (j, d) in dealt.into_iter().enumerate().filter(|x| who.contains(&x.0)) {
            let (bend, back) = self.bend.filter(|_| j == 2).unwrap_or((|_| {}, false));
            let mut left = 0..self.bent;
            let (mut ahead, mut message) =
                Ahead::dealt_with(&mut self.holders[j], &mut self.stocks[j], d, &mut |n| {
                    left.next().into_iter().for_each(|_| bend(n))
                });
            ahead.nonces.iter_mut().take(self.bent).flatten().filter(|_| back).for_each(|n| bend(n));
            lie(letter::STEP, j, &mut message);
            all.push(ahead);
            sent.push(message);
        }
        let next = watch.dealt_round(&group, &sent);
        (self.drive(&mut watch, &mut all, next, lie), clear)
    }

    /// A batch on the engine. It also gives x and mu in the clear, the rounds and the most bytes that a preparer sent.
    fn real(
        &mut self,
        preparers: Set,
        order: Order,
        audited: usize,
        lie: Lie,
    ) -> (Result<Stored, Set>, Clear, [usize; 2]) {
        self.runs += 1;
        let (group, who, terms) = (self.holders[0].group().clone(), members(preparers), self.keys[0].terms);
        let salts: Vec<_> =
            who.iter().map(|&j| Salt::draw(&self.keys[j], &group.kid, &[self.runs; 64])).collect();
        let bytes: Vec<_> = salts.iter().map(Salt::bytes).collect();
        self.salts.clone_from(&bytes);
        let asked = ((preparers, &bytes[..]), (&order, audited));
        let (mut watch, request) = Watch::new((&group, &terms), asked.0, asked.1, &[self.runs; 32]).unwrap();
        let (mut all, mut got, mut sent) = (Vec::new(), vec![None; self.p.n], vec![128; self.p.n]);
        for (&j, salt) in who.iter().zip(salts) {
            let (ahead, message) = Ahead::join(&mut self.holders[j], salt, &request).unwrap();
            all.push(ahead);
            got[j] = Some(message);
        }
        let next = watch.round((&group, &self.holders[0].roster), self.p.all(), &got);
        let (mut clear, mut rounds) = (Clear { x: Vec::new(), mu: Vec::new(), kits: Vec::new() }, 2);
        let mut count = |kind, j, m: &mut Vec<u8>| {
            (sent[j], rounds) = (sent[j] + m.len(), rounds + (j == who[0]) as usize);
            lie(kind, j, m)
        };
        self.seen.clear();
        watch.audited.retain(|_| !self.split);
        let end = self.drive(&mut watch, &mut all, next, &mut count);
        for (a, (x, mu)) in self.seen.iter().enumerate() {
            let x = read(&terms, Ring::Z(17), 2816, preparers, x, At::Slot(watch.source.slot(a)));
            let signed = |i: usize| ((x.wide()[i] << 47) as i64 >> 47) / if i < 1280 { 1 } else { 2 };
            assert!(x.wide()[2816..].iter().all(|v| *v == 0));
            clear.x.push((0..2816).map(signed).collect());
            clear.mu.push(read(&terms, Ring::Residue, 1280, preparers, mu, At::Slot(0)).residues().to_vec());
        }
        (end, clear, [rounds, *sent.iter().max().unwrap()])
    }

    /// Tests the tables, u in its scaled form, and the kits.
    fn true_items(&self, stored: &Stored, clear: &Clear) {
        let (from, terms) = (stored.source.preparers(), self.keys[0].terms);
        let held = |j: usize| self.stocks[j].0.last().unwrap();
        for (a, x) in clear.x.iter().enumerate() {
            let square = |v: &[i64]| v.iter().map(|x| x * x).sum::<i64>() as f64 / v.len() as f64;
            assert!((square(&x[..1280]) - 8.0 / 3.0).abs() < 0.5 && (square(&x[1280..]) - 8.0).abs() < 1.5);
            if stored.attempts[a].is_some() {
                let point = |j| Data::Wide(held(j).attempts[a].as_ref().unwrap().data.u.clone());
                let points: Vec<_> = members(from).into_iter().map(point).collect();
                let scaled = read(&terms, Ring::Large, 256, from, &points, At::Slot(0));
                let both: Vec<_> = (0..2816).map(|i| x[i] << (i >= 1280) as usize).collect();
                for (u, got) in ideal::star(&both, &self.secret).into_iter().zip(scaled.wide()) {
                    let gap = *got as f64 / large::P as f64 - u as f64 / 131_072.0;
                    assert!((gap - gap.round()).abs() < 1e-9);
                }
            }
        }
        let mut whole = 0;
        for y in 0..stored.kits.len() {
            let (e, slot, kit) =
                (terms.small(), terms.slot(stored.source.slot(y)), |j| held(j).kits[y].as_ref().unwrap());
            let bit = |i: usize| {
                members(from)
                    .iter()
                    .fold(0, |s, &j| s ^ e.mul(e.lagrange_at(from, j, slot), kit(j).0.bits[i]))
            };
            let bits: Vec<u8> = (0..128).map(bit).collect();
            // The ones form an arc, which starts k_0 cells before the cell of the mask or the next one, or the whole circle.
            if bits == [1; 128] {
                whole += 1;
                continue;
            }
            let starts: Vec<_> = (0..128).filter(|&i| (bits[(i + 127) % 128], bits[i]) == (0, 1)).collect();
            let point = |s, j| large::add(s, large::mul(large::lagrange(from, j), kit(j).0.mask));
            let cell = members(from).into_iter().fold(0, point) as f64 / large::P as f64 * 128.0;
            let gap = ((starts[0] + self.p.ahead()) as f64 - cell + 1.01).rem_euclid(128.0);
            assert!(bits.iter().all(|b| *b < 2) && starts.len() == 1 && gap < 2.02, "{gap}");
            assert!((0..=self.p.ahead()).all(|i| bits[(starts[0] + i) % 128] == 1));
            assert!(kit(members(from)[0]).0.told == stored.kits[y]);
        }
        assert!(whole < stored.kits.len());
    }

    /// Tests that y = mu + e lies near the grid of x and w near A y, and that y follows x_1 and w - A y follows x_2.
    fn near(&self, stored: &Stored, clear: &Clear) {
        let (group, step) = (self.holders[0].group(), self.p.scale(0) as f64 * mldsa::Q as f64 / 131_072.0);
        for (a, kept) in stored.attempts.iter().enumerate().filter_map(|(a, k)| Some((a, k.as_ref()?))) {
            let y: Vec<u32> = kept.e.iter().zip(&clear.mu[a]).map(|(e, m)| ring::add(*e, *m)).collect();
            let off = |i: usize| ring::centre(y[i]) as f64 - step * clear.x[a][i] as f64;
            let spread = ((0..1280).map(|i| off(i).powi(2)).sum::<f64>() / 1280.0).sqrt();
            assert!(0.5 * step < spread && spread < 4.0 * step, "{spread}");
            let w = view::phases(&view::times(group, &y));
            let gap: Vec<_> = (0..1536).map(|i| (kept.w[i].wrapping_sub(w[i]) as i32) << 18 >> 18).collect();
            assert!(gap.iter().all(|g| (-512..512).contains(g)));
            let slope = |x: &[i64], v: Vec<i32>| {
                let on = x.iter().zip(v).map(|(x, v)| x * v as i64).sum::<i64>();
                on as f64 / x.iter().map(|x| x * x).sum::<i64>() as f64
            };
            let first = slope(&clear.x[a][..1280], y.iter().map(|y| ring::centre(*y)).collect()) / step;
            let second = slope(&clear.x[a][1280..], gap) - self.p.scale(1) as f64 / 4.0;
            assert!((first - 1.0).abs() < 0.25 && second.abs() < 2.0, "{first} {second}");
            for j in members(stored.source.preparers()) {
                let held = self.stocks[j].0.last().unwrap().attempts[a].as_ref().unwrap();
                assert!(held.mark == Mark::Free && held.w == kept.w && held.d == kept.d);
            }
        }
    }
}

#[test]
fn dealt_batches_commit_and_pass_their_audit() {
    for (f, sets) in [(1, vec![15, 14, 11]), (2, vec![127, 95, 62]), (3, vec![1023, 0b11_1011_0110 | 1])] {
        let mut r = Rig::new(f, 0);
        for set in sets {
            let (stored, clear) = r.dealt(set, 4, &[1, 2], &mut |_, _, _| {});
            let stored = stored.unwrap();
            assert!(stored.attempts.iter().map(Option::is_some).eq([true, false, false, true]));
            r.near(&stored, &clear);
        }
    }
}

#[test]
fn each_changed_byte_of_root_commit_or_opening_names_its_sender() {
    let mut r = Rig::new(2, 0);
    for at in [0, 63, 64, 100, 5000, 7000, 9000, 12_000, 15_000, usize::MAX] {
        let mut lie = |kind, j, m: &mut Vec<u8>| {
            let at = at.min(m.len() - 1);
            m[at] ^= (kind == letter::STEP && j == 2) as u8;
        };
        assert_eq!(r.dealt(127, 2, &[1], &mut lie).0.err(), Some(4), "{at}");
    }
    let mut more = |kind, j, m: &mut Vec<u8>| m.extend((kind == letter::STEP && j == 2).then_some(0));
    assert_eq!(r.dealt(127, 2, &[1], &mut more).0.err(), Some(4));
}

#[test]
fn false_values_under_a_true_root_are_named_by_sums_or_single_keys() {
    let moves: [Bend; 6] = [
        |n| n.keys[0].0[0] ^= 1,
        |n| n.keys[3].0[3] ^= 1,
        |n| n.x[7] ^= 1 << 14,
        |n| n.x[2000] ^= 2,
        |n| n.drawn.mask[1279] ^= 1,
        |n| (0..n.x.len() / 2816).for_each(|c| n.x[2816 * c + 2000 + c] ^= 1 << 16),
    ];
    for (i, bend) in moves.into_iter().enumerate() {
        let mut r = Rig::new(2, 0);
        r.bend = Some((bend, true));
        assert_eq!(r.dealt(31, 3, &[0], &mut |_, _, _| {}).0.err(), Some(4), "{i}");
        // Points that do not fit go to accounts.
        r.bend = Some((bend, false));
        assert_eq!(
            r.dealt(31, 3, &[0], &mut |_, _, _| {}).0.err(),
            Some(if i < 2 { 4 } else { ACCOUNTS }),
            "{i}"
        );
    }
}

#[test]
fn a_lie_on_the_first_of_two_audited_attempts_is_found() {
    let [centres, key]: [Bend; 2] = [|n| n.x[7] ^= 1 << 14, |n| n.keys[0].0[0] ^= 1];
    for (bend, back, end) in [(centres, true, 4), (centres, false, ACCOUNTS), (key, true, 4)] {
        let mut r = Rig::new(2, 0);
        (r.bend, r.bent) = (Some((bend, back)), 1);
        assert_eq!(r.dealt(31, 3, &[0, 1], &mut |_, _, _| {}).0.err(), Some(end));
    }
}

#[test]
fn an_opening_meets_all_rows_and_bits_of_its_sums() {
    let r = Rig::new(2, 0);
    let (p, at) = (&r.p, commit::At::new(&r.p, &r.source(127, 3), 0));
    let (j, m) = (members(at.panels[0])[0], p.small().m);
    let x: Vec<u64> = (0..2816 * m as u64).map(|i| (i * i * 7919 + i) << 1 & 0x1ffff).collect();
    let (mask, keys) = (vec![5; 1280], vec![Default::default(); at.keys().len()]);
    let w = audit::Weights::new(p, &[1; 64], 0, &[2; 32]);
    let centres = [at.part(p, 0, j, &x).to_vec(), at.part(p, 1, j, &x).to_vec()];
    let opened = audit::Opening { salt: [0; 32], keys: Vec::new(), centres, mask: mask.clone() };
    assert!(audit::meets(p, (&at, &w), j, &opened, &w.sums(&x, &mask, &keys)));
    for (part, bit) in [(0, 0), (0, 14), (1, 1), (1, 16)] {
        let missed = (0..m).filter(|c| {
            let mut sums = w.sums(&x, &mask, &keys);
            sums.x[part][64 * c + 63] ^= 1 << bit;
            !audit::meets(p, (&at, &w), j, &opened, &sums)
        });
        assert!(missed.count() > 0, "{part} {bit}");
    }
}

#[test]
fn false_missing_and_repeated_sums_end_the_batch() {
    let mut r = Rig::new(2, 0);
    let a = ACCOUNTS;
    for (j, at, end) in [(0, 0, 1), (6, 0, a), (6, 700, a), (6, 1090, a), (1, 1060, 2), (1, 1090, a)] {
        let mut lie = |kind, who, m: &mut Vec<u8>| {
            m.iter_mut().skip(at).take((kind == letter::SUMS && who == j) as usize).for_each(|x| *x ^= 1)
        };
        assert_eq!(r.dealt(127, 2, &[0], &mut lie).0.err(), Some(end), "{j} {at}");
    }
    let mut short =
        |kind, who, m: &mut Vec<u8>| m.truncate(m.len() - (kind == letter::SUMS && who == 5) as usize);
    assert_eq!(r.dealt(127, 2, &[0], &mut short).0.err(), Some(32));
    // Holder j sends nothing, or the sums of the holder before it.
    for (j, copy, end) in [(5, false, 32 << 16), (4, true, 16), (6, true, a)] {
        let mut before = Vec::new();
        let mut lie = |kind, who, m: &mut Vec<u8>| {
            let old = std::mem::replace(&mut before, m.clone());
            if kind == letter::SUMS && who == j {
                *m = if copy { old } else { b"none".to_vec() };
            }
        };
        assert_eq!(r.dealt(127, 2, &[0], &mut lie).0.err(), Some(end));
    }
}

type Change = fn(&mut Vec<u8>);
const SILENT: Change = |m| *m = b"none".to_vec();
const SHORT: Change = |m| _ = m.pop();
const FALSE: Change = |m| m[3] ^= 1;

/// Holder 2 opens false centres or a false key under a true root, and others change their answers.
#[test]
fn a_liar_in_an_audit_is_named_beside_silent_and_short_holders() {
    let [centres, key]: [Bend; 2] =
        [|n| n.x[7] ^= 1 << 14, |n| n.keys.iter_mut().take(1).for_each(|k| k.0[0] ^= 1)];
    let (sums, keys, mut r) = (letter::SUMS, letter::KEYS, Rig::new(2, 0));
    type Case = (Bend, u8, Set, &'static [(usize, Change)], Set);
    let all: [Case; 15] = [
        (|_| {}, sums, 127, &[(4, SILENT), (5, SHORT)], 32 | 16 << 16),
        (centres, sums, 31, &[(4, SILENT)], 4 | 16 << 16),
        (centres, sums, 31, &[(4, SHORT)], 20),
        (centres, sums, 31, &[(0, SHORT)], 5),
        (key, keys, 31, &[(4, SHORT)], 20),
        (key, keys, 127, &[(4, SILENT)], 4 | 16 << 16),
        (key, keys, 127, &[(2, SILENT)], 4),
        (key, keys, 127, &[(4, SILENT), (5, SHORT)], 36 | 16 << 16),
        (centres, sums, 126, &[(4, SILENT)], 4 | 16 << 16),
        (centres, sums, 62, &[(1, SHORT)], 6),
        (key, keys, 126, &[(4, SILENT)], 4 | 16 << 16),
        (key, keys, 62, &[(5, SHORT)], 36),
        // Keys are not read from fewer than T answers, from f points or from points that do not fit.
        (key, keys, 31, &[(4, SILENT)], 16 << 16),
        (key, keys, 31, &[(0, SHORT), (1, SHORT), (3, SHORT)], 11),
        (key, keys, 31, &[(0, FALSE), (4, SHORT)], 16),
    ];
    for (i, (bend, at, preparers, changes, end)) in all.into_iter().enumerate() {
        r.bend = Some((bend, true));
        let mut lie = |kind, j, m: &mut Vec<u8>| {
            changes.iter().filter(|x| (kind, j) == (at, x.0)).for_each(|x| x.1(m));
        };
        assert_eq!(r.dealt(preparers, 3, &[0], &mut lie).0.err(), Some(end), "{i}");
    }
}

/// Holder 1 lies in a step, and holder 3 changes its message in this step or in a later one.
#[test]
fn a_liar_in_a_batch_is_named_beside_silent_and_short_holders() {
    let (mut r, mut order) =
        (Rig::new(2, 0), Order { attempts: 2, kits: 2, coins: 1, short: true, late: [0; 32] });
    let mut lens = Vec::new();
    let mut look =
        |kind, j, m: &mut Vec<u8>| lens.extend((kind == letter::STEP && j == 1).then_some(m.len()));
    assert!(r.real(127, order, 1, &mut look).0.is_ok());
    let (lock, commit, root): (_, _, Change) =
        (lens.iter().position(|x| *x == 96).unwrap(), lens.len() - 1, |m| m[50] ^= 1);
    // With holder 0 left out, the number of a holder is not its rank. They change the preimages, and then the last step.
    let mut steps = [0; 7];
    assert!(r.real(126, order, 1, &mut |kind, j, _| steps[j] += (kind == letter::STEP) as usize).0.is_ok());
    for (change, end) in [(SILENT, 2 | 8 << 16), (SHORT, 10)] {
        let mut lie = |_, j, m: &mut Vec<u8>| match (j, m.len()) {
            (1, 96) => FALSE(m),
            (3, 96) => change(m),
            _ => {}
        };
        assert_eq!(r.real(126, order, 1, &mut lie).0.err(), Some(end));
        let mut left = steps;
        let mut passed = |_, j: usize, m: &mut Vec<u8>| {
            left[j] -= 1;
            match (j, left[j]) {
                (1, 0) => FALSE(m),
                (3, 0) => change(m),
                _ => {}
            }
        };
        assert_eq!(r.real(126, order, 1, &mut passed).0.err(), Some(end));
    }
    let mut play = |order: Order, changes: [(usize, Change); 2]| {
        let mut steps = [0; 7];
        let mut lie = |kind, j: usize, m: &mut Vec<u8>| {
            let (at, change) = changes[j / 2 % 2];
            if kind == letter::STEP && j & 5 == 1 && at == steps[j] {
                change(m);
            }
            steps[j] += 1;
        };
        r.real(127, order, order.attempts / 2, &mut lie).0.err()
    };
    for (first, second, end) in [
        ((lock, root), (commit, SILENT), 2 | 8 << 16),
        ((commit, FALSE), (commit, SILENT), 2 | 8 << 16),
        ((lock, FALSE), (lock, SILENT), 2 | 8 << 16),
        ((lock, FALSE), (lock, SHORT), 10),
        ((2, SHORT), (2, SILENT), 2 | 8 << 16),
        ((lock + 1, SHORT), (lock + 1, SILENT), 2 | 8 << 16),
    ] {
        assert_eq!(play(order, [first, second]), Some(end), "{} {}", first.0, second.0);
    }
    // A batch of kits alone ends with its preimages and a step at which no byte is due.
    order.attempts = 0;
    let kits = (10..).find(|at| play(order, [(99, FALSE), (*at, SILENT)]) != Some(8 << 16)).unwrap();
    assert_eq!(play(order, [(99, FALSE), (kits, SILENT)]), None);
    assert_eq!(play(order, [(kits - 2, FALSE), (kits - 2, SHORT)]), Some(10));
    assert_eq!(play(order, [(kits - 1, |m| assert!(m.is_empty())), (99, FALSE)]), None);
}

/// Each preparer cuts its message at the pass, changes its root or adds a byte. A liar changes its root, if it prepares.
#[test]
fn faults_at_the_pass_name_their_senders_among_preparers_with_a_gap() {
    let changes: [Change; 3] = [|m| m.truncate(70), FALSE, |m| m.push(0)];
    for (f, set, liar) in [(1, 14, 0), (1, 11, 2), (2, 0b111_0110, 0), (2, 0b111_0110, 4)] {
        let mut r = Rig::new(f, 0);
        for (j, change) in members(set & !(1 << liar)).into_iter().flat_map(|j| changes.map(|x| (j, x))) {
            let mut lie = |kind, who, m: &mut Vec<u8>| {
                [(j, change), (liar, FALSE)]
                    .iter()
                    .filter(|x| (kind, who) == (letter::STEP, x.0))
                    .for_each(|x| x.1(m));
            };
            assert_eq!(
                r.dealt(set, 3, &[1], &mut lie).0.err(),
                Some((1 << j | 1 << liar) & set),
                "{set} {j}"
            );
        }
        assert!(r.dealt(set, 3, &[1], &mut |_, _, _| {}).0.is_ok());
    }
}

#[test]
fn a_commit_that_changes_after_the_choice_needs_its_root_left_out() {
    for rules in [0, rule::ROOT] {
        let mut lie = |kind, j, m: &mut Vec<u8>| m[100] ^= (kind == letter::STEP && j == 1) as u8;
        assert_eq!(Rig::new(1, rules).dealt(15, 2, &[1], &mut lie).0.err(), (rules == 0).then_some(2));
    }
}

#[test]
fn a_false_term_key_stays_unnamed_without_single_keys_only() {
    for rules in [0, rule::TERM_KEYS] {
        let mut r = Rig::new(1, rules);
        r.bend = Some((|n| n.keys[1].0[0] ^= 1, false));
        assert_eq!(r.dealt(7, 2, &[1], &mut |_, _, _| {}).0.err(), (rules == 0).then_some(4));
    }
}

/// The opening shows mu. A response on the same attempt would then show c s_1.
#[test]
fn an_audited_attempt_takes_no_mark() {
    for rules in [0, rule::AUDITED] {
        let (mut r, mut c) = (Rig::new(1, rules), vec![0; 256]);
        let clear = r.dealt(15, 2, &[1], &mut |_, _, _| {}).1;
        c[0] = 1;
        let point = |j: usize| {
            let held = r.stocks[j].0[0].attempts[1].as_ref()?;
            Some(draw::response(r.holders[j].share.points().0, &c, &held.data.lanes))
        };
        let read = |z: Vec<_>| {
            let at = |i: usize, j: usize, z: &[u32]| {
                ring::mul(seed_engine::fq::lagrange_at(3, j, i % 2 + 1), z[i])
            };
            let one = |z: &[zeroize::Zeroizing<Vec<u32>>], i| ring::add(at(i, 0, &z[0]), at(i, 1, &z[1]));
            (0..1280).all(|i| ring::centre(ring::sub(one(&z, i), clear.mu[1][i])) == r.secret[i])
        };
        assert_eq!((0..2).map(point).collect::<Option<Vec<_>>>().map(read), (rules != 0).then_some(true));
    }
}

#[test]
fn real_batches_give_true_items() {
    for (f, sets) in [(1, vec![15, 13]), (2, vec![127, 125, 62]), (3, vec![1023, 0b11_1011_0111])] {
        let mut r = Rig::new(f, 0);
        for (set, short) in sets.into_iter().flat_map(|s| [(s, false), (s, true)]).filter(|x| f == 1 || x.1) {
            let order = Order { attempts: 3, kits: 5, coins: 1, short, late: [0; 32] };
            let (stored, clear, counts) = r.real(set, order, 1, &mut |_, _, _| {});
            let stored = stored.unwrap();
            r.near(&stored, &clear);
            r.true_items(&stored, &clear);
            assert_eq!(counts[0], [[70, 84], [23, 37]][short as usize][(set != r.p.all()) as usize]);
        }
    }
}

/// Under all rules each holder refuses at its own tally, also 2 and 3, whose roots fit the reveals. Without the audited
/// set in the chain, or without the tally, two sets are held.
#[test]
fn all_that_pass_hold_one_audited_set() {
    for rules in [(0, 0), (rule::AUDIT_VIEW, 0), (0, CHECKS)] {
        let (mut r, order) =
            (Rig::new(1, rules.0), Order { attempts: 2, kits: 0, coins: 1, short: true, late: [0; 32] });
        r.holders.iter_mut().for_each(|h| h.without.1 = rules.1);
        r.split = true;
        let _ = r.real(15, order, 1, &mut |_, _, _| {});
        let (held, open) =
            (|j: usize| [0, 1].map(|a| r.stocks[j].0[0].attempts[a].is_some()), rules != (0, 0));
        assert_eq!([0, 1, 2, 3].map(held), [[open, false], [open, false], [false, open], [false, open]]);
        assert_eq!(r.failed, if open { 0 } else { 15 });
    }
}

#[test]
fn a_full_batch_sends_the_bytes_of_the_proof() {
    for (f, set, printed) in [(1, 15, 1.1e6), (2, 127, 0.76e6)] {
        let order = Order { attempts: 36, kits: 132, coins: 22, short: false, late: [0; 32] };
        let (stored, _, [_, sent]) = Rig::new(f, 0).real(set, order, 1, &mut |_, _, _| {});
        assert!(stored.is_ok() && (sent as f64 / printed - 1.0).abs() < 0.05, "{sent}");
    }
}

#[test]
fn a_false_or_missing_root_and_false_terms_of_u_end_the_batch() {
    let order = Order { attempts: 2, kits: 2, coins: 1, short: true, late: [0; 32] };
    let mut r = Rig::new(1, 0);
    let mut flip = |_, j, m: &mut Vec<u8>| m[50] ^= (j == 1 && m.len() == 96) as u8;
    assert_eq!(r.real(15, order, 1, &mut flip).0.err(), Some(2));
    let mut cut = |_, j, m: &mut Vec<u8>| m.truncate(if j == 1 && m.len() == 96 { 32 } else { usize::MAX });
    assert_eq!(r.real(15, order, 1, &mut cut).0.err(), Some(2));
    let (mut after, before) = (false, r.stocks[0].0.len());
    let mut term = |_, j, m: &mut Vec<u8>| {
        m.iter_mut().take((j == 1 && after) as usize).for_each(|x| *x ^= 1);
        after = if j == 1 { m.len() == 96 } else { after };
    };
    assert_eq!(r.real(15, order, 1, &mut term).0.err(), Some(ACCOUNTS));
    assert!(r.stocks.iter().all(|s| s.count(before) == [0, 2, 1]));
    r.refuse = true;
    assert_eq!(r.real(15, order, 1, &mut |_, _, _| {}).0.err(), Some(15 << 16));
}

#[test]
fn steps_out_of_turn_are_refused() {
    let (mut r, order) =
        (Rig::new(1, 0), Order { attempts: 2, kits: 1, coins: 0, short: true, late: [0; 32] });
    let group = r.holders[0].group().clone();
    let new = |order: &Order, audited, from: Set| {
        let salts = vec![[0; 64]; from.count_ones() as usize];
        Watch::new((&group, &r.keys[0].terms), (from, &salts), (order, audited), &[0; 32]).map(|x| x.0.source)
    };
    assert!(new(&order, 0, 15).is_err() && new(&order, 2, 15).is_err() && new(&order, 1, 3).is_err());
    // The request holds two bytes of each count, so a count out of bounds could pass as a small one.
    assert!(new(&Order { attempts: 65538, ..order }, 1, 15).is_err());
    let source = new(&order, 1, 15).unwrap();
    let dealt = ideal::deal(&r.keys, &r.p, &r.secret, &source, &[0]).0.remove(0);
    let (h, stock) = (&mut r.holders[0], &mut r.stocks[0]);
    let mut a = Ahead::dealt(h, stock, dealt).0;
    assert!(a.nonces[0].is_some() && a.nonces[1].is_none());
    assert_eq!(
        (a.step(h, stock, &[]), a.keys(h, &[]), a.sums(h, &[0; 31])),
        (Err(Order_), Err(Order_), Err(Malformed))
    );
    assert!(a.sums(h, &[0; 32]).is_ok() && a.sums(h, &[1; 32]) == Err(Order_) && a.keys(h, &[]).is_ok());
    assert_eq!((a.take(stock, &[0; 2687]), a.take(stock, &[0; 2688])), (Err(Malformed), Ok(())));
    assert_eq!((a.take(stock, &[1; 2688]), a.keys(h, &[])), (Err(Order_), Err(Order_)));
    assert!(a.nonces.is_empty() && stock.count(0) == [1, 1, 0]);
    assert!(audit::take_set(9, &[255, 1]).is_err() && audit::take_set(9, &[0, 2]).is_err());
    assert_eq!(audit::take_set(9, &[254, 1]), Ok((1..9).collect()));
}

#[test]
fn the_audited_set_is_drawn_late_and_uniform_and_coins_name_their_key() {
    let (r, order) = (Rig::new(1, 0), Order { attempts: 3, kits: 0, coins: 0, short: true, late: [0; 32] });
    let (group, mut counts) = (r.holders[0].group(), [[0; 3]; 2]);
    for (x, size) in (0..240).flat_map(|x| [(x, 1), (x, 2)]) {
        let watch = Watch::new((group, &r.keys[0].terms), (15, &[[0; 64]; 4]), (&order, size), &[x; 32]);
        let mut watch = watch.unwrap().0;
        assert_eq!(watch.audited, Vec::from_iter(0..size));
        watch.draw();
        assert!(watch.audited.len() == size && watch.audited.is_sorted_by(|a, b| a < b));
        watch.audited.iter().for_each(|&a| counts[size - 1][a] += 1);
    }
    assert!(counts[0].iter().all(|c| (55..105).contains(c)), "{counts:?}");
    assert!(counts[1].iter().all(|c| (135..185).contains(c)), "{counts:?}");
    let other = frazil::lab::deal(&r.p, &r.keys, &[3; 64]).0;
    let coins = |g| signer(g, 0, &[0; 32], &[9; 64]).unwrap().0.coins();
    assert!(coins(group) == coins(group) && coins(group) != coins(other[0].group()));
}

#[test]
fn a_batch_holds_the_audited_set_from_the_reply_that_sends_it() {
    let (mut r, order) =
        (Rig::new(1, 0), Order { attempts: 6, kits: 0, coins: 0, short: true, late: [0; 32] });
    let mut moved = 0;
    for _ in 0..3 {
        r.sets = Default::default();
        let stored = r.real(15, order, 2, &mut |_, _, _| {}).0.unwrap();
        let audited = Vec::from_iter((0..6).filter(|&a| stored.attempts[a].is_none()));
        let mut again =
            Watch::new((r.holders[0].group(), &r.keys[0].terms), (15, &r.salts), (&order, 2), &[r.runs; 32]);
        again.iter_mut().for_each(|x| x.0.draw());
        assert_eq!(again.unwrap().0.audited, audited);
        assert!(r.sets[0].len() > 10 && r.sets[0].iter().all(|x| *x == [0, 1]), "{:?}", r.sets);
        assert!(r.sets[1].len() > 2 && r.sets[1].iter().all(|x| *x == audited));
        moved += (audited != [0, 1]) as usize;
    }
    assert!(moved > 1);
}

/// The product modulo X^256 + 1 and 2^32.
fn times(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; 512];
    (0..256)
        .for_each(|i| (0..256).for_each(|k| out[i + k] = out[i + k].wrapping_add(a[i].wrapping_mul(b[k]))));
    (0..256).map(|i| out[i].wrapping_sub(out[256 + i])).collect()
}

/// The inverse modulo 2^17 of a polynomial with an odd sum, by Newton's steps from 1.
fn inverse(a: &[u32]) -> Vec<u32> {
    let two = |(i, x): (usize, u32)| (2 * (i == 0) as u32).wrapping_sub(x);
    let step = |y: Vec<u32>, _| times(&y, &times(a, &y).into_iter().enumerate().map(two).collect::<Vec<_>>());
    (0..13).fold((0..256).map(|i| (i == 0) as u32).collect(), step)
}

/// Openings show x, and e_u is public. With r they give u, which is linear in the key. Holder 1 knows its own points.
/// Under all rules no other point of r is sent, so it takes zero or its own point for r.
#[test]
fn audited_nonces_give_the_key_with_an_opened_mask_only() {
    for (rules, points) in [(0, 0), (0, 1), (rule::MASK_OF_U, 2)] {
        let (mut r, mut rows, all) =
            (Rig::new(1, rules), Vec::<Vec<Vec<u32>>>::new(), [0, 1, 2, 3, 4, 5, 6, 7]);
        let (p, count) = (r.p, 256 * r.p.small().m);
        for run in 0..2 {
            r.runs = run;
            let source = r.source(15, 8);
            let dealt = ideal::deal(&r.keys, &p, &r.secret, &source, &all).0;
            let (shown, mut at) = (dealt[0].told.shown.clone(), [64; 4]);
            let one = |(j, d)| Ahead::dealt(&mut r.holders[j], &mut r.stocks[j], d);
            let sent: Vec<_> = dealt.into_iter().enumerate().map(one).collect();
            for a in all {
                let (here, mut sums) = (commit::At::new(&p, &source, a), vec![0; 2816]);
                for j in members(here.panels[1]) {
                    let len = audit::Opening::bytes(&p, &here, j);
                    let x = audit::Opening::take(&p, &here, j, &sent[j].1[at[j]..at[j] + len]).unwrap();
                    let from = 1280 - x.centres[0].len();
                    x.centres.concat().iter().enumerate().for_each(|(i, c)| sums[from + i] += *c as i64);
                    at[j] += len;
                }
                let part = |i: usize| (i >= 1280) as usize;
                let fits = |i, x: i64| (x * p.scale(part(i)) as i64 - sums[i]) % (1 << p.ring(part(i))) == 0;
                let x: Vec<_> = (0..2816).map(|i| (-32..32).find(|x| fits(i, *x)).unwrap() as u32).collect();
                let mut mask = sent[1].0.nonces[a].as_ref().unwrap().drawn.r.clone();
                if points == 0 {
                    mask.fill(0);
                } else if points == 2 {
                    let (tail, len) = (&sent[0].1, wire::bytes(count, 17));
                    let first = wire::take_wide(&tail[tail.len() - len * (8 - a)..][..len], count, 17);
                    let both = [Data::Wide(first.unwrap()), Data::Wide(mask)];
                    let terms = &r.keys[0].terms;
                    mask = read(terms, Ring::Z(17), 256, 3, &both, At::Slot(here.slot)).wide().to_vec();
                }
                let u = (0..256).map(|i| shown[a][i].wrapping_add(mask[i] as u32)).collect();
                rows.push(x.chunks(256).map(<[u32]>::to_vec).chain([u]).collect());
            }
            assert_eq!((0..4).all(|j| at[j] == sent[j].1.len()), rules == 0);
        }
        for i in 0..11 {
            let odd = (i..rows.len()).find(|&n| rows[n][i].iter().fold(0, |s, x| s ^ x) & 1 == 1).unwrap();
            rows.swap(i, odd);
            let by = inverse(&rows[i][i]);
            let pivot: Vec<_> = rows[i].iter().map(|x| times(x, &by)).collect();
            for row in &mut rows {
                let less = |(x, y): (&Vec<u32>, &Vec<u32>)| {
                    x.iter().zip(times(&row[i], y)).map(|(x, y)| x.wrapping_sub(y)).collect()
                };
                *row = row.iter().zip(&pivot).map(less).collect();
            }
            rows[i] = pivot;
        }
        let found = |i: usize| rows[i / 256][11][(256 - i % 256) % 256] as i32;
        let fits =
            |i: &usize| (found(*i) << 15 >> 15) * if i.is_multiple_of(256) { 1 } else { -1 } == r.secret[*i];
        let count = (0..1280).filter(fits).count();
        assert!(if rules == 0 { count < 20 } else { count == 1280 }, "{count}");
    }
}

/// Holder 1 sees all other salts and tries 600 of its own. The audit passes its noise, which is that of honest code.
#[test]
fn known_late_bytes_let_a_cheater_pick_far_noise() {
    let (mut r, order) =
        (Rig::new(1, 0), Order { attempts: 2, kits: 1, coins: 0, short: true, late: [0; 32] });
    let (group, terms) = (r.holders[0].group().clone(), r.keys[0].terms);
    let salts = |x: u16| [[0; 64], core::array::from_fn(|i| (x >> (8 * (i % 2))) as u8), [2; 64], [3; 64]];
    let asked = |x, coins| Watch::new((&group, &terms), (15, &salts(x)), (&order, 1), &[coins; 32]).unwrap();
    let far = |source: &Source| {
        let at = commit::At::new(&r.p, source, 0);
        let key = sources::expand(&r.keys[1], &source.rid, &at.keys_of(1)[..1], &[]);
        let alone = commit::At { panels: [2, 2], ..at };
        let sent = alone.form(&group, 1, (&[0; 1280], &[0; 1536], &[0; 1280]), &key.own_k);
        let noise: Vec<_> =
            alone.read(&r.p, 1, &sent).unwrap()[0].iter().map(|x| ring::centre(*x) as f64).collect();
        noise.iter().fold(0.0, |m: f64, x| m.max(x.abs()))
            / (noise.iter().map(|x| x * x).sum::<f64>() / 1280.0).sqrt()
    };
    let known = Request::decode(&asked(0, 1).1).unwrap();
    let guess = |x| Birth::of(&Request { salts: salts(x).to_vec(), ..known.clone() }, &[]);
    let tried = (0..600).map(|x| (far(&Source::new(&group, guess(x)).unwrap()), x));
    let best = tried.max_by(|a, b| a.0.total_cmp(&b.0)).unwrap().1;
    let [seen, hidden] = [1, 2].map(|coins| asked(best, coins).0.source);
    let reach = [far(&seen), far(&hidden)];
    assert!(reach[0] > 4.5 && reach[1] < 4.0, "{reach:?}");
    assert!(r.dealt_on(&seen, &[0], &mut |_, _, _| {}).0.is_ok());
}
