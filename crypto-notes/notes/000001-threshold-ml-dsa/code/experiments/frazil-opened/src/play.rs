//! One run: a set-up, key generation, batches with twins, and lists on the crate's parties and coordinator.
use crate::clear::{self, Kit, Model, around, centred, scaled, signed};
use crate::tally::Tally;
use crate::{keys, twin};
use frazil::coordinator::{Schedule, Turn, xor};
use frazil::key::{CAPS, GROUP_BYTES, Group, Share};
use frazil::profile::{CIRCLE, Form, GAMMA, PLACES, Profile};
use frazil::view::{self, Name};
use frazil::{Approval, Coordinator, Party};
use harness::meter::Meter;
use harness::seed::Seeds;
use moulin_core::pick::OffsetTable;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::members;
use seed_engine::{Set, large, wire};
use std::collections::HashMap;

const Q: u64 = mldsa::Q as u64;

/// An attempt in the clear.
struct Attempt {
    x: Vec<i64>,
    u: Vec<u64>,
    gamma: Vec<u64>,
    w: Vec<u16>,
    d: Digest,
}

/// What the messages of a list show.
struct List {
    positions: Vec<(Name, Name)>,
    first: Digest,
    d: Digest,
    coin: Vec<u8>,
    challenges: Vec<[i64; 256]>,
    /// The numbers that the signers' terms add up to.
    numbers: Vec<Option<u64>>,
    opened: usize,
}

struct World {
    model: Model,
    seeds: Seeds,
    group: Group,
    table: OffsetTable,
    pk: Vec<u8>,
    parties: Vec<Party>,
    coordinator: Coordinator,
    signers: Set,
    /// The holders that have twins, with copies of their stores.
    panel: Set,
    twins: Vec<(Share, Keys)>,
    key: Vec<i64>,
    gamma: Vec<u64>,
    batches: Vec<Digest>,
    attempts: HashMap<(Digest, usize), Attempt>,
    kits: HashMap<(Digest, usize), Kit>,
    tally: Tally,
}

/// One thread for each job of two lists.
fn both<A: Send, B: Send, X: Send, Y: Send>(
    (a, first): (impl Iterator<Item = A>, impl Fn(A) -> X + Sync),
    (b, second): (impl Iterator<Item = B>, impl Fn(B) -> Y + Sync),
) -> (Vec<X>, Vec<Y>) {
    let (first, second, thread) = (&first, &second, || std::thread::Builder::new().stack_size(64 << 20));
    std::thread::scope(|s| {
        let a: Vec<_> = a.map(|x| thread().spawn_scoped(s, move || first(x)).unwrap()).collect();
        let b: Vec<_> = b.map(|x| thread().spawn_scoped(s, move || second(x)).unwrap()).collect();
        (
            a.into_iter().map(|x| x.join().unwrap()).collect(),
            b.into_iter().map(|x| x.join().unwrap()).collect(),
        )
    })
}

fn each<A: Send, X: Send>(a: impl Iterator<Item = A>, job: impl Fn(A) -> X + Sync) -> Vec<X> {
    both((a, job), (std::iter::empty(), |()| ())).0
}

/// The store with g_0 Gamma_1 to g_0 Gamma_127 moved, by the same amounts at all holders. A number then moves by about
/// this many nats up or down, since twice the root of the sum of the squares of (cc*)_i is near 66.
fn falsified(share: &Share, keys: &Keys, nats: f64) -> Share {
    let (mut b, model) = (share.encode().to_vec(), Model::new(&share.group().profile));
    let size = nats / 66.0 / model.circle * large::P as f64 * 12f64.sqrt();
    let moved = |i: usize| (((i * i * 89) % 127) as f64 / 126.0 - 0.5) * size * (i > 0) as u8 as f64;
    let point =
        |i: usize| (share.points().2[i] as i128 + moved(i) as i128).rem_euclid(large::P as i128) as u64;
    b.truncate(b.len() - wire::bytes(GAMMA, 49));
    wire::put_wide(&mut b, &(0..GAMMA).map(point).collect::<Vec<_>>(), 49);
    let at = GROUP_BYTES;
    let parts = [&b[..at], &b[at..at + 1], &b[at + 1..at + 33], &b[at + 97..], &keys.encode()];
    let digest = hash::digest("frazil/keys", &parts);
    b[at + 33..at + 97].copy_from_slice(&digest);
    Share::decode(&b).expect("a share")
}

/// The key and g_0 Gamma, from panels that hold all holders between them.
fn open_key(p: &Profile, shares: &[Share], t: &[u32], tally: &mut Tally) -> (Vec<i64>, Vec<u64>) {
    let open = |first: usize| {
        let panel = p.arc(first, p.f + 1);
        let (all, wide) = (members(panel), |x: &[u32]| x.iter().map(|&x| x as u64).collect::<Vec<_>>());
        let ring = |s: usize| clear::ring(p, (panel, s, p.held()), |i| &shares[all[i]].points().1[s]);
        let lane = |s: usize| clear::modulo(panel, s + 1, Q, |i| wide(&shares[all[i]].points().0[s]));
        let gamma = clear::modulo(panel, 0, large::P, |i| shares[all[i]].points().2.to_vec());
        ((0..p.slots).map(ring).collect::<Vec<_>>(), (0..p.lanes()).map(lane).collect::<Vec<_>>(), gamma)
    };
    let (rings, lanes, gamma) = open(0);
    let s: Vec<i64> = rings[0].0.iter().map(|&x| signed(x, p.held())).collect();
    let short: Vec<u32> = s.iter().map(|x| x.rem_euclid(Q as i64) as u32).collect();
    let (image, squares) = (view::times(shares[0].group(), &short[..PLACES[0]]), clear::star(&s, &s, 12));
    let mut good = (1..p.n.div_ceil(p.f + 1)).all(|k| open(k * (p.f + 1)) == open(0));
    good &= rings.iter().all(|x| x.1 && x.0 == rings[0].0) && s.iter().all(|x| x.abs() <= 4);
    good &= lanes.iter().all(|x| x.iter().zip(&short).all(|(a, b)| *a == *b as u64));
    good &= (0..PLACES[1]).all(|i| (image[i] + short[PLACES[0] + i]) % Q as u32 == t[i]);
    good &= squares[0] as u64 <= CAPS[0]
        && squares[1..GAMMA].iter().map(|x| x * x).sum::<i64>() as u64 <= CAPS[1];
    tally.note("key", good);
    let want = |i: usize| (squares[i] as i128 * p.factor() as i128).rem_euclid(large::P as i128) as u64;
    tally.note("key-gamma", (0..GAMMA).all(|i| gamma[i] == want(i)));
    (s, gamma)
}

/// The last entry of a message, after those that show, close or spend.
fn last_entry<'a>(p: &Profile, mut b: &'a [u8]) -> &'a [u8] {
    while b[0] >= view::SHOW {
        b = &b[if b[0] == view::SHOW {
            12 + view::key_bytes(p)
        } else {
            11 + (b[0] == view::SPEND) as usize
        }..];
    }
    b
}

impl World {
    fn new(p: &Profile, seed: u64, nats: f64, schedule: Schedule) -> World {
        let (seeds, mut m, mut tally) =
            (Seeds::Run(seed), Meter::new(p.n).with_long_steps(), Tally::default());
        let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long: Long::Aes, slots: p.slots };
        let on = keys::set_up(&mut m, &terms, seeds).expect("a set-up");
        let mut shares = keys::generate(&mut m, p, &on, seeds).expect("a key");
        if nats != 0.0 {
            shares = shares.iter().zip(&on.0).map(|(s, k)| falsified(s, k, nats)).collect();
        }
        let (group, bytes, mut t) = (shares[0].group().clone(), shares[0].group().encode(), [[0; 256]; 6]);
        let (rho, all) = bytes[GROUP_BYTES - 32 - 6 * 736..].split_at(32);
        t.as_flattened_mut().copy_from_slice(&wire::take_residues(all, PLACES[1]).unwrap());
        let (key, gamma) = open_key(p, &shares, t.as_flattened(), &mut tally);
        let mut pk = vec![0; mldsa::Set::MlDsa65.pk_len()];
        mldsa::sign::split_public(mldsa::Set::MlDsa65, rho.try_into().unwrap(), &mut t, &mut pk);
        let first = seed as usize % p.n;
        let (signers, panel) = (p.arc(first, p.t), p.arc(first + p.t - 1, p.f + 1));
        let copy = |j: usize| (Share::decode(&shares[j].encode()).unwrap(), keys::again(&on.0[j]));
        let twins: Vec<_> = members(panel).into_iter().map(copy).collect();
        let coordinator = Coordinator::new(&group, &on.0[0].terms, schedule).expect("a coordinator");
        let mut parties = each(shares.into_iter().zip(on.0), |(s, k)| Party::new(s, k).expect("they fit"));
        tally.note("long-spans", !crate::lab(&mut parties[0], &twins[0].1));
        let (model, batches, attempts, kits) = (Model::new(p), Vec::new(), HashMap::new(), HashMap::new());
        World {
            model,
            seeds,
            table: view::offsets(&group),
            group,
            pk,
            parties,
            coordinator,
            signers,
            panel,
            twins,
            key,
            gamma,
            batches,
            attempts,
            kits,
            tally,
        }
    }

    /// A batch with Commit, and then its items in the clear.
    fn batch(&mut self, size: usize) {
        let (seeds, number, panel) = (self.seeds, self.batches.len() as u64 + 1, members(self.panel));
        let (order, asks) = (self.coordinator.order(size, false), self.coordinator.ask());
        let fresh = |j: usize| seeds.get("salt", j, number);
        let salts = each(self.parties.iter_mut().enumerate(), |(j, p)| p.salt(&fresh(j), &asks[j]).unwrap());
        let request = self.coordinator.request(&order, &salts).expect("a request");
        let (mut sent, joined) = both(
            (self.parties.iter_mut(), |p: &mut Party| p.join(&request).expect("a join")),
            (panel.iter().zip(&self.twins), |(&j, own)| twin::Batch::join(own, &fresh(j), &request)),
        );
        let (mut work, mut again): (Vec<_>, Vec<_>) = joined.into_iter().unzip();
        let digest = loop {
            panel.iter().zip(&again).for_each(|(&j, x)| self.tally.note("twins", sent[j] == *x));
            let (replies, last) = self.coordinator.batch(&sent).expect("a round");
            let (parties, twins) = (self.parties.iter_mut().enumerate(), panel.iter().zip(&mut work));
            if last {
                let verdict =
                    |(j, p): (usize, &mut Party)| p.verdict(&seeds.get("noise", j, number), &replies[j]);
                sent = each(parties, verdict).into_iter().map(|x| x.expect("a pass")).collect();
                break twins.map(|(&j, b)| b.finish(&replies[j])).last().unwrap();
            }
            (sent, again) = both(
                (parties, |(j, p): (usize, &mut Party)| p.step(&replies[j]).expect("a step")),
                (twins.zip(&self.twins), |((&j, b), own): ((_, &mut twin::Batch), _)| {
                    b.step(own, &replies[j])
                }),
            );
        };
        let shown = self.coordinator.committed(&sent).expect("commitments");
        self.parties.iter_mut().for_each(|p| p.take(&shown).expect("a commitment"));
        self.batches.push(digest);
        self.tally.add("batches", size as f64);
        (0..work[0].coin.len()).for_each(|s| self.open_kits(&work, &digest, s));
        (0..work[0].x.len()).for_each(|s| self.open_attempts(&work, &digest, s));
    }

    fn open_kits(&mut self, work: &[twin::Batch], digest: &Digest, s: usize) {
        let (p, panel, wires) = (self.model.p, self.panel, &work[0].layout.kits[s]);
        let [o, low] = [0, 1].map(|k| clear::ring(&p, (panel, s, CIRCLE), |i| &work[i].coin[s][k]));
        let bits = |j: usize| clear::bits(&p, (panel, s), |i| work[i].run.bits(wires.verdicts[j]));
        let bits: Vec<_> = (0..p.cells()).map(bits).collect();
        let (m, shown, cell) =
            (p.modulus(), work[0].run.public_wide(wires.shown), 1 << (CIRCLE - p.cell_bits()));
        let masks = clear::modulo(panel, 0, m, |i| work[i].drawn.masks.clone());
        self.tally.note("formed", o.1 && low.1 && bits.iter().all(|x| x.1));
        for at in 0..o.0.len() {
            let (y, bits) = (s + at * p.slots, bits.iter().map(|x| (x.0[at / 64] >> (at % 64)) & 1 == 1));
            let mask = (masks[y] + scaled(shown[at], m, 1 << CIRCLE)) % m;
            let kit = Kit { mask, o: o.0[at], low: low.0[at], bits: bits.collect() };
            let (coin, t) = (kit.coin(&p), &mut self.tally);
            let fits = (0..p.cells()).all(|j| kit.bits[j] == (coin >= kit.threshold(&p, j)));
            t.note("kit-pattern", fits && kit.low < cell && kit.high(&p) >= 0);
            t.note("kit-pass", coin as f64 * self.model.nat() >= -self.model.aim.ln());
            t.add("kit-o", kit.o as f64 / (1 << CIRCLE) as f64);
            t.add("kit-low", kit.low as f64 / cell as f64);
            t.add("kit-high", kit.high(&p) as f64);
            let gap = (kit.o as i128 - kit.low as i128) * m as i128 - ((mask as i128) << CIRCLE);
            t.add("kit-mask", centred(gap, (m as i128) << CIRCLE) as f64 / m as f64);
            self.kits.insert((*digest, y), kit);
        }
    }

    fn open_attempts(&mut self, work: &[twin::Batch], digest: &Digest, s: usize) {
        let (p, panel, m, n) = (self.model.p, self.panel, self.model.p.modulus(), self.model.p.ring(0));
        let parts = [0, 1].map(|a| clear::ring(&p, (panel, s, p.ring(a)), |i| &work[i].x[s][a]));
        let (run, layout, squares) = (&work[0].run, &work[0].layout, clear::star(&self.key, &self.key, 12));
        for at in 0..parts[0].0.len() / PLACES[0] {
            let (y, t) = (s + at * p.slots, &mut self.tally);
            let part = |a: usize| {
                parts[a].0[PLACES[a] * at..][..PLACES[a]].iter().map(move |&x| signed(x, p.ring(a)))
            };
            let x: Vec<i64> = part(0).chain(part(1)).collect();
            let (first, second) = x.split_at(PLACES[0]);
            let ranged = first.iter().all(|x| x.abs() < 16) && second.iter().all(|x| x.abs() < 32);
            t.note("formed", parts[0].1 && parts[1].1 && ranged);
            let plus = |drawn: Vec<u64>, shown: &[u64], under: u64| -> Vec<u64> {
                drawn.iter().zip(shown).map(|(a, b)| (a + scaled(*b, m, under)) % m).collect()
            };
            let u = clear::modulo(panel, 0, m, |i| work[i].drawn.attempts[y].u.clone());
            let u = plus(u, &run.public_wide(layout.nonces[s].shown)[256 * at..], 1 << n);
            for (a, b) in u.iter().zip(clear::star(&x, &self.key, 2)) {
                let gap = centred(((*a as i128) << n) - b as i128 * m as i128, (m as i128) << n);
                t.add("nonce-u", gap as f64 / (1 << n) as f64);
            }
            let mut gamma = self.gamma.clone();
            if p.form == Form::Two {
                let drawn = clear::modulo(panel, 0, m, |i| work[i].drawn.attempts[y].scaled.clone());
                gamma = plus(drawn, run.public_wide(layout.gammas[y].1), large::P);
                for (a, b) in gamma.iter().zip(&squares) {
                    let (whole, m) = (large::P as i128, m as i128);
                    let gap = centred(*a as i128 * whole - (b * p.factor() as i64) as i128 * m, m * whole);
                    t.add("nonce-gamma", gap as f64 / whole as f64);
                }
            }
            let kept = self.coordinator.kept(&Name { batch: *digest, index: y }).expect("an attempt");
            let mu = clear::modulo(panel, 0, Q, |i| {
                work[i].drawn.attempts[y].mask.iter().map(|&x| x as u64).collect()
            });
            let wide: Vec<u32> = mu.iter().zip(&kept.e).map(|(a, b)| ((a + *b as u64) % Q) as u32).collect();
            let (image, step, q) = (view::times(&self.group, &wide), self.model.step, Q as f64);
            for i in 0..PLACES[0] {
                t.add("nonce-1", first[i] as f64);
                t.add("noise-1", around(wide[i] as f64 - step[0] * first[i] as f64, q));
            }
            for i in 0..PLACES[1] {
                let w = kept.w[i] as f64 * q / 16384.0 - image[i] as f64;
                t.add("nonce-2", second[i] as f64);
                t.add("noise-2", around(w - step[1] * second[i] as f64, q));
            }
            self.attempts.insert((*digest, y), Attempt { x, u, gamma, w: kept.w.clone(), d: kept.d });
        }
    }

    /// Reads a List.
    fn list(&self, b: &[u8], mu: &Digest) -> List {
        let (count, each) = (b[5] as usize, 1 + (self.model.p.form == Form::Three) as usize);
        let name = |item: &[u8]| {
            let short = &b[6 + 8 * item[0] as usize..][..8];
            let batch = *self.batches.iter().find(|x| x[..8] == *short).expect("a batch");
            Name { batch, index: item[1] as usize + 256 * item[2] as usize }
        };
        let names: Vec<_> = b[7 + 8 * count..].chunks(3).map(name).collect();
        let positions: Vec<_> = names[1..].chunks(each).map(|x| (x[0], x[each - 1])).collect();
        let d = |x: &(Name, Name)| (self.attempts[&(x.0.batch, x.0.index)].d, x.1);
        let digests: Vec<_> = positions.iter().map(d).collect();
        let first = view::list(&self.group, self.signers, mu, &names[0], &digests);
        let (coin, challenges, numbers) = (Vec::new(), Vec::new(), vec![None; positions.len()]);
        List { positions, first, d: first, coin, challenges, numbers, opened: 0 }
    }

    /// Reads a Step with its answers: the challenges that it fixes, and the numbers that the terms add up to.
    fn step(&mut self, list: &mut List, (b, mu): (&[u8], &Digest), answers: &[Vec<u8>]) {
        let (p, count, reply, named) = (self.model.p, b[11] as usize, &b[12..], list.challenges.len());
        if list.coin.is_empty() {
            list.coin = reply.to_vec();
        }
        let (keys, mut hashed) = ((&self.group, &self.table), Vec::new());
        for i in named..named + count {
            let name = list.positions[i].0;
            let w = &self.attempts[&(name.batch, name.index)].w;
            let picked = view::picked(keys, (mu, &list.coin, &list.first), i, w).expect("a pick");
            view::challenge(&picked.pick, &mut hashed);
            list.challenges.push(picked.pick.c);
        }
        list.d = view::step(&list.d, count, &hashed, reply);
        if p.form == Form::Three {
            let tail = |x: &Vec<u8>| large::take(&x[x.len() - wire::bytes(count, 49)..], count).unwrap();
            let terms: Vec<_> = answers.iter().map(tail).collect();
            for i in 0..count {
                list.numbers[named + i] = Some(terms.iter().fold(0, |s, x| large::add(s, x[i])));
                self.position(list, named + i);
            }
        } else if named == 0 {
            let term = |(l, j): (usize, usize)| {
                let mut head = answers[l][32 * p.t..][..4].to_vec();
                let chain = view::chain(&list.first, j, &xor(answers, 32 * l, 32));
                view::wrap(&list.d, 0, &chain, &mut head);
                u32::from_le_bytes(head.try_into().unwrap()) as u64
            };
            let sum: u64 = members(self.signers).into_iter().enumerate().map(term).sum();
            list.numbers[0] = Some(sum % p.modulus());
        }
    }

    /// The number of a position, as the signers' terms give it if they were read, with T(c) plus the mask.
    fn numbers(&self, list: &List, i: usize) -> (u64, u64, f64) {
        let ((a, k), m) = (list.positions[i], self.model.p.modulus());
        let (attempt, kit) = (&self.attempts[&(a.batch, a.index)], &self.kits[&(k.batch, k.index)]);
        let (t, squares) = clear::number(&list.challenges[i], &attempt.u, &attempt.gamma, m);
        (list.numbers[i].unwrap_or((t + kit.mask) % m), (t + kit.mask) % m, squares)
    }

    /// Compares the number of a position with the log-ratio, and its threshold with the level.
    fn position(&mut self, list: &List, i: usize) {
        let (model, (a, k), (v, twins, squares)) = (&self.model, list.positions[i], self.numbers(list, i));
        let (attempt, kit) = (&self.attempts[&(a.batch, a.index)], &self.kits[&(k.batch, k.index)]);
        let (p, m, c, t) = (&model.p, model.p.modulus(), &list.challenges[i], &mut self.tally);
        let turned: Vec<i64> = (0..256).map(|i| if i == 0 { -c[255] } else { c[i - 1] }).collect();
        let [theta, other] = [&c[..], &turned].map(|c| model.theta(&attempt.x, &self.key, c));
        let bare = centred(v as i128 - kit.mask as i128, m as i128) as f64 / m as f64 * model.circle;
        let sets = p.sets() as f64;
        let spread = if p.form == Form::Three {
            49.0 * (sets + 1.0) / 12.0
        } else {
            squares * (sets / 6.0 + 1.0 / 12.0)
        };
        if list.numbers[i].is_some() {
            t.note("number-twins", v == twins);
            t.add("number", bare + theta);
            t.add("number-model", spread * (model.circle / m as f64).powi(2));
            t.add("number-turned", (bare + other).abs());
        }
        let known =
            v as f64 / m as f64 * model.circle - (kit.o as f64 - kit.low as f64) * model.nat() + theta;
        let j = clear::cell(p, v, p.level);
        t.add("theta", theta);
        t.add("known", around(known, model.circle));
        t.add("over", kit.threshold(p, j) as f64 * model.nat() - model.level + theta);
        t.note("bit", kit.bits[j]);
    }

    /// Compares the verdict of a test with the coin and the threshold of its cell.
    fn tested(&mut self, list: &List, i: usize, passed: bool) {
        if self.model.p.form == Form::Two {
            self.position(list, i);
        }
        let (model, k, v) = (&self.model, list.positions[i].1, self.numbers(list, i).0);
        let (p, kit, t) = (&model.p, &self.kits[&(k.batch, k.index)], &mut self.tally);
        let lower = p.level - (0.1 / model.circle * 2f64.powi(40)) as u64;
        let [threshold, low] = [p.level, lower].map(|x| kit.threshold(p, clear::cell(p, v, x)));
        t.note("test", passed);
        t.add("test-chance", (-threshold as f64 * model.nat()).exp().min(1.0));
        t.note("verdict", passed == (kit.coin(p) >= threshold));
        t.note("verdict-low", passed == (kit.coin(p) >= low));
    }

    /// Signs a message, unless a batch is wanted first.
    fn sign(&mut self, message: &[u8], begun: bool) -> bool {
        let (p, signers, ids) = (self.model.p, self.signers, members(self.signers));
        let mu = mldsa::hash::mu(&mldsa::hash::tr(&self.pk), b"", message).unwrap();
        let c = &mut self.coordinator;
        let (mut turn, mut list) = (if begun { c.resume() } else { c.begin(signers, b"", message) }, None);
        loop {
            let (entries, new) = match turn.expect("a turn") {
                Turn::List(x) => (x, true),
                Turn::Step(x) => (x, false),
                Turn::Signed(sig) => {
                    self.tally.note("signature", harness::stock::verifies(&self.pk, b"", message, &sig));
                    return true;
                }
                Turn::Empty => return false,
            };
            let parties = self.parties.iter_mut().enumerate().filter(|x| ids.contains(&x.0)).zip(&entries);
            let approval = || Approval::new(&self.group, signers, b"", message).filter(|_| new);
            let answers = each(parties, |((_, party), b)| party.sign(approval(), b).expect("an answer"));
            let entry = last_entry(&p, &entries[0]);
            if new {
                list = Some(self.list(entry, &mu));
            }
            let (list, before) = (list.as_mut().unwrap(), self.coordinator.counts);
            if !new {
                self.step(list, (entry, &mu), &answers);
            }
            turn = self.coordinator.round(&answers);
            let (now, from) = (self.coordinator.counts, list.opened);
            list.opened += (now.tested - before.tested) as usize;
            for i in from..list.opened {
                self.tested(list, i, i + 1 == list.opened && now.passed > before.passed);
            }
        }
    }
}

/// Runs batches and lists as the crate's benchmark does, and at the end lists of any length. nats is the size of a
/// planted fault in Gamma, or zero. It shows the tally after each batch has been used.
pub fn play(p: &Profile, seed: u64, batches: usize, nats: f64, show: &mut dyn FnMut(&Tally)) -> Tally {
    let (width, size) =
        (3 + (p.form == Form::Two && p.n > 17) as usize, p.slots * (36.0 / p.slots as f64).round() as usize);
    let schedule = Schedule { width, ahead: width, length: 3 * width, least: 3 * width };
    let (mut w, mut message, mut begun) = (World::new(p, seed, nats, schedule), 0u64, false);
    for number in 0..=batches {
        if number < batches {
            w.batch(size);
        } else {
            w.coordinator.reschedule(Schedule { least: 1, ..schedule }).unwrap();
        }
        while w.sign(&message.to_le_bytes(), begun) {
            (message, begun) = (message + 1, false);
        }
        begun = true;
        show(&w.tally);
    }
    w.tally
}
