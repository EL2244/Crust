//! Batches of Nunatak on cores among 2f + 1 holders, in three stages. The last f + 1 holders sign.
use crate::link::{self, Hit, Process, Record};
use crate::{each, residues};
use harness::seed::fixed;
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use nunatak_cores::batch::Watch;
use nunatak_cores::import::{keep, split, take};
use nunatak_cores::items::{Name, Order, Seen, held};
use nunatak_cores::key::{Group, Share};
use nunatak_cores::layout::{Layout, Origin};
use nunatak_cores::party::{NEXT, REPLY, START};
use nunatak_cores::profile::{Form, G, NONCE, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Approval, Party};
use seed_engine::hash::Digest;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::Request;
use seed_engine::{Set, wire};

const BLOCK: usize = 512;

/// The lane of a number, and a row with its right side.
type Equation = (usize, Vec<u32>);

/// The form, f, whether each attempt has new blocks, the dealer with a copy and the cheaters.
pub type Setting = (Form, usize, &'static [bool], usize, &'static [usize]);

/// The settings of the report. All nonces are new, and blocks that are not new come from an earlier batch. In the last
/// setting the copy and the cheaters fix no sum of lines.
pub const SETTINGS: [Setting; 13] = [
    (Form::Coarse, 1, &[true], 0, &[1]),
    (Form::Exact, 2, &[true], 1, &[0, 4]),
    (Form::Coarse, 3, &[true], 0, &[2, 4, 6]),
    (Form::Coarse, 4, &[true; 2], 2, &[0, 1, 3, 6]),
    (Form::Exact, 4, &[true; 2], 3, &[0, 4, 5, 6]),
    (Form::Coarse, 6, &[true; 2], 9, &[0, 2, 6, 7, 8, 10]),
    (Form::Coarse, 8, &[true; 2], 5, &[2, 3, 6, 7, 8, 9, 12, 13]),
    (Form::Coarse, 6, &[true; 4], 0, &[3, 4, 5, 6, 7, 10]),
    (Form::Coarse, 1, &[false], 0, &[1]),
    (Form::Exact, 2, &[false], 1, &[0, 4]),
    (Form::Coarse, 4, &[true, false], 2, &[0, 1, 3, 6]),
    (Form::Coarse, 6, &[true, true, false, false], 0, &[3, 4, 5, 6, 7, 10]),
    (Form::Coarse, 4, &[true; 2], 2, &[0, 1, 3, 4]),
];

/// An honest batch, with the replies to Verdict.
struct Batch {
    layout: Layout,
    record: Record,
    last: Vec<Vec<u8>>,
    seen: Seen,
}

struct World {
    p: Profile,
    keys: Vec<Vec<u8>>,
    shares: Vec<Vec<u8>>,
    group: Group,
    before: Option<Batch>,
    batch: Batch,
}

fn party(keys: &[u8], share: &[u8], signers: Set) -> Party {
    let mut x = Party::new(Share::decode(share).unwrap(), link::read(keys)).unwrap();
    x.admit_sets(&[signers]);
    x
}

/// Batch number i, which may carry blocks of the batch with this name.
fn batch(parties: &mut [Party], keys: &Keys, order: &Order, (i, rids): (u64, &[Digest])) -> Batch {
    let (group, all) = (parties[0].group().clone(), (1 << parties.len()) - 1);
    let salt = |x: &mut Party| x.salt(&fixed("salt", i), &[]).unwrap()[..].try_into().unwrap();
    let (salts, body) = (parties.iter_mut().map(salt).collect(), order.encode());
    let request = Request { kid: group.kid, setup: keys.name, preparers: all, outsiders: 0, body, salts };
    let mut watch = Watch::new(&group, &keys.terms, &request, order, rids, &[]).unwrap();
    let (layout, plan) = Layout::new(&group.profile, &keys.terms, all, order).unwrap();
    let join = |x: &mut Party| x.join(&fixed("masks", i), &request.encode()).unwrap();
    let (mut sent, mut replies) = (vec![parties.iter_mut().map(join).collect::<Vec<_>>()], Vec::new());
    for r in 0..=plan.rounds() {
        replies.push(watch.round(&sent[r]).unwrap());
        sent.push(parties.iter_mut().zip(&replies[r]).map(|(x, y)| x.step(y).unwrap()).collect());
    }
    let last = watch.round(sent.last().unwrap()).unwrap();
    parties.iter_mut().zip(&last).for_each(|(x, y)| x.verdict(y).unwrap());
    let new = [0, 1].iter().filter_map(|&side| layout.slots[0].new_items(side).as_ref());
    let ties = new.flat_map(|x| (0..x.inputs.len()).map(|i| (layout.roles.order[i], x.xi[i]))).collect();
    let record = Record { plan, request, held: held(rids, &[]), sent, replies, ties };
    Batch { layout, record, last, seen: watch.seen(&group).unwrap() }
}

/// An imported key on a dealt set-up, one or two honest batches, and all parties after these.
fn world(p: Profile, new: &[bool]) -> (World, Vec<Party>) {
    let (kems, holders) = link::holders(p.n);
    let terms = Terms { n: p.n, f: p.f, holders, long: Long::Aes, slots: 1 };
    let keys = link::stores(&terms, p.sealed, "nunatak");
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &fixed("key", 0), &mut pk, &mut sk));
    let (first, signers) = (link::read(&keys[0]), ((1 << p.n) - 1) >> p.f << p.f);
    let dealt = split(&p, &terms, (&kems, &[9; 64], &first.name), &keep(&sk), &fixed("split", 0)).unwrap();
    let share = |j: usize| {
        let k = link::read(&keys[j]);
        let share = take(&p, (&[9; 64], &[]), (&k, Some(link::DEALER), &kems), &pk, &dealt[j], &[3; 32]);
        share.unwrap().encode().to_vec()
    };
    let shares: Vec<_> = (0..p.n).map(share).collect();
    let mut parties: Vec<_> = (0..p.n).map(|j| party(&keys[j], &shares[j], signers)).collect();
    let mut order = Order { signers, approvers: 0, attempts: vec![vec![None; 4]; new.len()] };
    let (mut now, mut before) = (batch(&mut parties, &first, &order, (0, &[])), None);
    if new.contains(&false) {
        for (k, s) in (0..new.len()).filter(|&k| !new[k]).flat_map(|k| [(k, 1), (k, 2), (k, 3)]) {
            order.attempts[k][s] = Some(Name { batch: now.seen.digest, index: 4 * k + s });
        }
        let next = batch(&mut parties, &first, &order, (1, &[now.record.rid()]));
        before = Some(std::mem::replace(&mut now, next));
    }
    (World { p, keys, shares, group: parties[0].group().clone(), before, batch: now }, parties)
}

impl World {
    /// The new process first replays the batch of the carried blocks.
    fn again(&self, j: usize) -> Process {
        let mut x = party(&self.keys[j], &self.shares[j], self.batch.layout.roles.signers);
        let join = |x: &mut Party, b: &Batch, i| {
            x.salt(&fixed("salt", i), &[]).unwrap();
            x.join(&fixed("masks", i), &b.record.request.encode()).unwrap();
        };
        if let Some(b) = &self.before {
            join(&mut x, b, 0);
            b.record.replies.iter().for_each(|r| drop(x.step(&r[j]).unwrap()));
            x.verdict(&b.last[j]).unwrap();
        }
        join(&mut x, &self.batch, self.before.is_some() as u64);
        Box::new(move |reply| x.step(reply))
    }

    /// The signers open blocks and nonce of attempt k on one approval, after replies to the blocks that the
    /// coordinator makes up. It gives the challenge and the sums, those of the nonce first.
    fn opening(&self, signers: &mut [Party], k: usize) -> (Poly, Vec<u32>) {
        let (a, limits) = (Approval::new(&self.group, b"", b"m").unwrap(), Limits::new(&self.group));
        let entry = |kind, reply: &[u8]| [&[kind], &self.batch.seen.digest[..8], &[k as u8], reply].concat();
        let on = |reply: &[u8]| [entry(REPLY, reply), entry(NEXT, &[])].concat();
        let mut ask = |e: Vec<u8>| signers.iter_mut().map(|x| x.sign(&a, &e).unwrap()).collect::<Vec<_>>();
        let add = |all: Vec<Vec<u8>>, n| {
            let terms: Vec<_> =
                all.iter().map(|m| wire::take_residues(&m[..wire::bytes(n, 23)], n).unwrap()).collect();
            (0..n).map(|l| terms.iter().fold(0, |s, x| ring::add(s, x[l]))).collect::<Vec<_>>()
        };
        let tops = ask(entry(START, &[]));
        let mut reply: Vec<_> = (0..tops[0].len()).map(|i| tops.iter().fold(0, |s, m| s ^ m[i])).collect();
        let mu = mldsa::hash::mu(self.group.tr(), b"", b"m").unwrap();
        let (mut view, mut blocks) = (View::new(&limits, &self.batch.seen.attempts[k].1, &mu), Vec::new());
        assert!(!self.batch.seen.attempts[k].0 && view.take(&limits, 0, &reply).unwrap());
        for s in 0..3 {
            blocks.extend(add(ask(on(&reply)), BLOCK));
            let made = (BLOCK * s..BLOCK * (s + 1)).map(|l| ring::sub(8 * G as u32, view.low_part(l) as u32));
            reply.clear();
            wire::put_values(&mut reply, &made.collect::<Vec<_>>(), 23);
        }
        (view.c, [add(ask(on(&reply)), NONCE), blocks].concat())
    }

    /// What s_1 adds to an opening, 8 c s_1 and 16 c A s_1, for each unit vector, and then -16 c t.
    fn images(&self, c: &Poly) -> Vec<Vec<u32>> {
        let times =
            |v: &[Poly], by| v.iter().flat_map(|x| ring::multiply(c, x)).map(|y| ring::mul(y, by)).collect();
        let column = |m: usize| {
            let (mut unit, mut image) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[m / 256][m % 256] = 1;
            self.group.matrix().times(&unit, &mut image);
            [times(&unit, 8), times(&image, 16)].concat()
        };
        (0..NONCE).map(column).chain([[vec![0; NONCE], times(self.group.t(), Q - 16)].concat()]).collect()
    }

    /// Equations on s_1 from one opening of each new item, if the copy and the cheaters fix a sum of lines. Each lacks
    /// the term of the copy, and comes with the lane of its number. The factor of these numbers comes first.
    fn equations(&self, hit: &Hit, signers: &mut [Party]) -> Option<(u32, Vec<Equation>)> {
        let (e, layout) = (self.p.chain().matrix().0, &self.batch.layout);
        let order = &layout.roles.order;
        let known = |&i: &usize| e.len() == 1 || order[i] == hit.me || hit.cheaters.contains(&order[i]);
        let a = lines(&e, &(0..e[0].len()).filter(|i| !known(i)).collect::<Vec<_>>())?;
        let factor =
            |i: usize| (0..a.len()).fold(0, |s, l| ring::add(s, ring::mul(a[l], ring::from_signed(e[l][i]))));
        let keys: Vec<_> = hit.cheaters.iter().map(|&c| link::read(&self.keys[c])).collect();
        let mut others = vec![0; hit.count()];
        for i in (0..e[0].len()).filter(|i| known(i) && order[*i] != hit.me) {
            let run = hit.record.drawn(link::pooled(&keys, order[i]));
            let new = [0, 1].iter().filter_map(|&side| layout.slots[0].new_items(side).as_ref());
            let all = new.flat_map(|x| run.known_residues(x.xi[i]));
            others.iter_mut().zip(all).for_each(|(x, y)| *x = ring::add(*x, ring::mul(factor(i), *y)));
        }
        let (count, mut out) = (layout.from.len(), Vec::new());
        for k in 0..count {
            let (c, sums) = self.opening(signers, k);
            let images = self.images(&c);
            for part in 0..4 {
                let Origin::New(x) = layout.from[k][part] else { continue };
                let (from, n, first) = match part {
                    0 => (0, NONCE, 0),
                    _ => (NONCE + BLOCK * (part - 1), BLOCK, count * self.p.groups(NONCE)),
                };
                let size = self.p.groups(n);
                let read = |g| (0..a.len()).filter(|&l| a[l] != 0).map(move |l| (l, l * size + g));
                for g in (0..size).filter(|&g| read(g).all(|x| x.1 < n)) {
                    let sum =
                        |v: &Vec<u32>| read(g).fold(0, |s, x| ring::add(s, ring::mul(a[x.0], v[from + x.1])));
                    let (mut row, lane): (Vec<_>, _) =
                        (images.iter().map(sum).collect(), first + x * size + g);
                    row[NONCE] = ring::sub(sum(&sums), ring::add(row[NONCE], others[lane]));
                    out.push((lane, row));
                }
            }
        }
        Some((factor(order.iter().position(|&j| j == hit.me).unwrap()), out))
    }
}

/// Factors for the lines whose sum reads none of these summands, if this sum is unique up to a factor.
fn lines(e: &[Vec<i32>], hidden: &[usize]) -> Option<Vec<u32>> {
    (0..e.len()).find_map(|i| {
        let row = |&j: &usize| (0..e.len()).filter(|&l| l != i).map(move |l| e[l][j]).chain([-e[i][j]]);
        let rows: Vec<Vec<_>> = hidden.iter().map(|j| row(j).map(ring::from_signed).collect()).collect();
        let mut a = if rows.is_empty() { Vec::new() } else { residues::solve(rows)? };
        a.insert(i, 1);
        Some(a)
    })
}

fn name(p: &Profile, new: &[bool], hit: &Hit) -> String {
    let (form, blocks) =
        (if p.form == Form::Exact { "exact" } else { "coarse" }, 3 * new.iter().filter(|x| **x).count());
    let row = format!("{form}, {} of {}, new nonces {}, new blocks {blocks}", p.t(), p.n, new.len());
    format!("{row}, copy of {}, cheaters {:?}", hit.me, hit.cheaters)
}

/// The numbers in three ways, and the key from one opening of each attempt.
pub fn play(&(form, f, new, me, cheaters): &Setting) -> String {
    let (w, mut parties) = world(Profile::row(form, f, 2 * f + 1, 3).unwrap(), new);
    let hit = Hit { record: &w.batch.record, me, cheaters, again: &|j| w.again(j) };
    let (line, [a, b, c], _) = hit.three_ways(&w.keys[me]);
    let line = format!("{}: {line}", name(&w.p, new, &hit));
    let Some((factor, rows)) = w.equations(&hit, &mut parties[f..]) else {
        return line + ". No sum of lines reads only these dealers, so the play ends";
    };
    let key = |x: &Option<Vec<u32>>| {
        let whole = |(lane, row): &Equation| {
            let mut row = row.clone();
            row[NONCE] = ring::sub(row[NONCE], ring::mul(factor, x.as_ref()?[*lane]));
            Some(row)
        };
        let s1 = rows.iter().map(whole).collect::<Option<_>>().and_then(residues::solve);
        s1.is_some_and(|s| residues::forges(w.group.pk(), w.group.matrix(), w.group.t(), s.as_chunks().0))
    };
    let keys = each(&[a, b, c, Some(vec![0; hit.count()])], key);
    format!("{line}. Key {:?}, and with no resumption {}", &keys[..3], keys[3])
}

/// The forms and the cheaters of the plays on seals. In the last one no guard is good.
pub const SEALS: [(bool, &[usize]); 3] = [(false, &[1, 2]), (true, &[1, 2]), (true, &[2, 3, 4])];

/// The equations of four resumptions on each coin that hold on the true values.
pub fn seals(&(sealed, cheaters): &(bool, &[usize])) -> String {
    let p = Profile::row(Form::Coarse, 2, 5, 3).unwrap();
    let w = world(if sealed { p.with_seals() } else { p }, &[true]).0;
    let hit = Hit { record: &w.batch.record, me: 0, cheaters, again: &|j| w.again(j) };
    format!("{}, {}", name(&p, &[true], &hit), hit.holding(&w.keys[0]))
}
