//! Copies of a ready batch: the six rounds of majority Moulin and the four rounds of helped Moulin.
use crate::world::{Helped, Made, Party, Record, Round, World, each, message, ready};
use mldsa::encode::sig_decode;
use mldsa::ring::{from_signed, multiply};
use mldsa::{Poly, Set, sample};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::{Digest, hash};
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_core::statistic::admitted;
use moulin_helped::coordinator::{FourRounds, Prepared};
use moulin_helped::deposit::{LONG, Ready, SHORT};
use moulin_helped::short::Short;
use moulin_majority::Abort;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{Task, counted};
use moulin_majority::coordinator::{Online, Turn};
use moulin_majority::prepare::placed;
use moulin_majority::sealed::Prepare;
use moulin_majority::sign::{Attempt, Batch, challenge};
use moulin_majority::suite::{PAD, SIGN_ECHO, VIEW};
use moulin_majority::wire::{Reply, Route, TAG};
use resets::Forgery;
use resets::algebra::{forge, from_responses, minus};

/// The message M' of FIPS 204 under the empty context.
fn framed(message: &[u8]) -> Vec<u8> {
    [&[0, 0], message].concat()
}

/// An online phase on all attempts of a batch, with the part of each response that the coordinator knows before.
pub struct Phase {
    pub rounds: Vec<Round>,
    pub signatures: Vec<Vec<u8>>,
    public: Vec<[Poly; 5]>,
}

fn polys(x: &[Fq]) -> [Poly; 5] {
    std::array::from_fn(|k| std::array::from_fn(|i| x[256 * k + i].value()))
}

/// The public parts by attempt, with zeros at a void one.
fn public(desk: &Batch) -> Vec<[Poly; 5]> {
    desk.attempts.iter().map(|a| a.as_ref().map_or([[0; 256]; 5], |a| polys(&a.public))).collect()
}

/// The six rounds under an honest coordinator.
pub fn six(made: &mut Made<Prepare>, m: &[u8]) -> Phase {
    let (set, left, m) = (made.record.task.group.old.clone(), made.desk.left(), framed(m));
    let public = public(&made.desk);
    let (mut desk, request) = Online::start(&mut made.desk, &set, &left, &m).unwrap();
    let (mut all, mut sent): (Vec<_>, Vec<_>) =
        made.held.iter_mut().map(|b| b.sign(&request, &m).unwrap()).unzip();
    let mut rounds = Vec::new();
    loop {
        let fields = desk.channel().fields().to_vec();
        match desk.round(&made.desk, &Vec::from_iter(sent.iter().cloned().map(Some))).ok().unwrap() {
            Turn::Done(signatures, reply) => {
                rounds.push(Round { fields, sent, reply, wire: vec![] });
                return Phase { rounds, signatures, public };
            }
            Turn::Reply(reply) => {
                let step = |(i, p): (usize, &mut moulin_majority::sign::Signing)| {
                    p.round(&made.held[i], &reply.to(i))
                };
                let next = all.iter_mut().enumerate().map(step).map(|s| message(&s.unwrap())).collect();
                rounds.push(Round { fields, sent: std::mem::replace(&mut sent, next), reply, wire: vec![] });
            }
        }
    }
}

/// A forgery from some pair of signatures, if one comes. The coordinator takes the public parts off the responses, so
/// that it is enough if the masks of two attempts with one number are equal.
pub fn from_pairs(w: &World, one: &Phase, two: &Phase) -> Option<Forgery> {
    assert!(!one.signatures.is_empty() && !two.signatures.is_empty());
    let secret = |phase: &Phase, k: usize| {
        let part = |sig: &Vec<u8>| {
            let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
            assert!(sig_decode(Set::MlDsa65, sig, &mut z, &mut h));
            let z: [Poly; 5] = std::array::from_fn(|i| minus(&z[i], &phase.public[k][i]));
            (z, sample::challenge(Set::MlDsa65, sig))
        };
        Vec::from_iter(phase.signatures.iter().map(part))
    };
    let pair = |k| {
        let (one, two) = (secret(one, k), secret(two, k));
        one.iter().find_map(|(z, c)| two.iter().find_map(|(y, d)| from_responses(z, c, y, d)))
    };
    forge(w.on.key.bytes(), &(0..one.public.len()).find_map(pair)?)
}

/// The copy of a holder's ready batch.
fn copy<P: Party>(w: &World, record: &Record, me: usize) -> P::Ready {
    ready(w.branch::<P>(record, &[(me, 0)], record.rounds.len(), |_, _| {}).unwrap().steps.remove(0)).unwrap()
}

/// Adds 1 to value i of the vector of this form that starts at a byte.
fn bump(bytes: &mut [u8], start: usize, form: Vector, i: usize) {
    let mut x = form.read_words(&bytes[start..start + form.len()]);
    x[i] = (x[i] + 1) % form.modulus;
    let mut out = Vec::new();
    form.write_words(&mut out, &x);
    bytes[start..start + form.len()].copy_from_slice(&out);
}

/// Single lies to a copy of a ready batch in the six rounds: another message, other attempts, and in each reply a changed entry or
/// symbol of each other party, which the corrupt party tags anew if it is its own. The last runs have no lie. It gives for each
/// run the reply that the copy refused, or 6. Until then the copy repeats its messages.
pub fn sweep_six(w: &World, record: &Record, truth: &Phase, me: usize, corrupt: usize) -> Vec<usize> {
    let others = Vec::from_iter((0..w.shares.len()).filter(|&i| i != me));
    let one = |&(at, k): &(usize, usize)| {
        let mut batch = copy::<Prepare>(w, record, me);
        let left = batch.left().split_off(usize::from((at, k) == (0, 1)));
        let m = framed(if (at, k) == (0, 0) { b"two" } else { b"one" });
        let mut tags = keys_of(w, &record.task, corrupt);
        tags.view = batch.ch.branch(&counted(&left), &m, &[]).view;
        let mut party = batch.sign(&batch.request(&left, &m, &[]), &m).unwrap().0;
        for r in 1..6 {
            let Round { fields, reply, .. } = &truth.rounds[r - 1];
            let (f, mut common, mut own) = (&fields[0], reply.common.clone(), reply.private[me].clone());
            let (size, piece) = (len(&f.entry[0]), own.len() / others.len());
            if r == at && f.route == Route::Spread {
                bump(&mut own, piece * k, Vector::values_q(8 * (piece - TAG) / 23), 1);
            } else if r == at && size > 0 {
                bump(&mut common, size * others[k], f.entry[0][0], 0);
            } else if r == at {
                own[piece * k] ^= 1;
            }
            let c = others.iter().position(|&i| i == corrupt).unwrap();
            let (row, tag) = own[piece * c..piece * (c + 1)].split_at_mut(piece - TAG);
            let x =
                if f.route == Route::Spread { row } else { &common[size * corrupt..size * (corrupt + 1)] };
            if size > 0 || r != at {
                tag.copy_from_slice(&tags.tag(&f.name, corrupt, me, x));
            }
            tags.view = hash(VIEW, &[&tags.view, &common]);
            let Ok(step) = party.round(&batch, &Reply { common, private: vec![own] }.to(0)) else { return r };
            assert!(message(&step) == truth.rounds[r].sent[me]);
        }
        6
    };
    each(&Vec::from_iter((0..7).flat_map(|r| (0..others.len()).map(move |k| (r, k)))), one)
}

type Values = (Vec<Fp>, Vec<Fq>);

/// The values mod P and mod q of a message or reply in round r of the four, among three signers.
fn cut(r: usize, bytes: &[u8]) -> Values {
    let [p, q] = [[0, 1_536], [1, 8], [4, 24], [1_280, 0]][r - 1];
    let fits = |k: &usize| len(&[Vector::values(p * k), Vector::values_q(q * k)]) == bytes.len();
    let at = Vector::values(p * (0..33).find(fits).unwrap()).len();
    (read_values(&bytes[..at]), read_values(&bytes[at..]))
}

fn reply((p, q): &Values) -> Reply {
    Reply { common: [write_values(p), write_values(q)].concat(), private: vec![] }
}

fn plus<F: Scalar>(a: &[F], b: &[F], sign: i64) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a + F::small(sign) * b).collect()
}

fn sum(r: usize, sent: &[Vec<u8>]) -> Values {
    sent.iter().map(|m| cut(r, m)).reduce(|a, b| (plus(&a.0, &b.0, 1), plus(&a.1, &b.1, 1))).unwrap()
}

/// The signers at places 0 to 2 of a ready batch, after their first messages in the four rounds on all attempts.
fn signers(held: &mut [Ready], m: &[u8]) -> (Vec<Short>, Vec<Vec<u8>>) {
    let request = held[0].batch().request(&held[0].batch().left(), m, &[SHORT]);
    held.iter_mut().take(3).map(|ready| ready.sign_short(&request, m).unwrap()).unzip()
}

fn answers(all: &mut [Short], held: &mut [Ready], reply: &Reply) -> Vec<Vec<u8>> {
    all.iter_mut().zip(held).map(|(p, ready)| message(&p.round(ready, &reply.shared()).unwrap())).collect()
}

/// The four rounds under an honest coordinator, on a batch in which the listed places draw anew.
pub fn four(w: &World, task: &Task, m: &[u8], fresh: &[usize]) -> (Record, Phase) {
    let (Made { record, desk, mut held, last }, m) = (w.honest::<Helped>(task, fresh), framed(m));
    let (left, public) = (desk.left(), public(&desk));
    let mut ready = Prepared::on(desk, &record.task).collect(&last).ok().unwrap();
    let mut desk = FourRounds::start(&mut ready, &task.group.old, &left, &m).unwrap().0;
    let ((mut all, mut sent), mut rounds) = (signers(&mut held, &m), Vec::new());
    loop {
        let heard = Vec::from_iter((0..task.group.size()).map(|i| sent.get(i).cloned()));
        match desk.round(&ready, &heard).ok().unwrap() {
            Turn::Done(signatures, reply) => {
                rounds.push(Round { sent, reply, ..Round::default() });
                return (record, Phase { rounds, signatures, public });
            }
            Turn::Reply(reply) => {
                let next = answers(&mut all, &mut held, &reply);
                rounds.push(Round { sent: std::mem::replace(&mut sent, next), reply, ..Round::default() });
            }
        }
    }
}

/// The signer at place 2 when the four rounds run again.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Third {
    /// A copy, as the other two are.
    Copied,
    /// A good signer, whose messages can only be replayed.
    Good,
    /// The control of the replay: the same messages, under pair keys that are known.
    Known,
}

/// The channel that the pair keys of a place give.
fn keys_of(w: &World, task: &Task, place: usize) -> Channel {
    Channel::new(task.group.clone(), place, placed(&w.shares[place], &task.group))
}

/// The values of place 2 with the pad of one context taken off, and the pad of another put on.
fn padded_anew<F: Scalar>(ch: &Channel, [old, new]: &[Digest; 2], x: &[F]) -> Vec<F> {
    let (mut off, mut x) = (vec![F::ZERO; x.len()], x.to_vec());
    ch.mask(PAD, old, &[0, 1, 2], &mut off);
    ch.mask(PAD, new, &[0, 1, 2], &mut x);
    plus(&x, &off, -1)
}

/// Copies of a ready batch meet other challenges than in the old phase on "one": by a second message and the true w, or
/// by the same message and a false w. The old replies on the error in w and on the errors in v and b then pass each
/// test, and the responses move by (c - c') times the shares of those who answer. Beside replayed messages two signers
/// answer, and the shares of both helpers, who are corrupt, complete the key. It gives whether these two withheld their
/// responses, and a forgery if one comes.
pub fn other_challenges(
    w: &World,
    task: &Task,
    old: &Phase,
    m: &[u8],
    third: Third,
) -> (bool, Option<Forgery>) {
    let (old, first, m) = (&old.rounds, framed(b"one"), framed(m));
    let Made { desk, mut held, .. } = w.honest::<Helped>(task, &[]);
    let (mut all, mut sent) = signers(&mut held, &m);
    let true_w = cut(1, &old[0].reply.common).1;
    let told_w =
        Vec::from_iter(true_w.iter().map(|&x| x + Fq::from_i64(if m == first { 1 << 19 } else { 0 })));
    let mut views = [&first, &m].map(|m| desk.ch.branch(&counted(&desk.left()), m, &[SHORT]).view);
    for r in 1..4 {
        let (new, before) = (sum(r, &sent), cut(r, &old[r - 1].reply.common));
        // The coordinator's own share of the verdicts reads no reply.
        let verdicts = || plus(&plus(&before.1, &sum(r, &old[r - 1].sent).1, -1), &new.1, 1);
        let told = reply(&match r {
            1 => (vec![], told_w.clone()),
            2 => (new.0, before.1),
            _ => (before.0.clone(), verdicts()),
        });
        sent = answers(&mut all, &mut held, &told);
        views = [
            turned(&desk, r, &views[0], &first, &old[r - 1].reply.common),
            turned(&desk, r, &views[1], &m, &told.common),
        ];
        let ((p, q), ch) = (cut(r + 1, &old[r].sent[2]), keys_of(w, task, 2));
        match third {
            Third::Copied => {}
            Third::Good => sent[2] = old[r].sent[2].clone(),
            Third::Known => {
                sent[2] = reply(&(padded_anew(&ch, &views, &p), padded_anew(&ch, &views, &q))).common;
            }
        }
    }
    // For f of degree 2, the signers at points 1 and 2 add 3 f(1) - 3 f(2), and 9 f(0) is 10 times that, plus
    // 15 f(4) - 6 f(5).
    let weights = if third == Third::Copied { [9, 0, 0] } else { [10, 15, -6] };
    let [a, x, y] = weights.map(|k| Fq::from_i64(k) * Fq::from_i64(9).inv());
    let helpers = w.shares[3].mod_q.iter().zip(w.shares[4].mod_q.iter());
    let helpers = polys(&Vec::from_iter(helpers.map(|(&s, &t)| x * s + y * t)));
    let moved = plus(&sum(4, &old[3].sent).0, &sum(4, &sent).0, -1);
    let moved = Vec::from_iter(moved.iter().map(|z| a * Fq::from_i64(z.centred())));
    let c = |m: &[u8], at: &Attempt, w: &[Fq]| {
        Some(challenge(&desk, &desk.key.mu(m), at, w)?.c.map(|x| from_signed(x as i32)))
    };
    let both = desk.attempts.iter().flatten().zip(true_w.chunks(1_536).zip(told_w.chunks(1_536)));
    let s1 = both.zip(moved.chunks(1_280)).find_map(|((at, (x, y)), d)| {
        let (c, e) = (c(&first, at, x)?, c(&m, at, y)?);
        from_responses(&polys(d), &c, &helpers.map(|h| multiply(&h, &minus(&e, &c))), &e)
    });
    (sent[..2].iter().flatten().all(|&x| x == 0), s1.and_then(|s1| forge(w.on.key.bytes(), &s1)))
}

/// The public values that the pad after reply r reads, beside the last context and the reply.
fn facts(desk: &Batch, r: usize, m: &[u8], common: &[u8]) -> Vec<u8> {
    let ((p, q), mu, mut out) = (cut(r, common), desk.key.mu(m), Vec::new());
    if r == 1 {
        for ((number, a), w) in
            desk.left().into_iter().zip(desk.attempts.iter().flatten()).zip(q.chunks(1_536))
        {
            let Some(pick) = challenge(desk, &mu, a, w) else { continue };
            out.extend([number].into_iter().chain(pick.c.map(|c| (c + 3) as u8 % 3)));
            out.extend(write_values(&Vec::from_iter(pick.cc[..128].iter().map(|&x| Fp::from_i64(x)))));
            out.extend(write_values(w));
        }
        return [out, write_values(&desk.difference)].concat();
    }
    let cells = p.iter().flat_map(|&v| admitted(&desk.params, v).map(u8::from)).chain(write_values(&q));
    [write_values(&p), if r == 2 { cells.collect() } else { out }].concat()
}

/// The context of the pads after reply r.
fn turned(desk: &Batch, r: usize, view: &Digest, m: &[u8], common: &[u8]) -> Digest {
    hash("m/1/mask", &[view, &facts(desk, r, m, common), common])
}

/// Takes the pads of the corrupt signers off values of place 0.
fn strip<F: Scalar>(w: &World, task: &Task, corrupt: &[usize], view: &Digest, x: &mut [F]) {
    corrupt.iter().for_each(|&c| keys_of(w, task, c).mask(PAD, view, &[0, c], x));
}

/// Single lies to a copy of the signer at place 0 in the four rounds: another message, and a changed value at eight
/// places of each reply. It gives the count of lies, of later messages, of those that the copy withheld, and of those in
/// which old values came back, with or without the pads of the corrupt signers.
pub fn sweep_four(w: &World, task: &Task, corrupt: &[usize]) -> [usize; 4] {
    let ((record, truth), desk) = (four(w, task, b"one", &[]), w.honest::<Helped>(task, &[]).desk);
    let run = |lie: Option<(usize, usize)>, m: &[u8]| {
        let (mut ready, m, mut out) = ([copy::<Helped>(w, &record, 0)], framed(m), Vec::new());
        let mut view = ready[0].batch().ch.branch(&counted(&ready[0].batch().left()), &m, &[SHORT]).view;
        let (mut party, mut sent) = signers(&mut ready, &m);
        for r in 1..5 {
            // In round 3 a signer sends zeros in place of its own verdict.
            let flat = |p: &[Fp], q: &[Fq]| {
                let q = (0..q.len()).filter(|k| r != 3 || k % 3 != 0).map(|k| q[k].value() as u64);
                Vec::from_iter(p.iter().map(|x| x.value()).chain(q))
            };
            let (mut p, mut q) = cut(r, &sent[0]);
            let raw = flat(&p, &q);
            strip(w, task, corrupt, &view, &mut p);
            strip(w, task, corrupt, &view, &mut q);
            out.push(([raw, flat(&p, &q)].concat(), sent[0].iter().all(|&x| x == 0)));
            if r < 4 {
                let (mut p, mut q) = cut(r, &truth.rounds[r - 1].reply.common);
                match lie.filter(|lie| lie.0 == r).map(|lie| lie.1 * (p.len() + q.len()) / 8) {
                    Some(at) if at < p.len() => p[at] = p[at] + Fp::ONE,
                    Some(at) => q[at - p.len()] = q[at - p.len()] + Fq::ONE,
                    None => {}
                }
                let told = reply(&(p, q));
                view = turned(&desk, r, &view, &m, &told.common);
                sent = answers(&mut party, &mut ready, &told);
            }
        }
        out
    };
    let (old, mut counts) = (run(None, b"one"), [0; 4]);
    let lies = (1..4).flat_map(|r| (0..8).map(move |at| (r, Some((r, at)), &b"one"[..])));
    for (r, seen) in each(&Vec::from_iter(lies.chain([(0, None, &b"two"[..])])), |x| (x.0, run(x.1, x.2))) {
        counts[0] += 1;
        for (new, old) in seen.iter().zip(&old).skip(r) {
            let back = new.0.iter().zip(&old.0).filter(|(a, b)| a == b).count();
            counts[1] += 1;
            counts[2] += usize::from(new.1);
            counts[3] += usize::from(!new.1 && back > new.0.len() >> 12);
        }
    }
    counts
}

/// A copy of the signer at place 0 gets a request for all attempts but the last, so each value stands at its old place.
/// It gives the count of values, and how many come back, with and without the pads of the corrupt signers.
pub fn fewer_attempts(w: &World, record: &Record, corrupt: &[usize]) -> [usize; 3] {
    let first = |fewer: usize| {
        let (mut ready, m) = (copy::<Helped>(w, record, 0), framed(b"one"));
        let mut left = ready.batch().left();
        left.truncate(left.len() - fewer);
        let view = ready.batch().ch.branch(&counted(&left), &m, &[SHORT]).view;
        let request = ready.batch().request(&left, &m, &[SHORT]);
        let raw = cut(1, &ready.sign_short(&request, &m).unwrap().1).1;
        let mut bare = raw.clone();
        strip(w, &record.task, corrupt, &view, &mut bare);
        [raw, bare]
    };
    let (old, new) = (first(0), first(1));
    let back = |k: usize| new[k].iter().zip(&old[k]).filter(|(a, b)| a == b).count();
    [new[0].len(), back(0), back(1)]
}

/// A copy of the holder at place 0 starts the six-round form on a second message. All other holders tag that request, but
/// for a good one, whose tag on the first message is replayed.
pub fn six_round_form(w: &World, record: &Record, good: Option<usize>) -> Result<(), Abort> {
    let (mut ready, m) = (copy::<Helped>(w, record, 0), framed(b"two"));
    let left = ready.batch().left();
    let tag = |j: usize| {
        let (mut ch, tagged) =
            (keys_of(w, &record.task, j), if good == Some(j) { framed(b"one") } else { m.clone() });
        ch.view = ready.batch().ch.branch(&counted(&left), &tagged, &[LONG]).view;
        ch.tag(SIGN_ECHO, j, 0, &[])
    };
    let tags = Reply { common: vec![], private: vec![(1..w.shares.len()).flat_map(tag).collect()] };
    let request = ready.batch().request(&left, &m, &[LONG]);
    let mut long = ready.sign_long(&request, &m).unwrap().0;
    long.round(&mut ready, &tags.to(0)).map(|_| ())
}
