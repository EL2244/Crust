//! Rime, plain sessions: what the masked responses of a copy show beside a good signer. The reader forms challenges
//! from public values and masks from the boxes of the parties whose seeds it holds, by sections 6 to 9 of the
//! specification.
use harness::stock;
use mldsa::encode::unpack;
use mldsa::ring::{add_assign, lifted, scale, sub_assign};
use mldsa::round::power2rounds;
use mldsa::{Poly, Q};
use resets::algebra::{forge, from_responses, inverse, minus};
use resets::rime_keys::{description, keygen, seed};
use resets::{NEVER, source};
use rime::{Group, Session, Signer, parts};

type Vector = [Poly; 5];
const ZERO: Vector = [[0; 256]; 5];

/// The framed hash of the specification.
fn framed(head: &str, list: &[&[u8]], len: usize) -> Vec<u8> {
    let mut input = format!("rime/{head}").into_bytes();
    input.resize(64, 0);
    for p in list {
        input.extend_from_slice(&(p.len() as u64).to_le_bytes());
        input.extend_from_slice(p);
    }
    let mut out = vec![0; len];
    parts::shake256(&input, &mut out);
    out
}

fn word(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

/// A key whose first T parties sign. hid and the denominator of the shares are those of the specification's table.
struct World {
    group: Group,
    signers: Vec<Signer>,
    steering: parts::Steering,
    boxes: Vec<Vec<u8>>,
    hid: u64,
    denominator: u32,
}

/// A session: the challenge of each attempt, the label of all challenges, and the Sign replies.
struct Run {
    c: Vec<Option<Poly>>,
    lb: Vec<u8>,
    signs: Vec<Vec<u8>>,
}

impl World {
    fn new(t: usize, n: usize, hid: u64, denominator: u32) -> World {
        let (d, data) = (description(t, n, false), keygen(t, n, false));
        let pieces = (0u32..1 << n).filter(|c| c.count_ones() as usize == t - 1).count();
        let (rho, images) = (4 + d.len() + 64, 4 + d.len() + 160 + 32 * n * (n + 1));
        let low = |k: usize| {
            let mut sum = [0; 256];
            (0..pieces).for_each(|c| add_assign(&mut sum, &unpack(&data, images + 736 * (6 * c + k), 23)));
            power2rounds(&sum).1
        };
        let a = parts::expand_a(65, data[rho..rho + 32].try_into().unwrap());
        let certified = &data[images + 4416 * pieces..];
        World {
            group: rime::group(&d, &data).unwrap(),
            signers: (1..=t).map(|i| Signer::recover(&seed(i), &d, &data).unwrap()).collect(),
            steering: parts::steering(&a, &(0..6).map(low).collect::<Vec<_>>()),
            boxes: certified.chunks(certified.len() / n).map(|b| b[..b.len() - 4627].to_vec()).collect(),
            hid,
            denominator,
        }
    }

    /// Sessions on several messages, each by processes that start again on the same draws and Commit requests. The
    /// Sign requests, which hold all seeds in the clear, are those of the first session.
    fn runs(&self, count: usize) -> Vec<Run> {
        let (g, t) = (&self.group, self.signers.len());
        let offer = |m: usize| self.signers[m].offer(&source("handle", m, 0));
        let handles: Vec<_> = (0..t).map(|m| offer(m).1).collect();
        let salts: Vec<_> = (0..t).map(|m| source("salt", m, 0)).collect();
        let (set, mut old) = ((1 << t) - 1, None);
        let run = |j: usize| {
            let message = format!("message {j}").into_bytes();
            let (mut session, first) = Session::begin(g, set, &handles, &salts).unwrap();
            let commit =
                |m: usize| self.signers[m].commit(offer(m).0, &first[m], &source("next", m, 0)).unwrap();
            let (states, commits): (Vec<_>, Vec<_>) = (0..t).map(commit).map(|x| (x.0, x.2)).unzip();
            session.committed(g, &commits).unwrap();
            let second = session.reveal(b"", &message).unwrap();
            let reveal = |(m, state): (usize, rime::Committed)| {
                let pending = self.signers[m].read_reveal(state, &second[m]).unwrap();
                self.signers[m].reveal(pending, self.group.gid(), set, b"", &message).unwrap()
            };
            let (states, reveals): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(reveal).unzip();
            let third = old.get_or_insert_with(|| session.revealed(g, &reveals).unwrap());
            let sign = |(m, state): (usize, rime::Revealed)| self.signers[m].sign(state, &third[m]).unwrap();
            let signs = states.into_iter().enumerate().map(sign).collect();
            let (c, lb) = self.challenges(&second[0], &third[0][64..], &message);
            Run { c, lb, signs }
        };
        (0..count).map(run).collect()
    }

    /// The challenges and their label, from a Reveal request and the seeds of the pads.
    fn challenges(&self, request: &[u8], seeds: &[u8], message: &[u8]) -> (Vec<Option<Poly>>, Vec<u8>) {
        let (gid, t, count) = (self.group.gid(), self.signers.len(), self.group.row().attempts());
        let (cms, sum) = request[66..][..64 * t + 1920 * count].split_at(64 * t);
        let pad = |m: usize| {
            framed("masked-65/commit", &[gid, &word(m + 1), &seeds[48 * m..][..48]], 64 + sum.len())
        };
        let pads: Vec<_> = (0..t).map(pad).collect();
        let mu = parts::message_hash(&parts::key_hash(self.group.public_key()), b"", message).unwrap();
        let opened = |at: usize| -> [i32; 256] {
            let mut x = unpack(sum, at, 10);
            for pad in pads.iter().map(|p| unpack(p, 64 + at, 10)) {
                (0..256).for_each(|i| x[i] = x[i].wrapping_sub(pad[i]) & 1023);
            }
            x.map(|x| ((((2 * u64::from(x) + t as u64) * u64::from(Q)) >> 11) % u64::from(Q)) as i32)
        };
        let pick = |k: usize| {
            let w: Vec<_> = (0..6).map(|l| opened(1920 * k + 320 * l)).collect();
            parts::steer(65, &self.steering, self.hid, &mu, &w)
        };
        let picks: Vec<_> = (0..count).map(pick).collect();
        let hashes: Vec<u8> =
            picks.iter().flat_map(|p| p.as_ref().map_or(vec![0; 48], |p| p.ctilde.clone())).collect();
        let ssid = framed("masked-65/session", &[gid, &mu, &request[64..66], cms, sum], 64);
        let lb = framed("masked-65/challenges", &[&ssid, &hashes], 64);
        (picks.iter().map(|p| Some(lifted(&p.as_ref()?.c))).collect(), lb)
    }

    /// The mask of signers m and j at attempt k, under the key in the box of j.
    fn mask(&self, m: usize, j: usize, lb: &[u8], k: usize) -> Vector {
        let (closed, mac) = self.boxes[j].split_at(self.boxes[j].len() - 64);
        let (pad, at) =
            (framed("keygen/box", &[&seed(j + 1), mac], closed.len()), 32 * (m + usize::from(m < j)));
        let key = std::array::from_fn(|b| closed[at + b] ^ pad[at + b]);
        let label = framed("masked-65/mask", &[lb, &word(k)], 64).try_into().unwrap();
        let (mut blocks, first) = ([[0; 136]; 99], (m.min(j) + 1) << 8 | (m.max(j) + 1) << 20);
        parts::f(&key, 3, first as u32, &label, &mut blocks);
        let value = |p: usize| {
            let bytes = blocks[p / 13][10 * (p % 13)..][..10].iter().rev();
            (bytes.fold(0, |x, &b| x << 8 | u128::from(b)) % u128::from(Q)) as u32
        };
        std::array::from_fn(|l| std::array::from_fn(|i| value(256 * l + i)))
    }

    /// The sum of these signers' responses to attempt k, less their masks with the parties whose seeds are known,
    /// times the denominator. None unless all of them accepted.
    fn seen(&self, r: &Run, k: usize, signers: &[usize], known: &[usize]) -> Option<Vector> {
        let mut sum = ZERO;
        for &m in signers {
            let set = |j: usize| r.signs[m][j / 8] >> (j % 8) & 1 == 1;
            let at = r.c.len().div_ceil(8) + 3680 * (0..k).filter(|&j| set(j)).count();
            set(k).then_some(())?;
            (0..5).for_each(|l| add_assign(&mut sum[l], &unpack(&r.signs[m], at + 736 * l, 23)));
            for &j in known {
                let (mask, take) = (self.mask(m, j, &r.lb, k), if m < j { sub_assign } else { add_assign });
                (0..5).for_each(|l| take(&mut sum[l], &mask[l]));
            }
        }
        sum.iter_mut().for_each(|p| scale(p, self.denominator));
        Some(sum)
    }

    /// The short vector, if any, that two responses on one nonce give, for each such pair. Then the same for four
    /// responses on two nonces, in which masks that ignored the attempt would cancel.
    fn read(&self, runs: &[Run], signers: &[usize], known: &[usize]) -> [Vec<Option<Vector>>; 2] {
        let (mut two, mut four) = (Vec::new(), Vec::new());
        for (a, b) in runs.iter().enumerate().flat_map(|(j, a)| runs[j + 1..].iter().map(move |b| (a, b))) {
            let apart = |k: usize| {
                let (x, y) = (self.seen(a, k, signers, known)?, self.seen(b, k, signers, known)?);
                let z: Vector = std::array::from_fn(|l| minus(&x[l], &y[l]));
                Some((z, minus(&a.c[k].unwrap(), &b.c[k].unwrap())))
            };
            let all: Vec<_> = (0..a.c.len()).filter_map(apart).collect();
            two.extend(all.iter().map(|(z, c)| from_responses(z, c, &ZERO, &[0; 256])));
            four.extend(all.windows(2).map(|w| from_responses(&w[0].0, &w[0].1, &w[1].0, &w[1].1)));
        }
        [two, four]
    }
}

/// Signer 0 is copied after Commit, signer 1 is good, and the others are corrupt. The reader sums the copy's responses
/// with those of the corrupt signers, so that their masks cancel under any formula, and then takes them alone, less the
/// masks that corrupt signers know. Only the control, which also holds the seed of signer 1, reads its later replies.
fn beside_a_good_signer(t: usize, n: usize, hid: u64, denominator: u32) {
    let w = World::new(t, n, hid, denominator);
    let runs = w.runs(5);
    let but = |m: usize| (0..t).filter(|&j| j != m).collect::<Vec<_>>();
    for (signers, known) in [(but(1), Vec::new()), (vec![0], (2..t).collect())] {
        let closed = w.read(&runs, &signers, &known);
        assert!(closed[0].iter().all(Option::is_none), "two responses on one nonce give the share");
        assert!(closed[1].iter().all(Option::is_none), "four responses on two nonces give the share");
        let opened = w.read(&runs, &signers, &[known, vec![1]].concat());
        println!("{t} of {n}, signers {signers:?}: {} pairs and {} fours", opened[0].len(), opened[1].len());
        assert!(opened.iter().all(|x| x.len() >= 3), "too few responses on one nonce");
        assert!(
            opened.iter().flatten().all(|s| s.is_some() && *s == opened[0][0]),
            "the control reads one share"
        );
    }
    // What the control reads is the share: with those of the other signers, it signs.
    let mut s1 = ZERO;
    for m in 0..t {
        let share = w.read(&runs, &[m], &but(m))[0][0].unwrap();
        (0..5).for_each(|l| add_assign(&mut s1[l], &share[l]));
    }
    let over = inverse(&std::array::from_fn(|i| if i == 0 { denominator } else { 0 })).unwrap()[0];
    s1.iter_mut().for_each(|p| scale(p, over));
    let f = forge(w.group.public_key(), &s1).expect("a forgery");
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
}

#[test]
fn two_of_three() {
    beside_a_good_signer(2, 3, 21498, 2);
}

#[test]
fn three_of_five() {
    beside_a_good_signer(3, 5, 22997, 6);
}
