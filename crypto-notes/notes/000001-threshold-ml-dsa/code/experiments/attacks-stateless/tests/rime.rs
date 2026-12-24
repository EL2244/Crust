//! Rime with no state: each signer hashes its fresh bytes from its seed and the message, at 2 of 3. Replays on one
//! approved message give s1 (security/randomness-stateless.md, Theorem 1). The reader forms challenges from public
//! values, and masks from the box of a corrupt signer, by sections 6 to 9 of the specification.
use attacks_stateless::algebra::{divide, inverse_of, minus};
use attacks_stateless::report;
use mldsa::encode::unpack;
use mldsa::ring::{add_assign, lifted, scale, sub_assign};
use mldsa::round::power2rounds;
use mldsa::{Poly, Q};
use resets::algebra::{forge, from_responses};
use resets::rime_keys::{description, keygen, seed};
use resets::source;
use rime::{Group, Session, Signer, parts};

type Vector = [Poly; 5];
const MESSAGE: &[u8] = b"approved";
/// hid and the denominator of the shares, from the table of the specification.
const HID: u64 = 21498;
const DENOMINATOR: u32 = 2;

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

/// A key whose signers 1 and 2 sign, with the public data and the box of signer 2.
struct World {
    group: Group,
    signers: [Signer; 2],
    steering: parts::Steering,
    closed: Vec<u8>,
}

/// A session: the challenge of each attempt, the label of all challenges, and the Sign replies.
struct Run {
    c: Vec<Option<Poly>>,
    label: Vec<u8>,
    signs: Vec<Vec<u8>>,
}

impl World {
    fn new(bound: bool) -> World {
        let (d, data) = (description(2, 3, bound), keygen(2, 3, bound));
        let (rho, images) = (4 + d.len() + 64, 4 + d.len() + 160 + 32 * 12);
        let low = |k: usize| {
            let mut sum = [0; 256];
            (0..3).for_each(|c| add_assign(&mut sum, &unpack(&data, images + 736 * (6 * c + k), 23)));
            power2rounds(&sum).1
        };
        let a = parts::expand_a(65, data[rho..rho + 32].try_into().expect("rho"));
        let certified = &data[images + 4416 * 3..];
        World {
            group: rime::group(&d, &data).expect("a group"),
            signers: [1, 2].map(|i| Signer::recover(&seed(i), &d, &data).expect("a signer")),
            steering: parts::steering(&a, &Vec::from_iter((0..6).map(low))),
            closed: certified[certified.len() / 3..2 * certified.len() / 3 - 4627].to_vec(),
        }
    }

    /// A whole session on these salts of the coordinator. A signer draws other bytes under another number in anew,
    /// as one does that keeps state or is corrupt.
    fn session(&self, salts: [u64; 2], anew: [u64; 2]) -> Run {
        let (g, signers) = (&self.group, &self.signers);
        let drawn = |purpose: &str, m: usize| format!("{purpose}/{:?}/{MESSAGE:?}/{}", seed(m + 1), anew[m]);
        let offer = |m: usize| signers[m].offer(&source(&drawn("handle", m), m, 0));
        let (handles, salts) = ([0, 1].map(|m| offer(m).1), [0, 1].map(|m| source("salt", m, salts[m])));
        let (mut desk, first) = Session::begin(g, 3, &handles, &salts).expect("a session");
        let commit = |m: usize| signers[m].commit(offer(m).0, &first[m], &source(&drawn("next", m), m, 0));
        let (states, commits): (Vec<_>, Vec<_>) =
            (0..2).map(|m| commit(m).expect("a commit")).map(|x| (x.0, x.2)).unzip();
        desk.committed(g, &commits).expect("commits");
        let second = desk.reveal(b"", MESSAGE).expect("requests");
        let reveal = |(m, state): (usize, rime::Committed)| {
            let pending = signers[m].read_reveal(state, &second[m]).expect("a request");
            signers[m].reveal(pending, g.gid(), 3, b"", MESSAGE).expect("a reveal")
        };
        let (states, reveals): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(reveal).unzip();
        let third = desk.revealed(g, &reveals).expect("requests");
        let sign = |(m, state): (usize, rime::Revealed)| signers[m].sign(state, &third[m]).expect("a reply");
        let (c, label) = self.challenges(&second[0], &third[0][64..], first[0].get(98..));
        Run { c, label, signs: states.into_iter().enumerate().map(sign).collect() }
    }

    /// The challenges and their label, from a Reveal request, the seeds of the pads and, in a bound session, the handles.
    fn challenges(
        &self,
        request: &[u8],
        seeds: &[u8],
        handles: Option<&[u8]>,
    ) -> (Vec<Option<Poly>>, Vec<u8>) {
        let (gid, count) = (self.group.gid(), self.group.row().attempts());
        let (cms, sum) = request[66..][..128 + 1920 * count].split_at(128);
        let pad = |m: usize| {
            framed("masked-65/commit", &[gid, &[m as u8 + 1, 0], &seeds[48 * m..][..48]], 64 + sum.len())
        };
        let pads = [pad(0), pad(1)];
        let mu = parts::message_hash(&parts::key_hash(self.group.public_key()), b"", MESSAGE).expect("mu");
        let opened = |at: usize| -> [i32; 256] {
            let mut x = unpack(sum, at, 10);
            for pad in pads.iter().map(|p| unpack(p, 64 + at, 10)) {
                (0..256).for_each(|i| x[i] = x[i].wrapping_sub(pad[i]) & 1023);
            }
            x.map(|x| ((((2 * u64::from(x) + 2) * u64::from(Q)) >> 11) % u64::from(Q)) as i32)
        };
        let pick = |k: usize| {
            let w = Vec::from_iter((0..6).map(|l| opened(1920 * k + 320 * l)));
            parts::steer(65, &self.steering, HID, &mu, &w)
        };
        let picks = Vec::from_iter((0..count).map(pick));
        let hashes =
            Vec::from_iter(picks.iter().flat_map(|p| p.as_ref().map_or(vec![0; 48], |p| p.ctilde.clone())));
        let named = Vec::from_iter([&gid[..], &mu, &request[64..66], cms, sum].into_iter().chain(handles));
        let ssid = framed("masked-65/session", &named, 64);
        let label = framed("masked-65/challenges", &[&ssid, &hashes], 64);
        (picks.iter().map(|p| Some(lifted(&p.as_ref()?.c))).collect(), label)
    }

    /// The mask of both signers at attempt k, under the key in the box of signer 2.
    fn mask(&self, label: &[u8], k: usize) -> Vector {
        let (closed, mac) = self.closed.split_at(self.closed.len() - 64);
        let pad = framed("keygen/box", &[&seed(2), mac], closed.len());
        let key = std::array::from_fn(|b| closed[32 + b] ^ pad[32 + b]);
        let label =
            framed("masked-65/mask", &[label, &(k as u16).to_le_bytes()], 64).try_into().expect("a label");
        let mut blocks = [[0; 136]; 99];
        parts::f(&key, 3, 1 << 8 | 2 << 20, &label, &mut blocks);
        let value = |p: usize| {
            let bytes = blocks[p / 13][10 * (p % 13)..][..10].iter().rev();
            (bytes.fold(0, |x, &b| x << 8 | u128::from(b)) % u128::from(Q)) as u32
        };
        std::array::from_fn(|l| std::array::from_fn(|i| value(256 * l + i)))
    }

    /// The share of signer m times the denominator, from two of its responses on one nonce, once the mask is off.
    fn share(&self, a: &Run, b: &Run, m: usize) -> Option<Vector> {
        let bare = |r: &Run, k: usize| {
            let (mut z, mask, take) = (masked(r, m, k)?, self.mask(&r.label, k), [sub_assign, add_assign][m]);
            (0..5).for_each(|l| take(&mut z[l], &mask[l]));
            z.iter_mut().for_each(|p| scale(p, DENOMINATOR));
            Some((z, r.c[k]?))
        };
        (0..a.c.len()).find_map(|k| {
            let ((z, c), (z2, c2)) = (bare(a, k)?, bare(b, k)?);
            from_responses(&z, &c, &z2, &c2)
        })
    }

    /// The judge: a signature on a message that nobody approved, for stock verifiers.
    fn forges(&self, s1: &[Poly]) -> bool {
        let pk = self.group.public_key();
        let made = forge(pk, s1.try_into().expect("five polynomials"));
        made.is_some_and(|f| harness::stock::verifies(pk, b"", resets::NEVER, &f.sig))
    }
}

/// The masked response of signer m to attempt k, if it accepted.
fn masked(r: &Run, m: usize, k: usize) -> Option<Vector> {
    let set = |j: usize| r.signs[m][j / 8] >> (j % 8) & 1 == 1;
    let at = set(k).then_some(r.c.len().div_ceil(8) + 3680 * (0..k).filter(|&j| set(j)).count())?;
    Some(std::array::from_fn(|l| unpack(&r.signs[m], at + 736 * l, 23)))
}

/// The move of the proof. Signer 2 is corrupt and comes again with fresh nonces, in four sessions that keep the salt of
/// signer 1. Two responses of signer 1 on one nonce give its share. The crate shows no share, so signer 2 reads its own
/// in the same way, from four more sessions in which its nonces repeat.
fn beside_a_corrupt_signer(bound: bool, moves: bool, good: bool) -> String {
    let w = World::new(bound);
    let pairs = |runs: Vec<Run>, m| {
        let all = (0..runs.len()).flat_map(|a| (a + 1..runs.len()).map(move |b| (a, b)));
        Vec::from_iter(all.filter_map(|(a, b)| w.share(&runs[a], &runs[b], m)))
    };
    let own = pairs((0..4).map(|n| w.session([n, 0], [0, 0])).collect(), 1)[0];
    let replay = |n: u64| {
        let n = n * u64::from(moves);
        if bound {
            w.session([0, n], [n * u64::from(good), 0])
        } else {
            w.session([0, 0], [n * u64::from(good), n])
        }
    };
    let read = pairs((0..4).map(replay).collect(), 0);
    let won = read.first().is_some_and(|share| {
        let mut s1 = *share;
        (0..5).for_each(|l| add_assign(&mut s1[l], &own[l]));
        s1.iter_mut().for_each(|p| scale(p, inverse_of(DENOMINATOR)));
        w.forges(&s1)
    });
    format!("pairs that show the share {} of 6, forgery {won}", read.len())
}

/// Nobody is corrupt. The coordinator runs a grid of 16 sessions, with salt a for signer 1 and salt b for signer 2.
/// The masks cancel in the sum of both responses, and the nonces cancel over the four corners of a rectangle.
fn by_the_coordinator(bound: bool, good: bool) -> String {
    let w = World::new(bound);
    let run = |a: u64, b: u64| w.session([a, b], [(4 * a + b) * u64::from(good), 0]);
    let grid = Vec::from_iter((0..4).map(|a| Vec::from_iter((0..4).map(|b| run(a, b)))));
    let pairs = || (0..4).flat_map(|x| (x + 1..4).map(move |y| (x, y)));
    let (mut tried, mut won) = (0, 0);
    for ((a, a2), (b, b2)) in pairs().flat_map(|x| pairs().map(move |y| (x, y))) {
        for k in 0..w.group.row().attempts() {
            let sum = |r: &Run| {
                let (mut z, other) = (masked(r, 0, k)?, masked(r, 1, k)?);
                (0..5).for_each(|l| add_assign(&mut z[l], &other[l]));
                Some((z, r.c[k]?))
            };
            let corners = [&grid[a][b], &grid[a][b2], &grid[a2][b], &grid[a2][b2]].map(sum);
            let [Some(p), Some(q), Some(r), Some(s)] = corners else { continue };
            let twice = |x: [&Poly; 4]| minus(&minus(x[0], x[1]), &minus(x[2], x[3]));
            let left = Vec::from_iter((0..5).map(|l| twice([&p.0[l], &q.0[l], &r.0[l], &s.0[l]])));
            tried += 1;
            won +=
                usize::from(divide(&left, &twice([&p.1, &q.1, &r.1, &s.1])).is_some_and(|s1| w.forges(&s1)));
        }
    }
    format!("rectangles {tried}, forgeries {won}")
}

#[test]
fn replays_beside_a_corrupt_signer() {
    for (bound, moves, good, name, built) in [
        (
            false,
            true,
            false,
            "plain sessions, signer 2 draws fresh nonces",
            "pairs that show the share 6 of 6, forgery true",
        ),
        (
            false,
            false,
            false,
            "plain sessions, signer 2 repeats its nonces",
            "pairs that show the share 0 of 6, forgery false",
        ),
        (
            false,
            true,
            true,
            "plain sessions, signer 1 keeps state and draws anew",
            "pairs that show the share 0 of 6, forgery false",
        ),
        (
            true,
            true,
            false,
            "bound sessions, signer 2 keeps its handle and takes another salt",
            "pairs that show the share 6 of 6, forgery true",
        ),
        (
            true,
            false,
            false,
            "bound sessions, signer 2 repeats its nonces",
            "pairs that show the share 0 of 6, forgery false",
        ),
        (
            true,
            true,
            true,
            "bound sessions, signer 1 keeps state and draws anew",
            "pairs that show the share 0 of 6, forgery false",
        ),
    ] {
        report(name, &beside_a_corrupt_signer(bound, moves, good), built);
    }
}

#[test]
fn replays_by_the_coordinator_alone() {
    for (bound, good, name, built) in [
        (false, false, "plain sessions, both salts move", "rectangles 9, forgeries 9"),
        (false, true, "plain sessions, both salts move, signer 1 draws anew", "rectangles 5, forgeries 0"),
        (true, false, "bound sessions, both salts move", "rectangles 5, forgeries 5"),
        (true, true, "bound sessions, both salts move, signer 1 draws anew", "rectangles 7, forgeries 0"),
    ] {
        report(name, &by_the_coordinator(bound, good), built);
    }
}
