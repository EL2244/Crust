//! Plays the client of src/desk.rs in the games of lean/Sylvanite/Spec/Tokens/Desk*.lean, against known attacks and in a
//! random search. IND_RUNS sets the number of random runs.

#[path = "desk/attacks.rs"]
mod attacks;
#[path = "desk/client.rs"]
mod client;
#[path = "desk/game.rs"]
mod game;
#[path = "desk/ideal.rs"]
mod ideal;
use attacks::{Issuer, Net, answer};
use game::*;

#[test]
fn known_attacks_lose() {
    let all = attacks::all();
    assert!(all.iter().all(|x| x.1 == "loses"), "{all:#?}");
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    fn jitter(&mut self) -> u64 { [0, 0, 300, self.below(301)][self.below(4) as usize] }
}

/// A random adversary plays both sides in step and fails at the first difference. Returns exchanges granted, tokens shown and
/// batches stored.
fn search<A: Face, B: Face>(seed: u64, a: &mut Veil<A>, b: &mut Veil<B>, hide: bool) -> [usize; 3] {
    let mut z = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1);
    let ty = [0x5303, 0x5304, 0x5305][z.below(3) as usize];
    let s = Setup { ty, sealed: z.one_in(2), batch: 1 + z.below(3) as usize, cells: [1, 2, 5][z.below(3) as usize] };
    let gap = z.below(3) * P;
    let keys: Vec<_> = (0..8).map(|i| entry(ty, i, T0 - 6 * P + 9 * P * i as u64 + z.below(P), T0 + 3 * P + 9 * P * i as u64 + gap + z.below(P))).collect();
    let listed = |t| keys.iter().filter(|e| e.not_after > t && e.not_before < t + 10 * P).cloned().collect::<Vec<_>>();
    let (mut l, mut t, mut log, mut stats) = (Lists::new(dir("/r", &listed(T0))), T0, vec![], [0; 3]);
    let calm = 1 + 30 * z.below(2);
    macro_rules! same {
        ($f:ident($($x:expr),*)) => {{
            let (p, q) = (a.$f($($x),*), b.$f($($x),*));
            log.push(format!("{t} {} {:?} -> {p:?}", stringify!($f), ($($x,)*)).chars().take(300).collect::<String>());
            assert_eq!(p, q, "seed {seed} {s:?}\n{}", log[log.len().saturating_sub(40)..].join("\n"));
            p
        }};
    }
    for n in 0..3 {
        let lead = [0, 60, D, z.below(D)][z.below(4) as usize];
        same!(setup(n, s, lead));
    }
    let mut open: Vec<(usize, u8, Option<Out>)> = vec![];
    for h in 0..1500 {
        let n = z.below(3) as usize;
        match z.below(20) {
            0 => {
                let edge = [0, 3600, P - 7200][z.below(3) as usize] + P - z.below(D + 400);
                t = match z.below(8) { 0 => t / P * P + edge + z.below(2) * P, 1 => t + z.below(2 * P), 2 | 3 => t + z.below(4300), _ => t + z.below(320) }.max(t);
                same!(tick(t));
                if z.one_in(2) { l.publish(dir("/r", &listed(t)), t); }
            }
            1 => { same!(look(n)); same!(issued()); }
            2 if hide => {
                let (k, q) = (z.below(3) as usize, [0, 1, 2, 31, ALL][z.below(5) as usize]);
                stats[0] += if z.one_in(2) { same!(visits(n, k, q)) } else { same!(rest(n, k)) } as usize;
            }
            3..=6 => {
                let (op, i) = ([SHOW, SHOW, REFILL, REFILL, REFILL, FORGET, 2][z.below(7) as usize], z.below(s.cells as u64 + 1) as usize);
                let (name, j) = (site(i), z.jitter());
                let f = if op == SHOW { field(ty, &name) } else { vec![i as u8; 1 + z.one_in(30) as usize] };
                if same!(make(n, h, op, &name)) { open.push((h, op, same!(start(h, &f, j)))) }
            }
            7 if !open.is_empty() => {
                let (i, j) = (z.below(open.len() as u64) as usize, z.jitter());
                let f = if open[i].1 == SHOW { field(ty, &site(z.below(2) as usize)) } else { vec![0] };
                let h = open[i].0;
                if let Some(o) = same!(start(h, &f, j)) { open[i].2 = Some(o) }
            }
            _ if !open.is_empty() => {
                let i = open.len() - 1 - z.below(open.len().min(4) as u64) as usize;
                for _ in 0..if z.one_in(3) { 30 } else { 1 } {
                    let Some(out) = open[i].2.clone().filter(|o| !o.ends()) else { break };
                    let odd = |z: &mut Rng| z.one_in(8 * calm);
                    let issuer = if odd(&mut z) { [Issuer::Wrong, Issuer::Refuses][z.below(2) as usize] } else { Issuer::Good };
                    let date = odd(&mut z).then(|| t - z.below(9 * P).min(t - T0 + P));
                    let mut ev = answer(&l, s, t, &out, &Net { honest: !odd(&mut z), other: None, date, issuer });
                    if odd(&mut z) {
                        ev = [Ev::Flag(true), Ev::Bytes(vec![0; 9]), Ev::Network, Ev::Reply(200, vec![], vec![])][z.below(4) as usize].clone();
                    }
                    let x = Reply { ev, fault: odd(&mut z).then(|| z.one_in(2)), broken: odd(&mut z).then(|| z.below(4) as usize), jitter: z.jitter() };
                    let h = open[i].0;
                    let out = same!(go(h, &x));
                    stats[1] += matches!(out, Some(Out::Header(..))) as usize;
                    stats[2] += matches!(out, Some(Out::Count(1..))) as usize;
                    open[i].2 = out;
                }
            }
            _ => (),
        }
    }
    stats
}

fn runs(play: impl Fn(u64) -> [usize; 3]) -> [usize; 3] {
    let n = std::env::var("IND_RUNS").map_or(300, |x| x.parse().unwrap());
    let sum = (0..n).map(play).fold([0; 3], |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]]);
    println!("{n} runs: exchanges, tokens, batches {sum:?}");
    sum
}

#[test]
fn the_client_acts_as_the_ideal_client() {
    let sum = runs(|seed| search(seed, &mut Veil::new(false, Real::default(), 3), &mut Veil::new(false, ideal::Ideal::default(), 3), false));
    assert!(sum[1] > 0 && sum[2] > 0);
}

#[test]
fn exchanged_clients_act_alike() {
    let sum = runs(|seed| search(seed, &mut Veil::new(false, Real::default(), 3), &mut Veil::new(true, Real::default(), 3), true));
    assert!(sum.iter().all(|&x| x > 0));
}
