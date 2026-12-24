//! Plays in which each attempt shows a little of the key. The coordinator is the adversary, and no party is corrupt.
//! Callers approve each task, also one that names a false t, and approve one message anew after each mask that leaves.
//! Signed approvals cover t, so they would serve a false t only after a move. A bound says that a coefficient of c s1
//! or c s2 lies above or below a known edge. It is crossed if it excludes 0, so that it goes against the likelier
//! guess. Short runs read bounds from members and from the box of src/ideal.rs. The runs on members show single cases,
//! and those on the box the rate. The ignored runs recover the key, on the box.
use attacks_gyre::algebra::key_from_low;
use attacks_gyre::bounds::{Bound, Sparse, solve};
use attacks_gyre::circuit::{self, CENTRE, N1, N2, SHIFT, attempt_values, number};
use attacks_gyre::desk::Side;
use attacks_gyre::finish::{BETA, Key};
use attacks_gyre::ideal::{Attempt, Ideal, Judge, digit};
use attacks_gyre::outcome::{dropped, line, spread, under};
use attacks_gyre::switch::Switch;
use attacks_gyre::work::Work;
use attacks_gyre::world::{Record, World};
use attacks_gyre::{Form, Kind, Sharing};
use mldsa::Q;
use mldsa::ring::{add, centre, from_signed, intt, mul, reduce_signed, sub};

const QI: i64 = Q as i64;

/// The key that was opened at key generation, with its matrix in coefficients.
struct Public {
    key: Key,
    a: Vec<[u32; 256]>,
}

impl Public {
    fn of(key: &Key) -> Public {
        let entry = |k: usize| {
            let mut p = key.stock.a.rows[k / 5][k % 5];
            intt(&mut p);
            p
        };
        Public { key: key.clone(), a: (0..30).map(entry).collect() }
    }

    /// The weight of place i of z in coefficient j of element r of A z.
    fn entry(&self, r: usize, j: usize, i: usize) -> i64 {
        let value = self.a[5 * r + i / 256][(j + 256 - i % 256) % 256] as i64;
        if i % 256 > j { -value } else { value }
    }

    /// p - 16 (A z - c t + v0) at place k. It is 16 m' + u if z = y + c s1 and p = x - 16 c s2.
    fn rest(&self, c: &Sparse, z: &[i64], p: u32, k: usize) -> i64 {
        let (r, j) = (k / 256, k % 256);
        let az: i64 = (0..N1).map(|i| self.entry(r, j, i) * z[i]).sum();
        let ct: i64 = c.row(j).map(|(i, sign)| sign as i64 * self.key.t[256 * r + i] as i64).sum();
        p as i64 - 16 * (az % QI - ct + SHIFT as i64)
    }
}

fn short(rest: i64) -> bool {
    (-144..144).contains(&centre(reduce_signed(rest)))
}

/// floor(psi/8) - y0 - m, from the opened mask.
fn response(attempt: &Attempt, mask: &[u32]) -> Vec<i64> {
    let m = |i: usize| (mask[i / 2] >> (10 * (i % 2))) as i64 % 1024 - 288;
    (0..N1).map(|i| (attempt.opened[i] / 8) as i64 - CENTRE as i64 - m(i)).collect()
}

/// Bounds on c s1. A coefficient of psi within 8 beta of an end may have wrapped, and only the true set of wraps
/// makes the rest short.
fn wraps_of_psi(public: &Public, attempt: &Attempt) -> Vec<Bound> {
    let psi = |i: usize| attempt.opened[i] as i64;
    let band: Vec<_> =
        (0..N1).filter(|&i| psi(i) < 8 * BETA as i64 || psi(i) >= QI - 8 * BETA as i64).collect();
    let Some(mask) = attempt.mask.as_ref().filter(|_| !band.is_empty()) else { return Vec::new() };
    let (c, z) = (Sparse::of(&attempt.challenge.c), response(attempt, mask));
    let rest = [0, 1, 2].map(|k| public.rest(&c, &z, attempt.opened[N1 + k], k));
    let moved = |i: usize| (psi(i) + if psi(i) < QI / 2 { QI } else { -QI }).div_euclid(8) - psi(i) / 8;
    let fits = |set: &u32| {
        let chosen = || band.iter().enumerate().filter(|x| set >> x.0 & 1 == 1).map(|x| *x.1);
        (0..3).all(|k| {
            short(rest[k] - chosen().map(|i| 16 * (public.entry(0, k, i) * moved(i) % QI)).sum::<i64>())
        })
    };
    let set = (0..1 << band.len()).find(fits).expect("one set of wraps is true");
    let bound = |(k, &i): (usize, &usize)| {
        let (low, wrapped) = (psi(i) < QI / 2, set >> k & 1 == 1);
        let edge = if low { psi(i) / 8 + 1 } else { (psi(i) - QI).div_euclid(8) + 1 } as i32;
        Bound { c, element: (i / 256) as u8, j: i as u8, edge, above: wrapped == low }
    };
    band.iter().enumerate().map(bound).collect()
}

/// Bounds on c s2. The members hold t + gap, and were told D + shift. Then p = psi' + 16 c gap is x - 16 c s2, the mask
/// gives u, and w1 tells which integer p + shift + k q meets o <= p + shift + k q + 16 c s2 < o + q, where o is
/// D + 2^8 theta - q for the D that was told (A.6).
fn edges_of_w1(public: &Public, gap: &[i32], shift: u32, attempt: &Attempt) -> Vec<Bound> {
    let Some(mask) = &attempt.mask else { return Vec::new() };
    let (c, z, mut out) = (Sparse::of(&attempt.challenge.c), response(attempt, mask), Vec::new());
    let mut moved = [[0; 256]; 6];
    for (r, element) in moved.iter_mut().enumerate().filter(|_| gap.iter().any(|&g| g != 0)) {
        (0..256).for_each(|j| element[j] = c.row(j).map(|(i, sign)| sign * gap[256 * r + i]).sum());
    }
    for k in 0..N2 {
        let p = add(attempt.opened[N1 + k], mul(16, from_signed(moved[k / 256][k % 256])));
        let (near, reach) = (centre(add(p, shift)) as i64, 16 * BETA as i64);
        let o = attempt.d[k] as i64 + (QI - attempt.d[k] as i64) / 256 * 256 - QI;
        if near - reach < o && near + reach >= o {
            let rest = public.rest(&c, &z, p, k);
            assert!(short(rest));
            let (u, w1) =
                (centre(reduce_signed(rest)) as i64 & 15, attempt.challenge.w1[k / 256][k % 256] as i64);
            let (edge, above) = ((o - near + 15).div_euclid(16) as i32, (near - u + w1) % 16 == 0);
            out.push(Bound { c, element: 5 + (k / 256) as u8, j: k as u8, edge, above });
        }
    }
    out
}

/// What the coordinator does: whether its task names t with no low bits, and first moves the key under this t, its shift
/// of D, and its reading of an attempt.
struct Move {
    false_t: bool,
    moved: bool,
    shift: u32,
    on_s2: bool,
}

const PASSIVE: Move = Move { false_t: false, moved: false, shift: 0, on_s2: false };
const PASSIVE_ON_S2: Move = Move { on_s2: true, ..PASSIVE };
const FALSE_T: Move = Move { false_t: true, ..PASSIVE_ON_S2 };
const MOVED_T: Move = Move { moved: true, ..FALSE_T };
const FALSE_D: Move = Move { shift: 1 << 22, ..PASSIVE_ON_S2 };

struct Game {
    world: World,
    record: Record,
    stored: Sharing,
    named: Sharing,
    public: Public,
    gap: Vec<i32>,
    judge: Judge,
}

impl Game {
    /// A false t keeps t1, so the public key and mu are the true ones. A move runs on members, and the newcomers then
    /// store the false t. The error is the outcome of a move that fails.
    fn new(play: &Move) -> Result<Game, String> {
        let (mut world, mut record, mut stored) = World::keyed(3, 4, 1, &[], "counts");
        let high = |&v: &u32| if play.false_t { mldsa::round::power2round(v).0 * 8192 % Q } else { v };
        let key = Key::new(&stored.key.rho, &stored.key.t.iter().map(high).collect::<Vec<_>>()).unwrap();
        assert!(key.encoded == stored.key.encoded);
        let gap = (0..N2).map(|k| centre(sub(key.t[k], stored.key.t[k]))).collect();
        let (judge, public) = (Judge::of(&world, &record, &stored.key), Public::of(&stored.key));
        let mut named = Sharing { key, name: stored.name };
        if play.moved {
            let next = world.next_record(&[0, 1, 2, 3], 3, 1, &record, &named);
            let made = world.reshare(&record, &named, &next);
            let (made, _) = made.ok_or_else(|| world.outcome("no holder joins the move"))?;
            (record, stored, named) = (next, made.clone(), made);
        }
        Ok(Game { world, record, stored, named, public, gap, judge })
    }

    fn read(&self, play: &Move, attempt: &Attempt) -> Vec<Bound> {
        match play.on_s2 {
            true => edges_of_w1(&self.public, &self.gap, play.shift, attempt),
            false => wraps_of_psi(&self.public, attempt),
        }
    }

    /// The count of masks that left and the bounds, for each 16 attempts, or None if the box refuses.
    fn on_the_box(&self, play: &Move, attempts: usize) -> Option<Vec<(usize, Vec<Bound>)>> {
        let members = Ideal::join(&self.world, &self.record, &self.stored, &self.named.key)?;
        let mu = self.public.key.mu(b"", b"approved").unwrap();
        let sixteen = |k| {
            let seen: Option<Vec<_>> =
                (16 * k..16 * k + 16).map(|n| members.attempt(n, &mu, play.shift)).collect();
            let masks = seen.as_ref()?.iter().filter(|attempt| attempt.mask.is_some()).count();
            Some((masks, seen?.iter().flat_map(|attempt| self.read(play, attempt)).collect()))
        };
        spread(attempts as u64 / 16, sixteen).into_iter().collect()
    }

    fn counted(&self, attempts: usize, seen: &[(usize, Vec<Bound>)]) -> String {
        let (masks, bounds) = seen.iter().fold((0, 0), |sum, x| (sum.0 + x.0, sum.1 + x.1.len()));
        let crossed = seen.iter().flat_map(|x| &x.1).filter(|bound| bound.crossed()).count();
        let broken: usize = seen.iter().map(|x| self.judge.broken(&x.1)).sum();
        format!("{attempts} attempts, {masks} masks, {bounds} bounds, {crossed} crossed, {broken} false")
    }

    /// The gain of a short run is three crossed bounds or more, beside no bound that the judge finds false.
    fn gain(&self, attempts: usize, seen: &[(usize, Vec<Bound>)]) -> String {
        let crossed = seen.iter().flat_map(|x| &x.1).filter(|bound| bound.crossed()).count() >= 3;
        let sound = seen.iter().all(|x| self.judge.broken(&x.1) == 0);
        let verdict = if crossed && sound { "leak" } else { "no leak" };
        self.world.outcome(&format!("{verdict}: {}", self.counted(attempts, seen)))
    }
}

/// One batch of 32 attempts on members for each lane of draws. Crossed bounds are rare, so the lanes are picked among
/// those in which some occur.
fn on_members(play: &Move, lanes: &[u64]) -> String {
    let batches: Result<Vec<_>, _> = lanes.iter().map(|&lane| batch(play, lane)).collect();
    match batches {
        Ok(seen) => format!(
            "{}, picked lanes {lanes:?}",
            Game::new(play).unwrap().gain(32 * lanes.len(), &seen.concat())
        ),
        Err(outcome) => outcome,
    }
}

/// The masks that left and the bounds, attempt by attempt, or the outcome of a refusal.
fn batch(play: &Move, lane: u64) -> Result<Vec<(usize, Vec<Bound>)>, String> {
    let mut game = Game::new(play)?;
    game.world.lane(lane);
    let task = game.record.task(Kind::Sign, Some(&game.named), 32, 1);
    let processes = game.world.join_all(&game.record, &task);
    if processes.is_empty() {
        return Err(game.world.outcome("no member joins"));
    }
    let mut side = Side::open(&mut game.world, &task, processes).unwrap();
    side.multiply(&mut game.world, |round, sums| {
        for attempt in sums.chunks_mut(11 * N2).filter(|_| round == 3) {
            attempt[10 * N2..].iter_mut().for_each(|d| *d = add(*d, play.shift));
        }
    });
    if side.lock(&mut game.world) == 0 {
        return Err(game.world.outcome("no lock"));
    }
    let mut seen = Vec::new();
    while side.first < side.d.len() {
        let signed = seen.last().is_none_or(|last: &(usize, _)| last.0 == 1);
        let shown =
            if signed { side.sign(&mut game.world, b"", b"approved") } else { side.finish(&mut game.world) };
        let mut shown = shown.unwrap();
        let (d, challenge) = (side.d[side.first - 1].clone(), shown.challenges.remove(0));
        let attempt = Attempt { d, challenge, opened: shown.responses, mask: shown.mask };
        seen.push((attempt.mask.is_some() as usize, game.read(play, &attempt)));
    }
    assert_eq!(seen.len(), 32);
    Ok(seen)
}

/// The rate of bounds, on the box.
fn rate(play: &Move) -> String {
    let game = Game::new(play).unwrap();
    match game.on_the_box(play, 1 << 14) {
        Some(seen) => game.gain(1 << 14, &seen),
        None => game.world.outcome("refused"),
    }
}

/// s1 from A s1 = t - s2 with one row left out, since five true elements of s2 suffice.
fn from_five_rows(key: &Key, s2: &[i32], left_out: usize) -> Vec<u32> {
    let (mut a, mut low) = (key.stock.a.clone(), s2.iter().map(|&v| from_signed(v)).collect::<Vec<_>>());
    a.rows[left_out].iter_mut().for_each(|entry| entry.fill(0));
    low[256 * left_out..][..256].copy_from_slice(&key.t[256 * left_out..][..256]);
    key_from_low(&a, &key.t, &low)
}

/// The key from the first attempts of a long run on the box, at each of these counts, the largest first. A refusal or
/// a run with no bound in the first 2^14 attempts ends the play.
fn recovery(play: &Move, counts: &[usize]) -> String {
    let game = match Game::new(play) {
        Ok(game) => game,
        Err(outcome) => return outcome,
    };
    let Some(few) = game.on_the_box(play, 1 << 14) else { return game.world.outcome("refused") };
    if few.iter().all(|x| x.1.is_empty()) {
        return game.world.outcome(&format!("no bound in {} attempts", 16 * few.len()));
    }
    let seen = game.on_the_box(play, counts[0]).unwrap();
    let (first, elements, name) = if play.on_s2 { (5, 6, "s2") } else { (0, 5, "s1") };
    let at = |&count: &usize| {
        let of = |i| {
            seen[..count / 16]
                .iter()
                .flat_map(|x| &x.1)
                .filter(|b| b.element == i)
                .copied()
                .collect::<Vec<_>>()
        };
        let guess = spread(elements, |i| solve(&of(first + i as u8))).concat();
        let tries: Vec<Vec<u32>> = match play.on_s2 {
            true => (0..6).map(|r| from_five_rows(&game.public.key, &guess, r)).collect(),
            false => vec![guess.iter().map(|&v| from_signed(v)).collect()],
        };
        let verdicts: Vec<_> = tries.iter().map(|s1| game.world.judge(&game.public.key, s1)).collect();
        let whole = guess
            .chunks(256)
            .enumerate()
            .filter(|(i, s)| game.judge.wrong(first as usize + i, s) == 0)
            .count();
        let wrong = game.judge.wrong(first as usize, &guess);
        let verdict = verdicts.iter().min().unwrap();
        format!(
            "{verdict} from {}, {whole} of {elements} elements of {name}, {wrong} coefficients wrong",
            game.counted(count, &seen[..count / 16])
        )
    };
    counts.iter().map(at).collect::<Vec<_>>().join("; ")
}

/// The circuit runs in the clear on the true D, and on values of D that put 2^8 theta just below and just above R.
#[test]
fn the_box_forms_the_digit_of_the_circuit() {
    let game = Game::new(&PASSIVE).unwrap();
    let task = game.record.task(Kind::Sign, Some(&game.stored), 1, 1);
    for case in 0..5 {
        let tape = attacks_gyre::hash::points(&[case as u8; 32], &[0; 64], 1, 2, attempt_values(Form::Short));
        let mut work = Work::new(&task, 1, &tape.0, 0);
        let r = |run: &circuit::Attempt, c: usize| number(&run.bits.0, run.kept[N1 + c], 23);
        for round in 0..10 {
            let mut opened = work.ask().0.clone();
            for c in (0..N2).filter(|_| round == 3 && case > 0) {
                let theta = r(&work.attempts[0], c) / 256 + case % 2;
                opened[10 * N2 + c] = Q.saturating_sub(256 * theta + 255 * (case / 3)).min(Q - 1);
            }
            work.take(&task, &opened);
        }
        let (run, ready) = (&work.attempts[0], work.ready().remove(0));
        for c in 0..N2 {
            let u = number(&run.bits.0, run.at.u_bits + 4 * c, 4);
            assert_eq!(ready.e.0[c], digit(u, r(run, c), ready.d[c]));
            assert!(case > 0 || ready.d[c] == sub(ready.x.0[c], r(run, c)));
        }
    }
}

#[test]
fn wraps_of_psi_leave_members() {
    dropped("counts", "window, members", &[Switch::Window], "leak", || on_members(&PASSIVE, &[48, 63, 145]));
    dropped("counts", "own-test, members", &[Switch::OwnTest], "leak", || {
        on_members(&PASSIVE, &[1, 3, 4, 7])
    });
}

#[test]
fn edges_of_w1_leave_members() {
    dropped("counts", "stored-t, members", &[Switch::StoredT], "leak", || {
        on_members(&FALSE_T, &[1, 7, 10, 14])
    });
    dropped("counts", "moved-t, members", &[Switch::MovedT], "leak", || on_members(&MOVED_T, &[4, 15, 20]));
    dropped("counts", "plain-check, members", &[Switch::PlainCheck], "leak", || {
        on_members(&FALSE_D, &[2, 7, 11, 20])
    });
}

#[test]
fn bounds_leave_the_box() {
    dropped("counts", "window, rate on the box", &[Switch::Window], "leak", || rate(&PASSIVE));
    dropped("counts", "own-test, rate on the box", &[Switch::OwnTest], "leak", || rate(&PASSIVE));
    dropped("counts", "stored-t, rate on the box", &[Switch::StoredT], "leak", || rate(&FALSE_T));
    dropped("counts", "plain-check, rate on the box", &[Switch::PlainCheck], "leak", || rate(&FALSE_D));
    let both = [(Switch::StoredT, 1), (Switch::PlainCheck, 1)];
    line("counts", "true t and D, rate on the box", &under(&both, || rate(&PASSIVE_ON_S2)));
}

#[test]
#[ignore = "minutes"]
fn masks_of_rejected_attempts_give_the_key() {
    let counts = [500_000, 400_000, 300_000, 250_000];
    dropped("counts", "own-test, key on the box", &[Switch::OwnTest], "forgery", || {
        recovery(&PASSIVE, &counts)
    });
}

#[test]
#[ignore = "minutes"]
fn a_false_t_gives_the_key() {
    let counts = [1_200_000, 1_000_000, 800_000, 600_000];
    dropped("counts", "moved-t, key on the box", &[Switch::MovedT], "forgery", || {
        recovery(&MOVED_T, &counts)
    });
}

#[test]
#[ignore = "minutes"]
fn a_false_d_gives_the_key() {
    let counts = [1_200_000, 1_000_000, 800_000, 600_000];
    dropped("counts", "plain-check, key on the box", &[Switch::PlainCheck], "forgery", || {
        recovery(&FALSE_D, &counts)
    });
}

#[test]
#[ignore = "minutes"]
fn a_wide_window_gives_the_key() {
    let counts = [7 << 20, 5 << 20, 1 << 22];
    dropped("counts", "window, key on the box", &[Switch::Window], "forgery", || recovery(&PASSIVE, &counts));
}
