//! A resumed copy of a helper that is fed false values (specification, section 12). Setting B at 2 of 3. The
//! coordinator and the first helpers are corrupt, and the last helper is copied. No digest covers dealings, and no
//! round of the program waits for an echo, so the copy sends a second message under the covers of the first. The
//! difference shows its points of the bits of the nonce, or of sums of them. Beside h corrupt points and round 2 of a
//! true attempt these give s1. All steps are real. A second process on the same key, task, seed and messages is a
//! copy of the first.
#[path = "support/random.rs"]
mod random;
use attacks_gyre_helped::algebra::{from_transform, from_two, solve};
use attacks_gyre_helped::judge::{KEY, NO_KEY, key, report};
use attacks_gyre_helped::run::Rounds;
use attacks_gyre_helped::world::{Keys, request};
use gyre_helped::circuit::{Attempts, XI_CANDIDATES};
use gyre_helped::deal::{dealings, sent};
use gyre_helped::engine::Helper;
use gyre_helped::field::{HALF, Q, add, inverse, is_non_residue, low_root, mul, neg, of_signed, sub};
use gyre_helped::hand_off::{Sender, collect, shown};
use gyre_helped::key::{N1, poly_of};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{Geometry, lane, point, weights};
use gyre_helped::prepare::Preparer;
use gyre_helped::shows::{Fresh, Out, Program, Show, View};
use gyre_helped::wire::{Reader, Writer};
use random::{Opened, Record, open, record};

/// The bits of the candidates for the nonce are the first fresh values, and their squares the first shows.
const BITS: usize = 23 * XI_CANDIDATES;

/// The circuit of a corrupt helper, which keeps its points of these bits.
struct Keeps(Attempts, Vec<u32>);

impl Program for Keeps {
    fn fresh(&self) -> usize {
        self.0.fresh()
    }

    fn shows(&self) -> [usize; 2] {
        self.0.shows()
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let shows = self.0.ask(fresh);
        if self.1.is_empty() {
            self.1 = shows[..BITS].iter().map(|s| s.pairs[0].0).collect();
        }
        shows
    }

    fn take(&mut self, outs: &[Out]) {
        self.0.take(outs);
    }
}

fn list(bytes: &[u8]) -> Vec<u32> {
    Reader::new(bytes).list(1 << 26).unwrap()
}

const TASK: [u8; 32] = [3; 32];

/// The true run: a batch of one group among m helpers, its hand-off, and two rounds on lane 0.
struct Run {
    keys: Keys,
    geo: Geometry,
    log: Record,
    /// The points of the bits at each corrupt helper.
    held: Vec<Vec<u32>>,
    /// The random dealings of each helper.
    randoms: usize,
    seen: Opened,
}

fn process(keys: &Keys, a: usize, seed: u8) -> Preparer {
    Preparer::for_key(&keys.public, keys.helpers[a].copy(), TASK, &[seed; 32], 1).unwrap()
}

fn true_run(m: usize, h: usize, k: usize, corrupt: usize) -> Run {
    let keys = Keys::generate(&Committee::setting_b(3, 2, m, h, k, k).unwrap(), "helper copy");
    let (public, geo) = (&keys.public, Geometry::new(m, h, k).unwrap());
    let bad = |a: usize| {
        let circuit = Keeps(Attempts::for_key(View::of(geo.to_points[a].clone()), public), Vec::new());
        Helper::new(&geo, a, keys.helpers[a].peers().to_vec(), public.kid(), TASK, &[4; 32], circuit)
    };
    let mut bad: Vec<_> = (0..corrupt).map(bad).collect();
    let mut good: Vec<_> = (corrupt..m).map(|a| process(&keys, a, 4)).collect();
    let mut all: Vec<&mut dyn Rounds> = bad.iter_mut().map(|x| x as _).collect();
    all.extend(good.iter_mut().map(|x| x as &mut dyn Rounds));
    let log = record(&geo, &mut all, &TASK).unwrap();
    let circuit = bad[0].program().unwrap();
    let randoms = dealings(&geo, circuit.fresh() + circuit.shows()[0]);
    let held = bad.iter().map(|x| x.program().unwrap().1.clone()).collect();
    let (rid, kid, mut senders) = (good[0].rid(), public.kid(), Vec::new());
    let ready: Vec<_> = bad.iter_mut().map(|x| x.program_mut().unwrap().0.ready()).collect();
    let part = shown(&ready[0]);
    for (a, group) in ready.into_iter().enumerate() {
        let sender = Sender::from_parts(public, keys.helpers[a].copy(), kid, rid, [m, h, k], vec![group]);
        senders.push(sender.unwrap());
    }
    senders.extend(good.into_iter().map(|x| x.sender(public).unwrap().0));
    let mut signers = keys.signers();
    let bytes = request(&mut signers, 0, &[0, 1], k, &Vec::from_iter(0..m as u32)).encode();
    let replies: Vec<_> = senders.iter_mut().map(|s| s.hand_off(public, &bytes).unwrap()).collect();
    let handed = collect(public, &rid, &part, &bytes, &replies).unwrap();
    (0..2).for_each(|q| assert!(signers[q].take(public, &handed.takes[q]).is_ok()));
    let seen = open(public, &handed, (0, 0), &mut signers, &[]).unwrap();
    Run { keys, geo, log, held, randoms, seen }
}

impl Run {
    /// The verdict on a guess of the nonce of lane 0.
    fn verdict(&self, xi: &[u32]) -> String {
        key(self.keys.public.pk(), &from_two(&self.seen.psi, &self.seen.c_hat, xi, &[0; 256]).unwrap()).into()
    }
}

/// False dealt points. Dealer 0 sends the last helper its points under additive pads with no MAC, so the coordinator
/// adds 1 to each. The copy then squares a + 1 in place of a. One equation is left in the signs of the k lanes of each
/// bit. The second process holds the seed of the first if copied is set, and else another one.
fn false_points(m: usize, h: usize, k: usize, corrupt: usize, copied: bool) -> String {
    let run = true_run(m, h, k, corrupt);
    let (log, j) = (&run.log, m - 1);
    let mut twin = process(&run.keys, j, if copied { 4 } else { 5 });
    for round in &log.to[..2] {
        if let Err(e) = twin.round(&round[j]) {
            return format!("the new process refuses the replay ({e:?})");
        }
    }
    assert_eq!(sent(&run.geo, 0, j, 1, 0), 1);
    let (mut r, mut w) = (Reader::new(&log.to[2][j]), Writer::new());
    for i in 0..m {
        let mut points = r.list(1 << 26).unwrap();
        points.iter_mut().take(if i == 0 { run.randoms } else { 0 }).for_each(|p| *p = add(*p, 1));
        w.values(&points);
        w.bytes(&r.short().unwrap());
    }
    let (moved, first) = (list(&twin.round(&w.finish()).unwrap()[1..]), list(&log.from[2][j][1..]));
    // The signs of the k lanes must give the point of j, on the polynomial through lanes and corrupt points.
    let nodes: Vec<u32> = (0..k).map(lane).chain((0..corrupt).map(point)).collect();
    let (to_j, squares) = (&weights(&nodes, &[point(j)])[0], list(&log.to[3][j]));
    let mut bits = vec![Vec::new(); k];
    for b in 0..BITS {
        // Dealer 0 has the weight 1 in each output.
        let at_j = mul(sub(sub(moved[b], first[b]), 1), HALF);
        let target = (0..corrupt).fold(at_j, |x, a| sub(x, mul(to_j[k + a], run.held[a][b])));
        let term: Vec<u32> = (0..k).map(|s| mul(to_j[s], low_root(squares[b * k + s]).unwrap())).collect();
        let sum = |signs: u32| {
            (0..k).fold(0, |x, s| add(x, if signs >> s & 1 == 1 { term[s] } else { neg(term[s]) }))
        };
        let Some(signs) = (0..1 << k).find(|&signs| sum(signs) == target) else {
            return "no signs fit".into();
        };
        (0..k).for_each(|s| bits[s].push(signs >> s & 1));
    }
    let value = |c: &[u32]| (0..23).fold(0, |x, i| x | c[i] << i);
    run.verdict(&Vec::from_iter(bits[0].chunks(23).map(value).filter(|&v| v < Q).take(N1)))
}

#[test]
fn false_points_give_the_key_beside_h_corrupt_helpers() {
    report("false points, 5 helpers, one lane, two corrupt", &false_points(5, 2, 1, 2, true), KEY);
    report("false points, 7 helpers, two lanes, two corrupt", &false_points(7, 2, 2, 2, true), KEY);
    report("false points, 9 helpers, three lanes, two corrupt", &false_points(9, 2, 3, 2, true), KEY);
}

#[test]
fn false_points_give_no_key_beside_fewer_or_on_a_new_seed() {
    report(
        "false points, 7 helpers, two lanes, one corrupt",
        &false_points(7, 2, 2, 1, true),
        "no signs fit",
    );
    let refused = "the new process refuses the replay (Rule)";
    report("false points, 7 helpers, two corrupt, a new seed", &false_points(7, 2, 2, 2, false), refused);
}

/// False lanes, on one lane. This move also serves among three helpers, where all dealt points come from streams. The
/// copy takes the true dealings. For bits 3 to 11 of each candidate it is then told the square of mu beta in place of
/// that of beta, for a mu under which these roots stay in the lower half. So its show of D moves by 16 A times
/// (1 / mu - 1) times its point of the sum of 2^(i - 3) a_i / (2 beta_i), which is the number that these bits form less
/// 511 / 2. With psi this number gives c s1 modulo 512, unless psi has wrapped modulo q.
fn false_lanes(m: usize, h: usize, corrupt: usize) -> String {
    let run = true_run(m, h, 1, corrupt);
    let (log, j) = (&run.log, m - 1);
    let (mut lanes, range) = (list(&log.to[3][j]), list(&log.to[6][j]));
    let roots: Vec<u32> = lanes[..BITS].iter().map(|&v| low_root(v).unwrap()).collect();
    let low = |c: usize, mu: u32| (3..12).all(|i| mul(mu, roots[23 * c + i]) <= Q / 2);
    let mu: Vec<u32> = (0..XI_CANDIDATES).map(|c| (2..).find(|&mu| low(c, mu)).unwrap()).collect();
    for b in (0..BITS).filter(|b| (3..12).contains(&(b % 23))) {
        lanes[b] = mul(lanes[b], mul(mu[b / 23], mu[b / 23]));
    }
    let (mut twin, mut w, mut last) = (process(&run.keys, j, 4), Writer::new(), Vec::new());
    w.values(&lanes);
    let told = w.finish();
    for n in 0..7 {
        last = twin.round(if n == 3 { &told } else { &log.to[n][j] }).unwrap();
    }
    let (moved, first) = (list(&last[1..]), list(&log.from[6][j][1..]));
    let d: Vec<u32> = (0..N1).map(|n| mul(sub(moved[n], first[n]), inverse(16))).collect();
    let mut hat = [0, 1, 2, 3, 4].map(|r| poly_of(&d, r));
    hat.iter_mut().for_each(mldsa::ring::ntt);
    let a = &run.keys.public.stock().a;
    let row = |r: usize, p: usize| (0..5).map(|i| a.rows[r][i][p]).chain([hat[r][p]]).collect();
    let slots: Vec<_> = (0..256).map(|p| solve((0..5).map(|r| row(r, p)).collect(), 5).unwrap()).collect();
    let gap = from_transform(&Vec::from_iter((0..N1).map(|n| slots[n % 256][n / 256][0])));
    // The points of this sum at j and at the corrupt helpers give its lane.
    let nodes: Vec<u32> = (0..corrupt).map(point).chain([point(j)]).collect();
    let to_lane = &weights(&nodes, &[lane(0)])[0];
    let picks = (0..XI_CANDIDATES).filter(|&c| is_non_residue(range[c])).take(N1);
    let nonce = |(n, c): (usize, usize)| {
        let term = |a: usize, i: usize| mul(run.held[a][23 * c + i], inverse(roots[23 * c + i]));
        let held = |a: usize| (3..12).fold(0, |x, i| add(x, mul(mul(1 << (i - 3), HALF), term(a, i))));
        let at_j = mul(gap[n], inverse(sub(inverse(mu[c]), 1)));
        let signs = (0..corrupt).fold(mul(to_lane[corrupt], at_j), |x, a| add(x, mul(to_lane[a], held(a))));
        let middle = i64::from(add(signs, mul(511, HALF)));
        let product = (i64::from(run.seen.psi[n] >> 3) - middle + 256).rem_euclid(512) - 256;
        sub(run.seen.psi[n], of_signed(8 * product))
    };
    run.verdict(&Vec::from_iter(picks.enumerate().map(nonce)))
}

#[test]
fn false_lanes_give_the_key_beside_h_corrupt_helpers() {
    report("false lanes, 3 helpers, one corrupt", &false_lanes(3, 1, 1), KEY);
    report("false lanes, 5 helpers, two corrupt", &false_lanes(5, 2, 2), KEY);
    report("false lanes, 5 helpers under the bound 2, one corrupt", &false_lanes(5, 2, 1), NO_KEY);
}
