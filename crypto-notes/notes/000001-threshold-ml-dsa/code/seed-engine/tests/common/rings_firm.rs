//! A firm batch and a firm run on values modulo 2^n, with their drivers, which take the feature lab.
#![cfg_attr(not(feature = "lab"), allow(unused_imports))]
use super::firm::{End, Moves, coins, request};
use seed_engine::firm::crew::Crew;
use seed_engine::firm::dispute::{Held, Outer, Read};
use seed_engine::firm::tally::Birth;
use seed_engine::keys::{Keys, Terms};
use seed_engine::program::{Check, Family, Form, Parties, Plan, Program, Public, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Set, gr, lifts};

/// The values of a wire modulo 2^n in a slot, from these points.
pub fn read(t: &Terms, n: usize, slot: usize, points: &[(usize, Vec<u64>)]) -> Vec<u64> {
    let (e, from) = (t.small(), points.iter().fold(0, |s, p| s | 1 << p.0));
    let mut sum = vec![0; points[0].1.len()];
    for (j, x) in points {
        gr::add_scaled(e, &mut sum, x, &gr::lagrange(e, from, *j, t.slot(slot)), 32);
    }
    lifts::cut(&mut sum, n);
    let count = sum.len() / e.m;
    assert!(sum[count..].iter().all(|&x| x == 0), "a value lies outside the base ring");
    sum.truncate(count);
    sum
}

/// In one slot: a lifted source modulo 2^22, a lifted product a b modulo 2^13, and their sum o + 512 a b less a mask.
pub struct Cell {
    pub slot: usize,
    pub free: (Wire, Public),
    pub under: (Wire, Public, Public),
    pub bits: [Wire; 3],
    pub mask: Wire,
    pub covered: Wire,
    pub shown: Public,
}

pub struct Wide {
    pub terms: Terms,
    pub plan: Plan,
    pub lanes: usize,
    pub cells: Vec<Cell>,
}

impl Wide {
    pub fn new(t: &Terms, preparers: Set, lanes: usize) -> Wide {
        let (mut p, mut cells) = (Program::firm(t, preparers), Vec::new());
        p.check_ring(22);
        for slot in 0..preparers.count_ones() as usize - 2 * t.f {
            p.turn_to(slot);
            let lift = |p: &mut Program, n| {
                let rho = p.source(Family::All, Ring::Z(n), lanes);
                (rho, p.open(Form::product(rho, rho, Some(rho)), preparers, 0))
            };
            let (free, (rho, square)) = (lift(&mut p, 22), lift(&mut p, 13));
            let [a, b] = [0; 2].map(|_| p.source(Family::All, Ring::Bit, lanes));
            let (and, kept) = p.keep_under(Form::product(a, b, None), preparers, 0, rho);
            [a, b, and].iter().for_each(|&w| p.output(w));
            let (mask, covered) =
                (p.source(Family::All, Ring::Z(22), lanes), p.given(Ring::Z(22), lanes, 1, 0));
            let shown = p.open(Form::linear(covered), preparers, 1);
            cells.push(Cell {
                slot,
                free,
                under: (rho, square, kept),
                bits: [a, b, and],
                mask,
                covered,
                shown,
            });
        }
        Wide { terms: *t, plan: p.finish().expect("a plan"), lanes, cells }
    }

    pub fn before(&self, run: &mut Run) {
        for c in self.cells.iter().take(if run.done() == 1 { 99 } else { 0 }) {
            let mut x: Vec<u64> = run.wide(c.mask).iter().map(|x| x.wrapping_neg()).collect();
            lifts::add_even(&mut x, run.wide(c.free.0), run.public_wide(c.free.1), None, 1);
            let kept = Some(run.public_bits(c.under.2));
            lifts::add_even(&mut x, run.wide(c.under.0), run.public_wide(c.under.1), kept, 512);
            run.give_wide(c.covered, x);
        }
    }

    /// The false values among those that opened.
    pub fn wrong(&self, end: &End) -> usize {
        let (t, all): (_, Vec<_>) = (&self.terms, end.ids.iter().copied().zip(&end.runs).collect());
        let wide = |w, n, s| {
            read(t, n, s, &all[..t.f + 1].iter().map(|x| (x.0, x.1.wide(w).to_vec())).collect::<Vec<_>>())
        };
        let mut out = 0;
        for c in &self.cells {
            let [a, b, and] =
                c.bits.map(|w| super::firm::read(t, Ring::Bit, self.lanes, c.slot, &all[..t.f + 1], w));
            let (o, r) = (wide(c.free.0, 1, c.slot), wide(c.mask, 22, c.slot));
            let shown = end.relay.public_wide(c.shown);
            let want = |l: usize| (o[l] + 512 * (a[l] & b[l]) as u64).wrapping_sub(r[l]) & gr::mask(22);
            out += (0..self.lanes).filter(|&l| and[l] != a[l] & b[l] || shown[l] != want(l)).count();
        }
        out
    }
}

/// The reading of given wires, from the replies of a party or of the coordinator.
pub struct Seen<'a>(pub &'a Wide, pub Vec<[Vec<u64>; 3]>);

impl<'a> Seen<'a> {
    pub fn new(
        play: &'a Wide,
        wide: &dyn Fn(Public) -> Vec<u64>,
        bits: &dyn Fn(Public) -> Vec<u64>,
    ) -> Seen<'a> {
        Seen(play, play.cells.iter().map(|c| [wide(c.free.1), wide(c.under.1), bits(c.under.2)]).collect())
    }
}

impl Outer for Seen<'_> {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        let i = self.0.cells.iter().position(|c| c.covered == w).unwrap();
        let (c, seen) = (&self.0.cells[i], &self.1[i]);
        let kept = seen[2][lane / 64] >> (lane % 64) & 1;
        let (a, b) = (lifts::line(seen[0][lane], 0, 1), lifts::line(seen[1][lane], kept, 512));
        let lanes = [(c.mask, u32::MAX), (c.free.0, a.0 as u32), (c.under.0, b.0 as u32)];
        (lanes.iter().map(|x| (Read::Lane(x.0, lane), x.1)).collect(), a.1.wrapping_add(b.1) as u32)
    }
}

impl Held for Seen<'_> {
    fn carried(&self, _: usize) -> Option<u32> {
        None
    }
}

#[cfg(feature = "lab")]
fn drive(
    keys: &[Keys],
    mut end: End,
    mut sent: Vec<Vec<u8>>,
    steps: usize,
    before: &dyn Fn(&mut Run),
    moves: Moves,
) -> End {
    let batch = end.runs[0].phase() == Phase::Joining;
    for step in 0..steps {
        end.sent.iter_mut().zip(&sent).for_each(|(sum, m)| *sum += m.len());
        (moves.sent)(step, &mut sent, &mut end.runs);
        end.steps = step;
        let taken =
            if batch || step > 0 { end.relay.round_firm(&sent) } else { end.relay.round_with(&sent, b"set") };
        let mut replies = match taken {
            Ok(replies) => replies,
            Err(why) => {
                end.fault = Some(why);
                break;
            }
        };
        (moves.lie)(step, &sent, &mut replies);
        for (i, (run, &j)) in end.runs.iter_mut().zip(&end.ids).enumerate() {
            let mut next = || {
                if batch && step + 1 == steps {
                    return run.finish(&replies[i]).map(|_| Vec::new());
                }
                run.take(&keys[j], &replies[i])?;
                if step + 1 == steps {
                    return Ok(Vec::new());
                }
                if run.phase() == Phase::Working {
                    before(run);
                    run.prepare_only()?;
                    (moves.alter)(step + 1, j, run);
                }
                run.send(&keys[j])
            };
            match next() {
                Ok(message) => sent[i] = message,
                Err(why) => end.stops[i] = Some((step, why)),
            }
        }
        if end.stops.iter().any(Option::is_some) {
            break;
        }
    }
    end
}

fn fresh(ids: Vec<usize>, runs: Vec<Run>, relay: Relay) -> End {
    let (stops, sent) = (vec![None; ids.len()], vec![0; ids.len()]);
    End { ids, runs, relay, stops, fault: None, sent, steps: 0 }
}

/// A batch, which ends at the first refusal or fault.
#[cfg(feature = "lab")]
pub fn batch(keys: &[Keys], crews: &[Crew], play: &Wide, number: u8, moves: Moves) -> End {
    let (plan, ids) = (&play.plan, play.plan.targets());
    let (salts, request) = request(keys, plan.parties().preparers, number);
    let relay = Relay::new(plan.clone(), &Birth::of(&request, b"held").rid());
    let start = |(i, salt): (usize, _)| {
        let (j, asked) = (ids[i], (&request, &b"held"[..]));
        Run::start_firm_without(
            &keys[j],
            &crews[i],
            salt,
            asked,
            (plan.clone(), moves.rules),
            &coins(j, number),
        )
    };
    let (runs, sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(|x| start(x).unwrap()).unzip();
    drive(keys, fresh(ids, runs, relay), sent, plan.rounds() + 3, &|run| play.before(run), moves)
}

/// A run that opens x star s plus r in each slot, on points that sources outside a batch give.
pub struct Star {
    pub plan: Plan,
    pub check: Check,
    pub cells: Vec<([Wire; 3], Public)>,
    pub points: Vec<Vec<[Vec<u64>; 3]>>,
}

impl Star {
    pub fn new(keys: &[Keys], online: Set, polys: usize, groups: usize) -> Star {
        let (t, counts) = (&keys[0].terms, [256 * polys * groups, 256 * polys, 256 * groups]);
        let (mut p, span) = (Program::firm_run(t, online), online.count_ones() as usize - 2 * t.f);
        let all = (1 << t.n) - 1;
        let mut from =
            Program::new(t, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: false });
        p.check_ring(17);
        p.named(0, 0);
        p.pack(true);
        let (mut cells, mut drawn) = (Vec::new(), Vec::new());
        for slot in 0..span {
            p.turn_to(slot);
            from.turn_to(slot);
            drawn.push(counts.map(|n| from.source(Family::All, Ring::Z(17), n)));
            let [x, s, r] = counts.map(|n| p.given(Ring::Z(17), n, 0, 0));
            let form = Form { products: Vec::new(), linear: Some(r), star: Some((x, s)) };
            cells.push(([x, s, r], p.open(form, online, 0)));
        }
        p.append(1, 3);
        let check = p.tally(1, 1);
        let from = from.outside().unwrap();
        let one = |k: &Keys| {
            let all = seed_engine::draw::outside(k, &from, &[8; 64]);
            drawn.iter().map(|d| d.map(|w| all.p(w).to_vec())).collect()
        };
        Star { plan: p.grow().expect("a plan"), check, cells, points: keys.iter().map(one).collect() }
    }

    pub fn wrong(&self, t: &Terms, end: &End) -> usize {
        let mut out = 0;
        for (slot, c) in self.cells.iter().enumerate() {
            let value = |k: usize| {
                read(
                    t,
                    17,
                    slot,
                    &(0..t.f + 1).map(|j| (j, self.points[j][slot][k].clone())).collect::<Vec<_>>(),
                )
            };
            let ([x, s, r], shown) = ([0, 1, 2].map(value), end.relay.public_wide(c.1));
            for (i, &got) in shown.iter().enumerate().step_by(37) {
                let mut want = r[i];
                for (at, &key) in s.iter().enumerate() {
                    let p = x[s.len() * (i / 256) + at - at % 256 + (at + i) % 256].wrapping_mul(key);
                    want = if at % 256 + i % 256 < 256 { want.wrapping_add(p) } else { want.wrapping_sub(p) };
                }
                out += (want & gr::mask(17) != got) as usize;
            }
        }
        out
    }

    #[cfg(feature = "lab")]
    pub fn run(&self, keys: &[Keys], number: u8, moves: Moves) -> End {
        let ((g, item), ids) = (super::firm::name(number), members(self.plan.parties().preparers));
        let open = |&j: &usize| {
            let plan = (self.plan.clone(), moves.rules);
            let mut run = Run::open_firm_without(&keys[j], &g, &[item], plan, &coins(j, number)).unwrap();
            for (c, x) in self.cells.iter().zip(&self.points[j]) {
                (0..3).for_each(|k| run.give_wide(c.0[k], x[k].clone()));
            }
            run.prepare_only().unwrap();
            (moves.alter)(0, j, &mut run);
            let first = run.send(&keys[j]).unwrap();
            (run, first)
        };
        let mut open = open;
        let (runs, sent): (Vec<_>, Vec<_>) = ids.iter().map(&mut open).unzip();
        let end = fresh(ids, runs, Relay::open(self.plan.clone(), &g));
        drive(keys, end, sent, self.plan.rounds(), &|_| {}, moves)
    }
}
