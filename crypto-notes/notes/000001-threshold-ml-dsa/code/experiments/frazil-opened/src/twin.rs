//! A twin of a holder. It runs the holder's batch a second time, on the same share, seeds, salt and replies, by section
//! 4 of specs/frazil.md, and keeps the points that the holder hides or erases.
use frazil::batch::{Layout, Lift};
use frazil::draw::{self, Drawn};
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::PLACES;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::run::Run;
use seed_engine::{large, lifts};

/// The batch of a twin.
pub struct Batch {
    /// The run of the engine.
    pub run: Run,
    /// The wires of the crate's program.
    pub layout: Layout,
    order: Order,
    /// The sources that are held in several forms.
    pub drawn: Drawn,
    /// By slot the planes of x_1 and x_2.
    pub x: Vec<[Vec<u64>; 2]>,
    /// By slot the planes of o and of the low part of the coin.
    pub coin: Vec<[Vec<u64>; 2]>,
}

fn add(run: &Run, lift: &Lift, weight: u64, to: &mut [u64]) {
    let drawn = run.wide(lift.drawn);
    let Some(square) = lift.square else {
        return to.iter_mut().zip(drawn).for_each(|(y, x)| *y = y.wrapping_add(x.wrapping_mul(weight)));
    };
    let kept = lift.kept.map(|k| run.public_bits(k));
    lifts::add(to, drawn, run.public_wide(square), kept, weight).expect("even squares");
}

/// The number with these lifted bits, lowest first.
fn number(run: &Run, bits: &[Lift], len: usize) -> Vec<u64> {
    let mut out = vec![0; len];
    bits.iter().enumerate().for_each(|(i, bit)| add(run, bit, 1 << i, &mut out));
    out
}

/// The same less 2^w - 1 times the sign, which is the last lift.
fn place(run: &Run, lifts: &[Lift], len: usize) -> Vec<u64> {
    let (w, mut out) = (lifts.len() - 1, number(run, &lifts[..lifts.len() - 1], len));
    add(run, &lifts[w], 1u64.wrapping_sub(1 << w), &mut out);
    out
}

impl Batch {
    /// Joins a request on the salt from these bytes.
    pub fn join((share, keys): &(Share, Keys), fresh: &[u8; 64], request: &[u8]) -> (Batch, Vec<u8>) {
        let (group, request) = (share.group(), Request::decode(request).expect("a request"));
        let order = Order::decode(&group.profile, &request.body).expect("an order");
        let (layout, plan) = Layout::new(&group.profile, &keys.terms, &order, 0).expect("a plan");
        let salt = Salt::draw(keys, &group.kid, fresh);
        let (run, out) = Run::start(keys, salt, &request, &[], plan).expect("a run");
        (Batch { run, layout, order, drawn: Drawn::default(), x: Vec::new(), coin: Vec::new() }, out)
    }

    /// Takes a reply, and gives the next message.
    pub fn step(&mut self, (share, keys): &(Share, Keys), reply: &[u8]) -> Vec<u8> {
        let Batch { run, layout, drawn, .. } = self;
        run.take(keys, reply).expect("a reply");
        let (done, (_, ring, gamma)) = (run.done(), share.points());
        if done == 0 {
            *drawn = draw::batch(keys, &share.group().profile, &self.order, &run.rid(), 0);
            for (wire, own) in layout.gammas.iter().zip(&drawn.attempts) {
                run.give_large(
                    wire.0,
                    gamma.iter().zip(&own.gamma).map(|(a, b)| large::sub(*a, *b)).collect(),
                );
            }
            for (s, wires) in layout.nonces.iter().enumerate() {
                run.give_wide(wires.minus, drawn.r[s].iter().map(|r| r.wrapping_neg()).collect());
                run.give_wide(wires.key, ring[s].clone());
            }
        }
        for (s, wires) in layout.nonces.iter().enumerate() {
            if done == run.plan().ready(wires.x) {
                let x = [0, 1].map(|a| place(run, &wires.lifts[a], drawn.r[s].len() / 256 * PLACES[a]));
                let runs = x[0].chunks(PLACES[0]).zip(x[1].chunks(PLACES[1]));
                let both = runs.flat_map(|(a, b)| a.iter().copied().chain(b.iter().map(|b| b << 1)));
                run.give_wide(wires.x, both.collect());
                self.x.push(x);
            }
        }
        for (s, wires) in layout.kits.iter().enumerate() {
            if done == run.plan().ready(wires.covered) {
                let mask = &drawn.scaled[s];
                let [o, low] = [&wires.circle, &wires.low].map(|bits| number(run, bits, mask.len()));
                let covered = (0..o.len()).map(|i| o[i].wrapping_sub(low[i]).wrapping_sub(mask[i]));
                run.give_wide(wires.covered, covered.collect());
                self.coin.push([o, low]);
            }
        }
        run.send(keys).expect("a message")
    }

    /// Takes the last reply, and gives the last digest.
    pub fn finish(&mut self, reply: &[u8]) -> Digest {
        self.run.finish(reply).expect("a pass")
    }
}
