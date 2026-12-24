//! The bound on helpers (specification, sections 1 and 8). Setting B at 2 of 3. The last two helpers and the
//! coordinator are corrupt. Among four helpers the two honest points do not fix a polynomial of degree 2, so the
//! corrupt helpers answer last and open any value: zeros in the checks, and then the rho and t of a key of their own.
//! The coordinator puts 1 in all lanes of the circuit, which is a square and a cube. The control has five helpers.
//! The corrupt helpers hand out zeros, so the holders' shares do not fit the chosen key. All honest parties are real.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::judge::{key, report};
use gyre_helped::engine::{self, Helper};
use gyre_helped::extension::F11;
use gyre_helped::hash::{Digest, bytes_of, digest, short};
use gyre_helped::image::image;
use gyre_helped::key::Public;
use gyre_helped::keycircuit::{KeyCircuit, Sigmas};
use gyre_helped::keygen::{Committee, Step, first_message, relay};
use gyre_helped::levels::{BLIND, mask_seeds};
use gyre_helped::links::{Linking, Links};
use gyre_helped::pack::{Geometry, point};
use gyre_helped::shows::Program;
use gyre_helped::wire::{Reader, Writer};
use support::*;

/// The list of values that follows the first byte of a reply.
fn list_in(reply: &[u8]) -> Vec<u32> {
    Reader::new(&reply[1..]).list(1 << 20).unwrap()
}

/// A corrupt helper.
struct Rogue {
    c: Committee,
    me: usize,
    name: Digest,
    linking: Linking,
    links: Option<Links>,
    circuit: Option<Helper<KeyCircuit>>,
    products: Option<Helper<Sigmas>>,
    /// The digest of the last batch once its last opening is out, and the digest of the run.
    batch: Option<Digest>,
    run: Digest,
}

impl Rogue {
    fn absorb(&mut self, bytes: &[u8]) {
        self.run = digest(b"gyre-helped/keygen-common", &[&self.run, bytes]);
    }

    /// Its points of the polynomials of degree 2 through the lists of helpers 0 and 1 and the given values at 0.
    fn fitted(&self, honest: &[Vec<u8>], values: &[u32]) -> Vec<u32> {
        let lists = [values, &list_in(&honest[0]), &list_in(&honest[1])];
        columns_at(point(self.me), &[0, point(0), point(1)], &lists)
    }

    fn opened(&self, tag: u8, honest: &[Vec<u8>]) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(&[tag]);
        w.values(&self.fitted(honest, &vec![0; list_in(&honest[0]).len()]));
        w.finish()
    }

    fn sealed(&self, stage: u32, points: &[u32]) -> Vec<u8> {
        let (mut w, keys) = (Writer::new(), &self.links.as_ref().unwrap().lasting);
        w.bytes(&[20]);
        w.values(points);
        for b in 0..self.c.helpers {
            w.bytes(&seal(&keys[b], &self.name, (self.me, b), stage, &self.run, &bytes_of(points)));
        }
        w.finish()
    }

    /// A batch on its run keys, under the task that the word gives, with its first reply.
    fn batch<P: Program>(&self, geo: &Geometry, word: &[u8], program: P) -> (Helper<P>, Vec<u8>) {
        let task = short(b"gyre-helped/keygen-batch", &[&self.name, word]);
        let keys = self.links.as_ref().unwrap().run[..geo.m].to_vec();
        let mut helper = Helper::new(geo, self.me, keys, self.name, task, &[0; 32], program);
        let reply = helper.round(geo, &task).unwrap();
        (helper, reply)
    }

    /// A step of a batch. It runs the crate's helper up to the last opening, where it fits zeros, and then echoes on
    /// the digest of the honest helpers. None once the honest helpers have passed.
    fn step<P: Program>(
        &mut self,
        geo: &Geometry,
        helper: &mut Helper<P>,
        message: &[u8],
        honest: &[Vec<u8>],
    ) -> Option<Vec<u8>> {
        if let Some(batch) = self.batch.take() {
            self.absorb(&batch);
            return None;
        }
        if helper.step() != engine::Step::Final {
            let reply = helper.round(geo, message).unwrap();
            return Some(if helper.step() == engine::Step::Final { self.opened(4, honest) } else { reply });
        }
        let dg = digest(b"gyre-helped/common", &[&helper.digest(), message]);
        let (mut w, keys) = (Writer::new(), &self.links.as_ref().unwrap().run);
        w.bytes(&[2]);
        w.number(geo.m);
        for b in 0..geo.m {
            let [from, to, stage] = [self.me as u32, b as u32, u32::MAX].map(u32::to_le_bytes);
            w.values(&[]);
            w.bytes(&short(b"gyre-helped/echo", &[&keys[b], &helper.rid(), &from, &to, &stage, &dg]));
        }
        self.batch = Some(dg);
        Some(w.finish())
    }

    /// The last reply: MACs on kid and the image, and zeros as its hand-off to the holders.
    fn last(&self, rho: &[u8; 32], t: &[u32]) -> Vec<u8> {
        let (c, keys) = (&self.c, &self.links.as_ref().unwrap().lasting);
        let public = Public::new(rho, t, &[0; 64], c.shape()).unwrap();
        let kid = digest(b"gyre-helped/kid", &[&self.name, &self.run, &shape(c), public.pk()]);
        let (mut w, points, image) = (Writer::new(), vec![0; c.handed()], image(&public));
        w.bytes(&[21]);
        (0..c.helpers).for_each(|b| w.bytes(&seal(&keys[b], &self.name, (self.me, b), 2, &kid, &image)));
        w.bytes(rho);
        w.values(t);
        w.bytes(&self.run);
        w.values(&points);
        for j in 0..c.holders {
            let seeded = mask_seeds(c.holders, c.threshold, self.me).contains(&j);
            let masks = &points[..if seeded { 0 } else { c.handed() }];
            let body = handed(&image, (rho, t), &points, masks);
            w.values(masks);
            w.bytes(&seal(&keys[c.helpers + j], &self.name, (self.me, c.helpers + j), 3, &kid, &body));
        }
        w.finish()
    }

    /// Its reply at the step at which the honest helpers stood, once their replies are in.
    fn reply(
        &mut self,
        step: Step,
        message: &[u8],
        honest: &[Vec<u8>],
        rho: &[u8; 32],
        t: &[u32],
    ) -> Vec<u8> {
        let geo = self.c.geometry().unwrap();
        // Lists under seals enter the digest at three bytes a value.
        if matches!(step, Step::CoinEcho | Step::Rho | Step::Vector) {
            let mut r = Reader::new(message);
            let mut list = |_| bytes_of(&(r.list(1 << 20).unwrap(), r.short().unwrap()).0);
            let all: Vec<u8> = (0..geo.m).flat_map(&mut list).collect();
            self.absorb(&all);
        } else if matches!(step, Step::Coin | Step::Form) {
            self.absorb(message);
        }
        match step {
            Step::Start => [vec![16], self.linking.first().unwrap()].concat(),
            Step::Keys => [vec![17], self.linking.second(message).unwrap()].concat(),
            Step::Ciphers => {
                let links = self.links.insert(self.linking.third(message).unwrap());
                dealing(&self.c, self.me, &links.run[..geo.m], &self.name, &[0; BLIND])
            }
            Step::Deals => {
                let (helper, reply) = self.batch(&geo, b"circuit", KeyCircuit::new());
                self.circuit = Some(helper);
                reply
            }
            Step::Circuit => {
                let mut helper = self.circuit.take().unwrap();
                let reply = self.step(&geo, &mut helper, message, honest);
                self.circuit = Some(helper);
                reply.unwrap_or_else(|| self.opened(19, honest))
            }
            Step::Coin => self.sealed(4, &[]),
            Step::CoinEcho => self.opened(19, honest),
            Step::Form => self.sealed(0, &self.fitted(honest, &rho.map(u32::from))),
            Step::Rho => self.sealed(1, &self.fitted(honest, t)),
            Step::Vector => {
                let zeros = Sigmas::new(vec![vec![F11::ZERO; 256]; self.c.holders], vec![F11::ZERO; 256]);
                let (helper, reply) = self.batch(&geo, b"products", zeros);
                self.products = Some(helper);
                reply
            }
            Step::Products => {
                let mut helper = self.products.take().unwrap();
                let reply = self.step(&geo, &mut helper, message, honest);
                self.products = Some(helper);
                reply.unwrap_or_else(|| self.last(rho, t))
            }
            _ => Vec::new(),
        }
    }
}

fn play(m: usize) -> String {
    let c = Committee { holders: 3, threshold: 2, helpers: m, corrupt: 2, lanes: 1, level: 1, shared: false };
    let mut parties = match start(&c, &first(m + 3)) {
        Ok(parties) => parties,
        Err(e) => return format!("the committee is refused ({e:?})"),
    };
    let keys = list(&first(m + 3));
    let name = name(&c, &keys);
    let rogue = |me: usize| {
        let linking = Linking::new(me, &name, keys.clone(), &lasting(me), &[1; 32], &[2; 32]).unwrap();
        Rogue { c, me, name, linking, links: None, circuit: None, products: None, batch: None, run: name }
    };
    let (mut rogues, (rho, s1, t)) = ([rogue(m - 2), rogue(m - 1)], own_key());
    let mut due = first_message(&c, &TASK);
    while parties[0].step() != Step::Done {
        let (step, mut replies) = (parties[0].step(), vec![Vec::new(); m + 3]);
        if rogues[0].circuit.as_ref().is_some_and(|h| h.step() == engine::Step::Run) {
            let (mut ones, count) = (Writer::new(), Reader::new(due[0].as_ref().unwrap()).number(1 << 20));
            ones.values(&vec![1; count.unwrap()]);
            due[..m].fill(Some(ones.finish()));
        }
        for p in (0..m - 2).chain(m..m + 3) {
            if let Some(message) = &due[p] {
                let at = parties[p].step();
                match parties[p].round(message) {
                    Ok(reply) => replies[p] = reply,
                    Err(e) => return format!("refused at {at:?} ({e:?})"),
                }
            }
        }
        for rogue in &mut rogues {
            replies[rogue.me] = rogue.reply(step, due[rogue.me].as_ref().unwrap(), &replies[..2], &rho, &t);
        }
        due = relay(&c, &replies).unwrap_or_default();
    }
    let reported: Vec<&Public> = (0..m - 2).chain(m..m + 3).map(|p| parties[p].public().unwrap()).collect();
    let chosen = reported.iter().filter(|p| *p.rho() == rho && p.t() == t).count();
    format!(
        "{chosen} of {} honest parties end at the chosen key; {}",
        reported.len(),
        key(reported[2].pk(), &s1)
    )
}

#[test]
fn half_of_the_helpers_open_a_key_of_their_choice() {
    report("four helpers, two corrupt", &play(4), "the committee is refused (Rule)");
    report("five helpers, two corrupt", &play(5), "refused at Circuit (Fit)");
}
