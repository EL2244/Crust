//! Party 1 of a key generation in setting A at 2 of 3, corrupt. It follows the crate up to the test of form. From there
//! on it runs the same steps on points of K_0 that it has moved.
use crate::store::{FINAL, OPEN, SEAL, Taken, links, run_name, seeds, shape_bytes};
use gyre_helped::engine::{self, Helper};
use gyre_helped::extension::{Ext, F11};
use gyre_helped::field::add;
use gyre_helped::hash::{Digest, bytes_of, digest, short, stream, uniform, uniforms};
use gyre_helped::image::image;
use gyre_helped::key::{HelperKey, HolderKey, N1, N2, Public, V_LEN, sigma};
use gyre_helped::keycircuit::{COINS, KeyCircuit, Sigmas, slots_of};
use gyre_helped::keygen::{Committee, K_VALUES, Step};
use gyre_helped::levels::{self, Form, Use};
use gyre_helped::pack::dot;
use gyre_helped::shows::apply;
use gyre_helped::wire::{Reader, Writer};

pub struct Mover {
    c: Committee,
    by: Vec<u32>,
    stage: usize,
    dg: Digest,
    /// Its points of s1 and s2, of rho, and of each dealing.
    s: Vec<u32>,
    rho_points: Vec<u32>,
    dealt: Vec<Vec<u32>>,
    rho: [u8; 32],
    t: Vec<u32>,
    products: Option<Helper<Sigmas>>,
    pub keys: Option<(HolderKey, HelperKey)>,
}

impl Mover {
    /// The party that adds by to its points of both forms of K_0.
    pub fn new(c: Committee, by: Vec<u32>) -> Mover {
        let (s, rho_points, dealt, t) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Mover {
            c,
            by,
            stage: 0,
            dg: [0; 64],
            s,
            rho_points,
            dealt,
            rho: [0; 32],
            t,
            products: None,
            keys: None,
        }
    }

    fn absorb(&mut self, bytes: &[u8]) {
        self.dg = digest(b"gyre-helped/keygen-common", &[&self.dg, bytes]);
    }

    /// A tag, a list if there is one, and a MAC to each party on a stage, a digest and the list, or else the image.
    fn sealed(&self, taken: &Taken, tag: u8, stage: u32, on: &Digest, list: Option<&[u32]>) -> Vec<u8> {
        let own = || image(&Public::new(&self.rho, &self.t, on, self.c.shape()).unwrap());
        let (mut w, pairs, body) = (Writer::new(), links(&self.c, 1, taken), list.map_or_else(own, bytes_of));
        w.bytes(&[tag]);
        list.inspect(|list| w.values(list));
        for b in 0..3 {
            let [from, to, stage] = [1, b as u32, stage].map(u32::to_le_bytes);
            let name = run_name(&self.c);
            w.bytes(&short(b"gyre-helped/seal", &[&pairs.lasting[b], &name, &from, &to, &stage, on, &body]));
        }
        w.finish()
    }

    /// The values at 0 of three lists of n points, each with skip bytes after it, and the bytes of the points.
    fn opened(&self, r: &mut Reader, n: usize, skip: usize) -> (Vec<u32>, Vec<u8>) {
        let lists: Vec<_> = (0..3).map(|_| (r.values(n).unwrap(), r.bytes(skip).unwrap()).0).collect();
        let w = &self.c.geometry().unwrap().to_lanes[0];
        (
            (0..n).map(|v| dot(w, &[lists[0][v], lists[1][v], lists[2][v]])).collect(),
            bytes_of(&lists.concat()),
        )
    }

    /// The reply to the last message taken, where honest is that of the crate's party.
    pub fn reply(&mut self, taken: &Taken, honest: Vec<u8>) -> Vec<u8> {
        let (step, message) = taken.last().unwrap();
        if self.stage == 0 && *step != Step::CoinEcho {
            return honest;
        }
        let (c, geo, name, run) =
            (self.c, self.c.geometry().unwrap(), run_name(&self.c), links(&self.c, 1, taken));
        let (lasting, fresh) = seeds(1);
        let task = |what: &[u8]| short(b"gyre-helped/keygen-batch", &[&name, what]);
        let nonce = |what: &[u8]| short(b"gyre-helped/nonce-seed", &[&fresh, &task(what)]);
        let at = |step: Step| taken.iter().filter(move |t| t.0 == step).map(|t| &t.1);
        let own = uniforms(&mut stream(b"gyre-helped/values", &[&fresh, &lasting, &name]), c.dealt_values(1));
        self.stage += 1;
        match self.stage {
            1 => {
                let (keys, first) = (run.run.clone(), task(b"circuit"));
                let mut circuit =
                    Helper::new(&geo, 1, keys, name, first, &nonce(b"circuit"), KeyCircuit::new());
                circuit.round(&geo, &first).unwrap();
                at(Step::Circuit).for_each(|m| drop(circuit.round(&geo, m).unwrap()));
                let program = circuit.program().unwrap();
                (self.s, self.rho_points, self.dg) = (program.s().to_vec(), program.rho().to_vec(), name);
                self.absorb(&circuit.digest());
                let coin = at(Step::Coin).next().unwrap();
                let lanes = self.opened(&mut Reader::new(&coin[4..]), COINS, 0).0;
                self.absorb(coin);
                let mut coins = stream(b"gyre-helped/form-coin", &[&self.dg, &bytes_of(&lanes)]);
                let gamma = Ext(std::array::from_fn(|_| uniform(&mut coins)));
                self.absorb(&[]);
                // Party 0 seeds this party, and party 2 sends it points under pads.
                let mut from_0 = levels::from_streams(&run.run[0], &name, (0, 1), own.len());
                (0..2 * K_VALUES).for_each(|v| from_0[v] = add(from_0[v], self.by[v / 2]));
                let mine =
                    levels::deal(&Form::new(3, 1, c.seeds(1)), &run.run, &name, 1, &own).points[1].clone();
                let mut r = Reader::new(at(Step::Deals).next().unwrap());
                let mut from_2 = (0..3).map(|_| r.list(1 << 20).unwrap()).last().unwrap();
                levels::pad(&run.run[2], &name, Use::Pad, (2, 1), &mut from_2, false);
                self.dealt = vec![from_0, mine, from_2];
                let (share, level) = levels::combination(gamma, &self.dealt, &[K_VALUES; 3], &[true; 3]);
                let mut w = Writer::new();
                w.bytes(&[OPEN]);
                w.values(&[share.0, level.0].concat());
                w.finish()
            }
            2 => {
                self.absorb(message);
                self.sealed(taken, SEAL, 0, &self.dg, Some(&self.rho_points))
            }
            3 => {
                let (rho, bytes) = self.opened(&mut Reader::new(message), 32, 32);
                self.absorb(&bytes);
                self.rho = std::array::from_fn(|b| rho[b] as u8);
                let any = Public::new(&self.rho, &[0; N2], &[0; 64], c.shape()).unwrap();
                let a_s1 = apply(&any.stock().a, &self.s[..N1]);
                let points: Vec<u32> = (0..N2).map(|v| add(a_s1[v], self.s[N1 + v])).collect();
                self.sealed(taken, SEAL, 1, &self.dg, Some(&points))
            }
            4 => {
                let (t, bytes) = self.opened(&mut Reader::new(message), N2, 32);
                self.absorb(&bytes);
                self.t = t;
                let public = Public::new(&self.rho, &self.t, &[0; 64], c.shape()).unwrap();
                let share = |d: &Vec<u32>| slots_of(&Vec::from_iter(d.iter().step_by(2).copied()));
                let program =
                    Sigmas::new(self.dealt.iter().map(share).collect(), sigma(&public, &self.s[..N1]));
                let (keys, first) = (run.run.clone(), task(b"products"));
                let products = Helper::new(&geo, 1, keys, name, first, &nonce(b"products"), program);
                self.products.insert(products).round(&geo, &first).unwrap()
            }
            _ if self.keys.is_some() => Vec::new(),
            _ => {
                let products = self.products.as_mut().unwrap();
                let reply = products.round(&geo, message).unwrap();
                if products.step() != engine::Step::Passed {
                    return reply;
                }
                let (sigmas, batch) = (products.program().unwrap().sigmas().to_vec(), products.digest());
                self.absorb(&batch);
                let pk = Public::new(&self.rho, &self.t, &[0; 64], c.shape()).unwrap().pk().clone();
                let kid = digest(b"gyre-helped/kid", &[&name, &self.dg, &shape_bytes(&c), &pk]);
                let public = Public::new(&self.rho, &self.t, &kid, c.shape()).unwrap();
                let elements = |v: Vec<u32>| Vec::from_iter((0..V_LEN).map(|p| F11::at(&v, 11 * p)));
                let level = |d: &Vec<u32>| elements(d.iter().skip(1).step_by(2).copied().collect());
                let (s1, pairs) = (self.s[..N1].to_vec(), || run.lasting.clone());
                let holder = HolderKey::from_parts(&public, 1, s1, sigmas, elements(own), pairs(), pairs());
                let helper = HelperKey::from_parts(
                    &public,
                    1,
                    self.dealt.iter().map(level).collect(),
                    pairs(),
                    pairs(),
                );
                self.keys = holder.zip(helper);
                self.sealed(taken, FINAL, 2, &kid, None)
            }
        }
    }
}
