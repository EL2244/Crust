//! Pools of glaze-lasting-levers among five signers, on the drivers of the crate's tests.
#[path = "../../../../glaze/joined/tests/common"]
pub mod base {
    pub mod keys;
}
#[path = "../../../../glaze/lasting-levers/support/host.rs"]
pub mod host;
#[path = "../../../../glaze/lasting-levers/tests/common/play.rs"]
pub mod play;

use attacks_glaze::lasting::{Hub, Run, VICTIM};
use attacks_glaze::report;
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze_joined::keys::{Group, Key};
use glaze_joined::{rotation, rows, toss, wire};
use glaze_lasting_levers as sampled_crate;
use host::{Ask, Disk, Host};
use moulin_core::field::Fp;
use moulin_core::ntt;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::{Vector, read_into, write_values};
use play::{Play, sent};
use sampled_crate::claims::Lanes;
use sampled_crate::class::Class;
use sampled_crate::coordinator::{Block, Pool, commit_request};
use sampled_crate::draws::mod_p;
use sampled_crate::layout::Layout;
use sampled_crate::member::Member;
use sampled_crate::params::{Form, product_bits};
use sampled_crate::pool::{Levers, Request};
use sampled_crate::program::{self, Program};
use sampled_crate::relation::values::{ROWS, count};
use sampled_crate::relation::{Numbers, signed};
use sampled_crate::zq::{Q, Zq};
use sampled_crate::{ring, samples, strings};
use std::sync::Arc;

/// The form of dealt stores, with low ranks and digits of 11 bits. The proof of a score has its full size.
pub const SMALL: Form = Form::small(2, 1, [6, 5]);
/// Class A with the tree. All blocks open at once.
const LEVERS: Levers = Levers { class: Class::A, tree: true, ahead: false };
type Hosts = (Arc<Group>, Vec<Host>);

pub fn dealt(form: Form, members: &[Member], seed: &[u8; 32]) -> Vec<Disk> {
    let keep = |store| {
        let mut disk = Disk::memory();
        disk.start_setup().and_then(|s| disk.keep(s, store)).expect("a store");
        disk
    };
    sampled_crate::deal::stores(form, members, seed).0.into_iter().map(keep).collect()
}

pub fn hosts(group: &Arc<Group>, disks: Vec<Disk>, keys: Vec<Key>) -> Vec<Host> {
    let load = |(d, k)| Host::load(d, group.clone(), k).expect("a store loads");
    disks.into_iter().zip(keys).map(load).collect()
}

pub fn request(group: &Group, hosts: &[Host], blocks: usize, groups: usize) -> Request {
    let (loaded, set) = (&hosts[0].loaded, &hosts[0].signer.key().set);
    Request::new(group, loaded.name(), loaded.form(), set, blocks, groups, LEVERS).expect("a request")
}

/// Hosts on dealt stores.
pub fn dealt_hosts() -> Hosts {
    play::hosts(2, 2, true)
}

/// Hosts on the stores of a set-up.
pub fn stored(run: &Run) -> Hosts {
    let (group, keys) = play::keys(2, 2, true);
    let disk = |i| {
        let mut disk = Disk::memory();
        disk.write("marks", &run.of(i)[1]).expect("a write");
        disk.write("store", &run.of(i)[0]).expect("a write");
        disk
    };
    let hosts = hosts(&group, (0..5).map(disk).collect(), keys);
    (group, hosts)
}

/// The listed part of a proof of party 0, the public names that it reads, and what the judge reads.
pub struct Proof {
    pub setup: [u8; 64],
    pub sid: [u8; 64],
    pub block: usize,
    pub statement: [u8; 64],
    pub samples: Vec<I192>,
    pub z: Vec<i64>,
    pub direction: Vec<i64>,
    pub kappa: Vec<i64>,
    /// The padded shares of the coin and of the mask of the link.
    pub shares: Vec<i64>,
    /// The listed samples of Upload, and the masks of the projection under them.
    pub upload: Vec<I192>,
    pub masks: Vec<Zq>,
    /// The rounded radius.
    pub radius: i64,
    /// What a second Prove on the block meets.
    pub again: String,
}

/// A pool on the first bytes, and a call on attempt 0 of block 0, which stops after party 0 has proved on the second.
pub fn proof(hosts: Hosts, pool: u8, prove: u8) -> Proof {
    let request = request(&hosts.0, &hosts.1, 1, 2);
    let (hub, messages) = (Pool::new(&request).0, Vec::new());
    let mut p = Play { group: hosts.0, hosts: hosts.1, request, hub, messages, round: 0, starts: pool - 1 };
    p.again();
    p.upto(1);
    let upload = p.messages[VICTIM].clone();
    let masks =
        Vec::from_iter(p.hosts[VICTIM].signer.session().masks_of_z().iter().map(|&y| Zq::from_big(y)));
    p.ready();
    let (parts, g) = (p.parts(), p.group.clone());
    let (sid, cells) = (parts.1.sid, sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 0)])));
    let mut block = Block::new(&g, &parts.1, 0, &cells).expect("cells");
    let bound = wire::arrays::<64>(&block.reveal_request()[12..])[0];
    p.approve(b"m");
    assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, &[block.reveal_request()]))));
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    let c_tilde = request[12..12 + wire::hash_bytes(&g)].to_vec();
    let scores = sent(p.ask(Ask::Score, &[request]));
    assert!(block.take_scores(&scores));
    let (context, victim) = (toss::context(&sid, VICTIM, 0), &mut p.hosts[VICTIM]);
    let (seed, e, mu) = victim.signer.block_view(0);
    let fixed = strings::fixed(&context, &seed, 0);
    let hedged =
        victim.signer.key().hedge(2, &[&context[..], &commit_request(&parts.1, 0)].concat(), &[7; 32]);
    let shares = Vec::from_iter(e[..1].iter().chain(&mu).map(|x| Fp::reduce(x.to_u64()).centred()));
    let kappa = Vec::from_iter(victim.signer.key().kappa().map(i64::from));
    let reply = victim.block(Ask::Prove, &block.prove_request(0, 0), &[prove; 32]).expect("a proof");
    let again = victim.block(Ask::Prove, &block.prove_request(0, 1), &[99; 32]).map_err(play::why).err();
    // The last digest, the toss seed and sid of the set-up are hashes of relayed bytes. They are read here at a partner.
    let (_, dg, seed) = p.hosts[1].signer.seen();
    let content = strings::content(&sid, &seed, 0, &parts.1.set, &glaze::fips::mu(&g.public, b"m"), &bound);
    // The judge draws the radius again, as Commit does.
    let (mut d, shifts) =
        (Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]), toss::shifts(&seed, VICTIM, 0));
    d.fill(&mut [0; 32]);
    let shifts = Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
    let rho = latent::draw(&mut d, &fixed, &shifts, &rotation::expand(&seed, VICTIM, 0)).rho;
    let down = glaze::fixed::FRAC - glaze::params::RADIUS_BITS;
    let (score, link) = (wire::get_fps(&scores[VICTIM], 2), wire::get_fps(&reply[..22], 4));
    let (score, link) = (score.expect("scores")[0], link.expect("a link"));
    let five = wire::put_fps(&[&[score], &link[..]].concat());
    let fields: [&[u8]; 7] = [&content, &dg, &[0, 0], &[0, 0], &c_tilde, &five, &rows::record(&g.row)];
    let n = &g.follows.numbers;
    let numbers = Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, tau: 60 };
    let layout = p.layout();
    // A commitment, a node and a hash stand before the samples on masks.
    let (from, rows) = (128 + 48 + 64, masks.len());
    let upload =
        samples::unpack::<Zq>(&upload[from..from + samples::bytes::<Zq>(rows)], rows).expect("samples");
    // Link, differences, path and salt stand before the samples.
    let at = 22 + (44 * Lanes::count(&layout)).div_ceil(8) + 48 + 32;
    let (listed, rest) = reply[at..].split_at(samples::bytes::<Fp>(count(&numbers)));
    let bits = signed::TEST.z_bits as usize;
    let bit = |x: usize| (rest[x / 8] >> (x % 8) & 1) as i64;
    let entry = |j: usize| (0..bits).fold(-1 << (bits - 1), |z, b| z + (bit(bits * j + b) << b));
    let (setup, statement) =
        (*p.hosts[1].loaded.store().sid(), wire::digest("glaze-samples/statement", &fields));
    Proof {
        shares,
        upload,
        masks,
        setup,
        sid,
        block: 0,
        statement,
        samples: samples::unpack::<Fp>(listed, count(&numbers)).expect("samples"),
        z: (0..ROWS).map(entry).collect(),
        direction: fixed.a.clone(),
        radius: ((rho + (1 << (down - 1))) >> down) as i64,
        kappa,
        again: again.map_or("a second proof".into(), |why| format!("{why:?}")),
    }
}

/// The coefficient of the square of the engine key that a veto moves by one.
pub const PLACE: usize = 44;

/// A coordinator of a set-up that changes the message of party 0 in one round before it forms the sums.
pub fn planting<'a>(mut hub: Hub<'a>, at: usize, change: impl Fn(&mut [u8]) + 'a) -> Hub<'a> {
    let mut round = 0;
    Box::new(move |messages| {
        let mut messages = messages.to_vec();
        if round == at {
            change(&mut messages[0]);
        }
        round += 1;
        hub(&messages)
    })
}

/// The coordinator takes the image of the error off the products. It moves the top bits of party 0 before it forms the
/// carries, and then plays one more party, whose shares of products are the image with its sign turned. The name and
/// the form of the store are public, and they are read here at a partner.
struct Lift {
    layout: Layout,
    slots: Vec<Fp>,
    products: Vec<Fp>,
    programs: Vec<Program>,
}

impl Lift {
    /// In the round of Multiply.
    fn new(p: &mut Play) -> Lift {
        let (form, layout) = (p.hosts[1].loaded.form(), p.layout());
        let (plan, mut error) = (layout.plan(), vec![Zq::ZERO; form.dealt() - form.keyed()]);
        error[PLACE] = Zq::ONE;
        ring::forward(&mut error);
        let (name, sid) = (p.hosts[1].loaded.name(), p.parts().1.sid);
        let vectors = ring::Vectors::new(name, plan.class, &sid, plan.samples, form.rank());
        let mut image = vectors.bilinear(&error, &plan.products);
        ring::backward(&mut image);
        let words = Vector::integers(image.len(), product_bits(5) - 43);
        let (mut moved, mut products) = (words.read_words(&p.messages[0][..words.len()]), Vec::new());
        for (x, e) in moved.iter_mut().zip(image.iter()) {
            let top = ring::top(*e, words.bits + 1).div_ceil(2);
            products.push(mod_p(Q.mul_u64((*x < top) as u64).sub(e.value())));
            *x = x.wrapping_sub(top) & ((1 << words.bits) - 1);
        }
        let mut bits = Vec::new();
        words.write_words(&mut bits, &moved);
        p.messages[0][..bits.len()].copy_from_slice(&bits);
        ntt::forward_each(&mut products);
        Lift { slots: vec![Fp::ZERO; 256 * plan.samples], layout, products, programs: Vec::new() }
    }

    /// Adds the values of this party to those of party 0. All blocks open at once.
    fn add(&self, p: &mut Play) -> usize {
        let (layout, mut own) = (&self.layout, Vec::new());
        if self.programs.is_empty() {
            (0..layout.blocks).for_each(|b| own.extend(program::squares(layout, b, &self.products).iter()));
        }
        self.programs.iter().for_each(|x| own.extend(x.next().expect("a round").iter()));
        if p.round == MULTIPLY + 1 {
            own.extend(program::spare_sums(layout, &self.slots, &self.products).iter());
        }
        let (at, mut values) = (p.messages[0].len() - Vector::values(own.len()).len(), Vec::<Fp>::new());
        read_into(&p.messages[0][at..], &mut values);
        let sums = Vec::from_iter(values.iter().zip(&own).map(|(x, y)| *x + *y));
        p.messages[0].truncate(at);
        p.messages[0].extend(write_values(&sums));
        own.len()
    }

    /// Reads the sums of the round.
    fn take(&mut self, far: u64, reply: &[u8], count: usize, round: usize) {
        let (layout, mut sums) = (&self.layout, Vec::<Fp>::new());
        read_into(&reply[..Vector::values(count).len()], &mut sums);
        if self.programs.is_empty() {
            let start = |(b, x): (usize, &[Fp])| {
                Program::start(layout, far, b, &self.slots, &self.products, false, x.to_vec()).ok()
            };
            self.programs = sums.chunks(count / layout.blocks).enumerate().filter_map(start).collect();
        } else {
            let each = sums.chunks(layout.openings(round - MULTIPLY - 1));
            self.programs.iter_mut().zip(each).for_each(|(x, sums)| x.take(sums));
        }
    }
}

/// The round of Multiply.
const MULTIPLY: usize = 5;

/// A pool and calls up to a signature that stock verifiers take, or the first refusals, and then all marks.
pub fn signs(hosts: Hosts, lifted: bool) -> (String, Play) {
    let (mut p, mut lift) = (Play::on(hosts, 6, 6), None);
    let marks = |p: &Play| format!("marks {:?}", p.marks());
    while !p.hub.over() {
        if lifted && p.round == MULTIPLY {
            lift = Some(Lift::new(&mut p));
        }
        let count = lift.as_ref().map_or(0, |x| x.add(&mut p));
        let replies = p.close();
        if let Some(x) = &mut lift {
            x.take(p.group.follows.far, &replies[0], count, p.round);
        }
        let refused = Vec::from_iter(p.deliver(&replies).into_iter().flatten());
        if !refused.is_empty() {
            return (format!("round {}: {refused:?}, {}", p.round, marks(&p)), p);
        }
    }
    let parts = p.parts();
    for b in 0..6 {
        let mut block = p.scored(&parts, b);
        let k = block.call(&p.hub).expect("an attempt");
        let said = p.called(&mut block, b);
        let refused = Vec::from_iter(play::refusals(&said).into_iter().flatten());
        if !refused.is_empty() {
            return (format!("a call: {refused:?}, {}", marks(&p)), p);
        }
        let responses = sent(said);
        if let Some(signature) = block.combine(k, &responses) {
            harness::stock::assert_verifies(&parts.0.public.pk, &[], b"m", &signature);
            return (format!("a signature, {}", marks(&p)), p);
        }
    }
    panic!("no call signs")
}

pub const SIGNED: &str = "a signature, marks [[], [], [], [], []]";

/// Pools on the stores of a set-up with a planted error, and of one with none.
pub fn veto(name: &str, planted: &Run, plain: &Run) {
    let play = format!("{name}: the coordinator of a set-up adds one to the square, and all five store");
    let ended = "round 5: [Square, Square, Square, Square, Square], marks [[], [], [], [], []]";
    report(&format!("{play}: a pool under another coordinator"), &signs(stored(planted), false).0, ended);
    report(&format!("{play}: a pool under this coordinator"), &signs(stored(planted), true).0, SIGNED);
    report(&format!("{play}: control, nothing added"), &signs(stored(plain), false).0, SIGNED);
}
