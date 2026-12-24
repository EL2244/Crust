//! Devices, accounts and plans.
use crate::body::{phi, Body};
use crate::registry::{b32, Ring};
use crate::relations::tag;
use ledger::bundle::{self, Mint, Note};
use ledger::keys::{Account, Address};
use ledger::net::Net;
use ledger::{bytes, num, num2, word, Rng, W, Z};
use shifted_keys::signer::*;
use shifted_keys::wire::{Request, Signer};
use shifted_keys::words::Word;

/// A function of its seed, its build and the request.
pub struct Device {
    seed: Word,
    pub build: Word,
}
impl Device {
    pub fn new(seed: W) -> Device {
        Device { seed: b32(&seed), build: [7; 32] }
    }
    pub fn signer(&self) -> Signer {
        Signer::new(signer_seed(&account_seed(&self.seed, &[0; 32])), self.build)
    }
    pub fn export(&self, ring: &Ring) -> Export {
        self.signer().export(&ring.p)
    }
    pub fn seat(&self, ring: &Ring) -> (W, W) {
        (word(&upgrade_word(&account_seed(&self.seed, &[0; 32]))), word(&self.export(ring).lk(&ring.p)))
    }
    /// Rebuilds every group's word on the account, then the sighash and phi, and signs.
    pub fn approve(&self, net: &Net, ring: &Ring, account: &Account, plan: &bundle::Plan, q: &Request) -> Option<Vec<u8>> {
        let Request::Twice { phi: asked, .. } = q else { return None };
        (*q.build() == self.build && account.policy.t <= 2 && account.policy.seats.contains(&self.seat(ring))).then_some(())?;
        plan.device_checks(net, account).ok()?;
        (*asked == b32(&phi(net, &plan.head))).then_some(())?;
        Some(self.signer().answer(&ring.p, q).ok()?.0)
    }
}

/// A payment with its draw: the seat, export and shift of each row.
#[derive(Clone)]
pub struct Plan {
    pub base: bundle::Plan,
    pub draw: Draw,
    pub rows: Vec<(Option<usize>, Export, Shift)>,
}
impl Plan {
    /// `signers`: one or two seats, rising, with their exports.
    pub fn new(net: &Net, ring: &Ring, rng: &mut Rng, mut base: bundle::Plan, signers: &[(usize, Export)]) -> Plan {
        let mut fresh = || bytes(&[rng.word(), rng.word()]).try_into().unwrap();
        let seat = |n: usize| signers.get(n).map_or(255, |s| s.0 as u8);
        let draw = Draw { theta: fresh(), zeta: fresh(), seats: [2, seat(0), seat(1), 255] };
        let row = |n: u8| {
            let (seat, ex) = match signers.get(n as usize) {
                Some(s) => (Some(s.0), s.1.clone()),
                None => (None, Secret::new(&ring.p, &draw.dummy_seed(n)).export(&ring.p)),
            };
            let s = first_shift(&ring.p, &ex, &sr3(&ring.p, &draw, &ex.kappa0, n), n);
            (seat, ex, s)
        };
        let rows = vec![row(0), row(1)];
        base.head.memo.push(net.h2(tag::KEYS, &word(&rows[0].2.kd), &word(&rows[1].2.kd)));
        base.head.memo.extend(vec![Z; base.groups.len() - 1]);
        Plan { rows, base, draw }
    }
    pub fn body(&self, net: &Net, epoch: u64, fee: u64) -> Body {
        Body { base: self.base.body(net, epoch, fee) }
    }
    pub fn links(&self, ring: &Ring) -> Vec<Link> {
        self.rows.iter().map(|r| Link::new(&ring.p, &r.1, &r.2)).collect()
    }
    /// The request for each row, under these builds.
    pub fn requests(&self, net: &Net, builds: [Word; 2]) -> Vec<Request> {
        let phi = b32(&phi(net, &self.base.head));
        let words: Vec<Word> = (0..2).map(|n| self.draw.word(n as u8, &builds[n], &phi)).collect();
        let one = |(n, r): (usize, &(_, _, Shift))| Request::Twice {
            build: builds[n],
            draw: self.draw.clone(),
            a: r.2.a,
            n: n as u8,
            kd: r.2.kd,
            phi,
            words: words.clone(),
        };
        self.rows.iter().enumerate().map(one).collect()
    }
}

/// The name of the host's code, under which it signs dummies.
pub const HOST: Word = [9; 32];
pub struct Wallet {
    pub account: Account,
    /// in the order of the seats
    pub devices: Vec<Device>,
    pub addr: Address,
    pub notes: Vec<Note>,
}
impl Wallet {
    pub fn new(net: &Net, ring: &Ring, seed: u64, t: u64, members: u64) -> Wallet {
        let devices: Vec<Device> = (0..members).map(|i| Device::new(num2(seed, i))).collect();
        let account = Account::new(net, t, devices.iter().map(|d| d.seat(ring)).collect(), num2(seed, 99));
        Wallet { addr: account.address(net, &num(0)), account, devices, notes: vec![] }
    }
    /// Spends two notes, in the given number of groups.
    pub fn request(&mut self, rng: &mut Rng, groups: usize, payee: W) -> bundle::Request {
        let spends: Vec<_> = self.notes.drain(..2).map(|n| (n, self.addr)).collect();
        let mut outputs: Vec<_> = (0..4 * groups - 3).map(|_| (payee, 10, rng.word())).collect();
        outputs.push((self.addr.pk, spends[0].0.v + spends[1].0.v - 10 * outputs.len() as u64 - 110, rng.word()));
        let memo = (0..60).map(|_| rng.word()).collect();
        bundle::Request { spends, outputs, cap: 10, change: self.addr.pk, till: 60, memo, fill: true, ..Default::default() }
    }
    /// The plan for a request, with the members at `seats` as signers.
    pub fn plan_for(&self, net: &Net, ring: &Ring, rng: &mut Rng, rq: &bundle::Request, seats: &[usize]) -> Plan {
        let base = bundle::Plan::new(net, &self.account, rq, rng.word()).expect("a funded request");
        Plan::new(net, ring, rng, base, &seats.iter().map(|&s| (s, self.devices[s].export(ring))).collect::<Vec<_>>())
    }
    pub fn plan(&mut self, net: &Net, ring: &Ring, rng: &mut Rng, groups: usize, payee: W, seats: &[usize]) -> Plan {
        let rq = self.request(rng, groups, payee);
        self.plan_for(net, ring, rng, &rq, seats)
    }
    /// Asks the signers, signs the dummy, and assembles the rows.
    pub fn approve(&self, net: &Net, ring: &Ring, plan: &Plan) -> Option<Vec<u8>> {
        let build = |n: usize| plan.rows[n].0.map_or(HOST, |s| self.devices[s].build);
        let q = plan.requests(net, [build(0), build(1)]);
        let Request::Twice { words, .. } = &q[0] else { return None };
        let mut rows = bw(&ring.p, words).to_vec();
        for (n, (r, q)) in plan.rows.iter().zip(&q).enumerate() {
            rows.extend(&r.2.key);
            rows.extend(match r.0 {
                Some(s) => self.devices[s].approve(net, ring, &self.account, &plan.base, q)?,
                None => Signer { passes: 2, ..Signer::new(plan.draw.dummy_seed(n as u8), HOST) }.answer(&ring.p, q).ok()?.0,
            });
        }
        Some(rows)
    }
}
/// A mint of 1,000 to pk, whose note is added to a list.
pub fn mint(net: &Net, rng: &mut Rng, pk: W, notes: &mut Vec<Note>) -> Mint {
    let id = rng.word();
    let note = Note { pk, v: 1000, psi: Mint::psi(net, &id), rcm: rng.word() };
    notes.push(note);
    Mint { id, kappa: note.kappa(net), v: note.v }
}
