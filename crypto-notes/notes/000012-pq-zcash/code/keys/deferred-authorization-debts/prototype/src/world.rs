//! A toy chain with funded accounts, for tests and timings.
use crate::device::*;
use crate::registry::Ring;
use ledger::bundle::{Mint, Note, Plan, Request};
use ledger::chain::{Block, Chain};
use ledger::keys::{Account, Address};
use ledger::net::Net;
use ledger::{num, num2, Rng, W};

pub struct Wallet {
    pub account: Account,
    /// in the order of the seats
    pub devices: Vec<Device>,
    pub addr: Address,
    notes: Vec<Note>,
}
impl Wallet {
    /// kinds: true for a member of kind W
    pub fn new(net: &Net, ring: &Ring, seed: u64, t: u64, kinds: &[bool]) -> Wallet {
        let devices: Vec<Device> = kinds.iter().enumerate().map(|(i, w)| Device::new(net, num2(seed, i as u64), *w)).collect();
        let account = Account::new(net, t, devices.iter().map(|d| d.seat(net, &ring.p)).collect(), num2(seed, 99));
        Wallet { addr: account.address(net, &num(0)), account, devices, notes: vec![] }
    }
    /// Spends one note, in the given number of groups.
    pub fn plan(&mut self, net: &Net, rng: &mut Rng, groups: usize, payee: W) -> Plan {
        let note = self.notes.pop().expect("a note");
        let mut outputs: Vec<_> = (0..4 * groups - 3).map(|_| (payee, 1, rng.word())).collect();
        outputs.push((self.addr.pk, note.v - outputs.len() as u64 - 10, rng.word()));
        let memo = (0..60).map(|_| rng.word()).collect();
        let rq = Request {
            spends: vec![(note, self.addr)],
            outputs,
            cap: 10,
            change: self.addr.pk,
            till: 60,
            memo,
            fill: true,
            ..Default::default()
        };
        let plan = Plan::new(net, &self.account, &rq, rng.word()).expect("a funded request");
        assert_eq!(plan.groups.len(), groups);
        plan
    }
    /// The hidden signature of the member at a seat.
    pub fn approve(&self, net: &Net, ring: &Ring, seat: usize, plan: &Plan) -> Approval {
        let sig = self.devices[seat].sign(net, &ring.p, &self.account, plan).expect("the device signs");
        Approval::read(net, seat, &self.account.policy.seats[seat].0, message(net, plan), &sig).expect("a signature")
    }
    /// The row of the member at a seat, for a draw.
    pub fn row(&self, net: &Net, ring: &Ring, seat: usize, plan: &Plan, d: &Draw) -> Row {
        let reply = self.devices[seat].reply(net, &ring.p, &self.account, plan, &d.request).expect("the device replies");
        Row::assemble(net, &ring.p, d, &reply, &plan.head.txid(net)).expect("a row")
    }
}
/// A block that mints `notes` notes to each wallet, and four empty blocks.
pub fn chain(net: &Net, rng: &mut Rng, wallets: &mut [&mut Wallet], notes: usize) -> Chain {
    let (mut c, mut mints) = (Chain::genesis(net), vec![]);
    for w in wallets {
        for _ in 0..notes {
            let id = rng.word();
            let note = Note { pk: w.addr.pk, v: 1000, psi: Mint::psi(net, &id), rcm: rng.word() };
            w.notes.push(note);
            mints.push(Mint { id, kappa: note.kappa(net), v: note.v });
        }
    }
    c.push(net, &Block { packs: vec![], mints });
    c.push_empty(net, 4);
    c
}
