//! People with devices on a test chain, and the judge of what a screen promised.
use crate::account::*;
use crate::device::*;
use crate::host::*;
use crate::kem::Kem;
use crate::memo::{Version, EPOCH};
use crate::net::Net;
use crate::prf::prf;
use crate::request::{Approval, Writer};
use crate::scan::Reader;
use crate::scheme::*;
use crate::screen::*;
use crate::wallet::{coin_of, Wallet};
use prime_ledger::check::Checked;
use prime_ledger::word::{int, Word, ELAST};
use std::cell::Cell;
use std::sync::Arc;

pub const NETWORK: u32 = prime_ledger::sim::NETWORK;
pub const CHECKED: usize = 0;
pub const OPAQUE: usize = 1;
pub const KEYS: usize = 2;

pub fn version(number: u8, kem: Kem, hold: u64, folded: bool) -> Version {
    Version { number, keys: KeySet { kem, g: 8 }, hold, folded }
}

/// A firmware with three suites, the given schemes and one branch.
pub fn firmware(schemes: Vec<Arc<dyn Scheme>>, memo: Version) -> Firmware {
    let suite = |name: &str, profile, keys| Suite { name: name.into(), profile, keys };
    Firmware {
        version: 1,
        network: NETWORK,
        suites: vec![
            suite("prime-1 checked", Profile::Checked, false),
            suite("prime-1 opaque", Profile::Opaque, false),
            suite("prime-1 opaque keys", Profile::Opaque, true),
        ],
        branches: vec![Branch { id: 1, format: 1, memo, schemes: schemes.iter().map(|s| s.alg()).collect() }],
        schemes,
    }
}

/// The default firmware: the 29 kB signer, and unfolded change with ML-KEM-768.
pub fn standard() -> Firmware {
    firmware(vec![Arc::new(HashSigner::full())], version(1, Kem::MlKem768, 10, false))
}

/// A repeatable hardware generator.
pub fn noise(seed: u64) -> Box<dyn Fn() -> Word> {
    let count = Cell::new(0);
    Box::new(move || prf("device noise", &int(seed)).int(count.replace(count.get() + 1)).finish())
}

/// A panel that records the screens, and an owner who gives or withholds consent.
pub struct Screens {
    pub shown: Vec<Shown>,
    pub consents: bool,
}

impl Panel for Screens {
    fn show(&mut self, item: Shown) {
        self.shown.push(item)
    }

    fn consent(&mut self) -> bool {
        self.consents
    }
}

impl Screens {
    pub fn new() -> Screens {
        Screens { shown: vec![], consents: true }
    }

    pub fn text(&self) -> String {
        self.shown.iter().map(|s| format!("{s}\n")).collect()
    }

    pub fn lines(&self) -> Vec<&Line> {
        self.shown.iter().filter_map(|s| if let Shown::Line(l) = s { Some(l) } else { None }).collect()
    }

    pub fn fee(&self) -> Option<i128> {
        self.shown.iter().find_map(|s| if let Shown::Fee(f) = s { Some(*f) } else { None })
    }

    pub fn last(&self) -> Option<u32> {
        self.shown.iter().find_map(|s| if let Shown::Last(h) = s { *h } else { None })
    }

    pub fn names(&self) -> Vec<Name> {
        self.shown.iter().filter_map(|s| if let Shown::Name(n) = s { Some(*n) } else { None }).collect()
    }
}

impl Default for Screens {
    fn default() -> Screens {
        Screens::new()
    }
}

/// A device, with what its owner enters and, for a shared account, the saved copy.
pub struct Person {
    pub device: Device,
    pub backup: [u8; 32],
    pub entered: Entered,
    pub copy: Option<Copy>,
}

impl Person {
    pub fn new(firmware: &Firmware, seed: u64, suite: usize) -> Person {
        let (device, backup) = Device::setup(firmware.clone(), noise(seed));
        Person { device, backup, entered: Entered { suite, keys: suite == KEYS, ..Default::default() }, copy: None }
    }

    fn request(&self) -> Writer {
        let mut w = Writer::default();
        if let Some(copy) = self.copy.as_ref().filter(|_| self.entered.shared) {
            w.copy(copy);
        }
        w
    }

    fn branch(&self) -> u32 {
        self.device.firmware.branches.last().unwrap().id
    }

    pub fn export(&self) -> Checked<Export> {
        let mut w = self.request();
        w.u32(self.branch());
        let mut cable = Cable::new(w);
        self.device.export(&self.entered, &mut cable, &mut Screens::new())?;
        let Some(Reply::Export(e)) = cable.replies.pop() else { unreachable!() };
        Ok(e)
    }

    /// Annex Founding: the key leaf and the part under a label.
    pub fn found(&self, label: &Word) -> Seat {
        let mut w = Writer::default();
        w.words(&[*label]).u32(self.branch());
        let mut cable = Cable::new(w);
        let entered = Entered { founding: true, ..self.entered };
        self.device.export(&entered, &mut cable, &mut Screens::new()).unwrap();
        let Some(Reply::Seat(s)) = cable.replies.pop() else { unreachable!() };
        s
    }

    pub fn join(&mut self, copy: &Copy) {
        self.copy = Some(copy.clone());
        self.entered.shared = true;
    }

    pub fn load(&self) -> Checked<Screens> {
        let (mut w, mut screens) = (self.request(), Screens::new());
        w.u32(self.branch());
        self.device.load(&self.entered, &mut Cable::new(w), &mut screens)?;
        Ok(screens)
    }

    pub fn address(&self, coin: bool, j: &[u8; 16]) -> Checked<Screens> {
        let (mut w, mut screens) = (self.request(), Screens::new());
        w.u32(self.branch()).byte(coin as u8).raw(j);
        self.device.address(&self.entered, &mut Cable::new(w), &mut screens)?;
        Ok(screens)
    }

    pub fn approve(&self, request: &Approval) -> Checked<(Screens, Vec<Reply>)> {
        let mut cable = Cable::approval(self.copy.as_ref().filter(|_| self.entered.shared), request);
        let mut screens = Screens::new();
        self.device.approve(&self.entered, &mut cable, &mut screens)?;
        Ok((screens, cable.replies))
    }

    /// Approves an honest request as the single account 0 of a plan.
    pub fn sign(&self, plan: &mut Plan) -> Checked<Screens> {
        let (screens, replies) = self.approve(&plan.request(0, 0, false, false))?;
        let coin_key = plan.draft.parties[0].coin_key.clone();
        plan.take(0, 0, &coin_key, replies);
        Ok(screens)
    }
}

/// The members' copy, with the seats in the order given.
pub fn copy(label: &Word, t: u8, seats: Vec<Seat>) -> Copy {
    let number = |(i, s): (usize, Seat)| Seat { number: i as u8, ..s };
    Copy { label: *label, t, seats: seats.into_iter().enumerate().map(number).collect() }
}

/// A chain on which the first `coins` coinbases pay the account's owner words 0, 1, ..., and have matured.
pub fn funded(firmware: &Firmware, export: &Export, coins: u32) -> (Net, Vec<CoinIn>) {
    let branches: Vec<_> = firmware.branches.iter().map(|b| (0, b.id, b.format, b.memo.hold as u32)).collect();
    let mut net = Net::new(firmware.network, &branches[..1], firmware.schemes.clone());
    let coins = fund(&mut net, export, coins);
    (net, coins)
}

pub fn fund(net: &mut Net, export: &Export, coins: u32) -> Vec<CoinIn> {
    let mut out = vec![];
    for j in 0..coins as u64 {
        net.mine(&export.account.owner(export.policy.as_ref().unwrap(), &int(j)), &[]).unwrap();
        out.push(coin_of(export, &net.blocks[net.tip() as usize].txs[0], 0, int(j)));
    }
    net.wait(110);
    out
}

/// Plans by the wallet, approves on the device, mines, and waits until the new notes lie under the anchor.
pub fn pay(net: &mut Net, payer: &Person, wallet: &mut Wallet, order: Order) -> Checked<Screens> {
    wallet.sync(net)?;
    let mut plan = wallet.plan(net, 0, order)?.seal();
    let screens = payer.sign(&mut plan)?;
    let tx = wallet.send(net, plan)?;
    net.mine(&[1; 4], &[tx])?;
    net.wait(10);
    Ok(screens)
}

/// Mines a signed plan on a copy of the chain, and tells which of the goals 4 and 5 its screen breaks for party 0.
/// `payees` are the accounts whose addresses may show as lines.
pub fn judge(net: &Net, plan: &Plan, screens: &Screens, payees: &[&Export]) -> String {
    let mut net = net.clone();
    let tx = match plan.prove(&net, None).and_then(|tx| net.mine(&[1; 4], &[tx.clone()]).map(|_| tx)) {
        Ok(tx) => tx,
        Err(rule) => return format!("not mined ({rule})"),
    };
    let (d, mined) = (&plan.draft, net.find(&tx.txid()).unwrap().1);
    let (me, version) = (&d.parties[0], d.branch.memo);
    let checked = matches!(d.bundle, Some(DraftBundle { memo: DraftMemo::Checked { .. }, .. }));
    let items = || d.bundle.iter().flat_map(|b| &b.items).filter(|y| y.party == 0);
    let spent: u64 = items().filter(|y| matches!(y.role, Role::Spend { .. })).map(|y| y.note.v).sum();
    let own = |c: &&CoinIn| Some(&c.record.policy) == me.policy.as_ref();
    let coins: u64 = d.coins.iter().filter(own).map(|c| c.record.amount).sum();
    let at_change = |index: &Word, pk: &Word| in_change_range(index) && me.account.keys(index).pk == *pk;
    let kept = |y: &Item| matches!(&y.role, Role::Own { index, .. } if at_change(index, &y.note.pk));
    let mut owned: u64 = items().filter(|y| kept(y)).map(|y| y.note.v).sum();
    if let Some(b) = d.bundle.as_ref().filter(|b| b.fee_index.is_some_and(|i| at_change(&i, &b.fee.pk))) {
        owned += b.fee.w - tx.body().unwrap().fee;
    }
    let found = Reader::new(me.account, &[version]).scan(mined, &version);
    let seen: u64 = [found.change, found.fee_change].iter().flatten().map(|o| o.note.v).sum();
    let given = |s: &Shown| match s {
        Shown::Line(l) => l.value as i128,
        Shown::Fee(f) => *f,
        Shown::Joint { rest, feemax, .. } => rest + feemax.unwrap_or(0) as i128,
        _ => 0,
    };
    let shown: i128 = screens.shown.iter().map(given).sum();
    let by_epoch = d.bundle.as_ref().filter(|b| b.fee.emax < ELAST).map(|b| ((b.fee.emax + 2) * EPOCH - 1) as u32);
    let last = [by_epoch, Some(d.expiry).filter(|e| *e > 0)].into_iter().flatten().min();
    let delivered = |l: &&Line| {
        let finds = |p: &&Export| {
            let got = Reader::new(p.account, &[version]).scan(mined, &version).incoming;
            let j = |o: &Owned| (o.index[0] as u128 | (o.index[1] as u128) << 64).to_le_bytes();
            let fp = |o: &Owned| p.account.address(version.keys, &j(o)).fingerprint(NETWORK);
            got.iter().any(|(o, text)| o.note.v == l.value && Some(text) == l.text.as_ref() && fp(o) == l.fp)
        };
        l.kind == Kind::Coin || l.value == 0 || payees.iter().any(finds)
    };
    let mut broken = vec![];
    let mut test = |ok: bool, what: &'static str| {
        if !ok {
            broken.push(what)
        }
    };
    test((spent + coins) as i128 - owned as i128 <= shown, "the account loses more than shown");
    test(tx.balance() <= screens.fee().unwrap_or(i128::MAX), "the miner takes more than shown");
    test(last.is_some() && last <= screens.last(), "it outlives the last height");
    test(screens.shown.contains(&Shown::Txid(tx.txid())), "the txid differs");
    let notes_shown = screens.lines().iter().filter(|l| l.kind != Kind::Coin).count();
    let others = d.bundle.iter().flat_map(|b| &b.items).filter(|y| !matches!(y.role, Role::Spend { .. }));
    let joint = screens.fee().is_none();
    test(others.filter(|y| if y.party > 0 { !joint } else { !kept(y) }).count() <= notes_shown, "a note has no line");
    let listed = |s: &Shown| matches!(s, Shown::Coins { listed, .. } if *listed == coins as u128);
    test(screens.shown.iter().any(listed), "the sum of own coins is false");
    let marked = screens.lines().iter().filter(|l| l.marked).map(|l| l.fp).next();
    let back = || me.account.owner(me.policy.as_ref().unwrap(), &marked_index(&d.coins[0].id));
    test(marked.is_none_or(|fp| fp == Address::coin(&back()).fingerprint(NETWORK)), "marked change is not own");
    test(!screens.names().is_empty(), "no input is named");
    test(!checked || seen >= owned, "kept value is not found");
    test(!checked || found.approved, "the scan does not count it as approved");
    test(!checked || screens.lines().iter().all(delivered), "a payee finds no such note");
    if broken.is_empty() {
        "mined, screen true".into()
    } else {
        format!("mined: {}", broken.join("; "))
    }
}
