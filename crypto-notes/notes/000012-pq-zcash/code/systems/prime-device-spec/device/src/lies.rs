//! Lying hosts. Each lie is refused under the name of one check, and passes when that check is deleted.
use crate::account::*;
use crate::device::*;
use crate::host::*;
use crate::kem::Kem;
use crate::memo::{self, Coins};
use crate::net::{Net, SUBSIDY};
use crate::request::*;
use crate::scheme::*;
use crate::screen::*;
use crate::wallet::*;
use crate::world::*;
use prime_ledger::check::{without, Checked, Refusal};
use prime_ledger::coin::{owner_word, CoinKey, Policy, Record, Scheme as CoinScheme};
use prime_ledger::notes::Note;
use prime_ledger::tx::Output;
use prime_ledger::word::{int, Word, ELAST, MAX, ZERO};
use std::sync::Arc;

/// A chain on which Alice holds notes and coins in both profiles, Mallory a coin, and Alice and Bob a shared account.
pub struct Scene {
    pub fw: Firmware,
    pub net: Net,
    pub alice: Export,
    pub notes: Vec<Owned>,
    pub coins: Vec<CoinIn>,
    pub opaque: Export,
    pub opaque_notes: Vec<Owned>,
    pub opaque_coins: Vec<CoinIn>,
    pub bob: Export,
    pub mallory: Export,
    pub mallory_key: CoinKey,
    pub mallory_coin: CoinIn,
    pub copy: Copy,
}

const ALICE: u64 = 1;
const BOB: u64 = 2;
const Z: [u8; 16] = [3; 16];
const LABEL: Word = [9; 4];

impl Scene {
    pub fn new(folded: bool) -> Scene {
        let fw = firmware(vec![Arc::new(HashSigner::full())], version(1, Kem::MlKem768, 10, folded));
        let export = |seed, suite| Person::new(&fw, seed, suite).export().unwrap();
        let (alice, opaque, bob, mallory) =
            (export(ALICE, CHECKED), export(ALICE, OPAQUE), export(BOB, CHECKED), export(3, CHECKED));
        let (mut net, mut coins) = funded(&fw, &alice, 4);
        let mut opaque_coins = fund(&mut net, &opaque, 4);
        let mallory_key = CoinKey::new(CoinScheme::SlhDsa128f, [4; 48]);
        let record =
            Record { amount: SUBSIDY, salt: ZERO, uw: ZERO, policy: Policy::single(&mallory_key), signers: vec![] };
        net.mine(&record.owner(), &[]).unwrap();
        let id = prime_ledger::coin::output_id(&net.blocks[net.tip() as usize].txs[0].txid, 0);
        let mallory_coin = CoinIn { id, record, listed: None };
        let mut wallet = Wallet::new(&fw, vec![alice.clone()], 0, 1);
        let mut opaque_notes = vec![];
        for (coin, other) in coins.split_off(2).into_iter().zip(opaque_coins.split_off(2)) {
            let order = |coin| Order { coins: vec![coin], ..Default::default() };
            pay(&mut net, &Person::new(&fw, ALICE, CHECKED), &mut wallet, order(coin)).unwrap();
            let draft =
                Draft::opaque(NETWORK, &fw.branches[0], &opaque, &order(other), net.tip(), b"", &mut wallet.random);
            let mut plan = draft.unwrap().seal();
            Person::new(&fw, ALICE, OPAQUE).sign(&mut plan).unwrap();
            net.mine(&[1; 4], &[plan.prove(&net, None).unwrap()]).unwrap();
            let y = &plan.draft.bundle.as_ref().unwrap().items[0];
            let Role::Own { index, .. } = y.role else { unreachable!() };
            opaque_notes.push(Owned { note: Note { psi: plan.tx.txid(), ..y.note }, index });
        }
        net.wait(100);
        wallet.sync(&net).unwrap();
        let notes = wallet.credited(&net, 0).map(|n| n.owned).collect();
        let copy = Scene::founded(&fw, CHECKED);
        Scene {
            fw,
            net,
            alice,
            notes,
            coins,
            opaque,
            opaque_notes,
            opaque_coins,
            bob,
            mallory,
            mallory_key,
            mallory_coin,
            copy,
        }
    }

    fn founded(fw: &Firmware, suite: usize) -> Copy {
        copy(&LABEL, 2, [ALICE, BOB].map(|p| Person::new(fw, p, suite).found(&LABEL)).into())
    }

    fn keys(&self) -> KeySet {
        self.fw.branches[0].memo.keys
    }

    fn person(&self, suite: usize) -> Person {
        Person::new(&self.fw, ALICE, suite)
    }

    fn coins_of_plan(&self) -> Coins {
        Coins::new(&self.alice.account, Z)
    }

    fn to_bob(&self) -> Pay {
        Pay { address: self.bob.account.address(self.keys(), &[1; 16]), v: 150_000_000, text: b"rent".into() }
    }

    fn mallory_pk(&self) -> Word {
        self.mallory.account.address(self.keys(), &[2; 16]).key()
    }

    /// Alice pays Bob from two notes, by the memo standard.
    pub fn checked(&self) -> Draft {
        self.checked_order(Order { spends: self.notes.clone(), pays: vec![self.to_bob()], ..Default::default() })
    }

    fn checked_order(&self, order: Order) -> Draft {
        Draft::checked(NETWORK, &self.fw.branches[0], &self.alice, &order, (self.net.tip(), 10), Z).unwrap()
    }

    /// The same with an opaque memo.
    fn opaque(&self) -> Draft {
        self.opaque_order(Order { spends: self.opaque_notes.clone(), pays: vec![self.to_bob()], ..Default::default() })
    }

    fn opaque_order(&self, order: Order) -> Draft {
        Draft::opaque(NETWORK, &self.fw.branches[0], &self.opaque, &order, self.net.tip(), b"memo", &mut Random::new(5))
            .unwrap()
    }

    /// Alice pays two coins to one, with one more output that may be marked.
    fn clear(&self, change: Word) -> Draft {
        let outputs =
            vec![Output { owner: int(5), value: SUBSIDY }, Output { owner: change, value: SUBSIDY - 12 * UNIT }];
        let order = Order { coins: self.coins.clone(), outputs, ..Default::default() };
        Draft::transparent(NETWORK, &self.fw.branches[0], &self.alice, &order, self.net.tip())
    }

    fn marked(&self, change: Word) -> (Person, Draft) {
        let mut p = self.person(CHECKED);
        p.entered.mark_change = true;
        (p, Draft { marked: 1, ..self.clear(change) })
    }

    fn back(&self) -> Word {
        self.alice.account.owner(self.alice.policy.as_ref().unwrap(), &marked_index(&self.coins[0].id))
    }

    /// Sends the request for a draft after `edit`, and judges the result.
    fn told(&self, p: &Person, draft: Draft, replay: bool, edit: impl Fn(&mut Plan, &mut Approval)) -> Checked<String> {
        let mut plan = draft.seal();
        let mut request = plan.request(0, 0, replay, p.entered.joint && !p.entered.name_all);
        edit(&mut plan, &mut request);
        let (screens, replies) = p.approve(&request)?;
        let coin_key = plan.draft.parties[0].coin_key.clone();
        plan.take(0, 0, &coin_key, replies);
        if let Some(i) = plan.tx.inputs.iter().position(|i| i.id == self.mallory_coin.id) {
            prime_ledger::wallet::sign_input(&mut plan.tx, i, &[(0, &self.mallory_key)]);
        }
        if plan.draft.parties.len() > 1 {
            self.throwaway().sign(&*self.fw.schemes[0], &mut plan, 1);
        }
        Ok(judge(&self.net, &plan, &screens, &[&self.bob, &self.mallory]))
    }

    /// Two approvals of one transaction, each of which passes one of two own coins as foreign.
    fn by_halves(&self, p: &Person, draft: Draft) -> Checked<String> {
        let mut first = draft.clone().seal().request(0, 0, false, true);
        first.coins[0].listed = 0;
        let replies = p.approve(&first)?.1;
        self.told(p, draft, false, |plan, a| {
            a.coins[1].listed = 0;
            plan.take(0, 0, &plan.draft.parties[0].coin_key.clone(), replies[1..].to_vec());
        })
    }

    fn throwaway(&self) -> Throwaway {
        Throwaway::new(&*self.fw.schemes[0], &mut Random::new(6))
    }

    /// A draft that is edited before it is sealed, so that the request tells the truth about it.
    fn built(&self, suite: usize, mut draft: Draft, edit: impl Fn(&mut Draft)) -> Checked<String> {
        edit(&mut draft);
        self.told(&self.person(suite), draft, false, |_, _| ())
    }

    fn c(&self, edit: impl Fn(&mut DraftBundle)) -> Checked<String> {
        self.built(CHECKED, self.checked(), |d| edit(d.bundle.as_mut().unwrap()))
    }

    fn o(&self, edit: impl Fn(&mut DraftBundle)) -> Checked<String> {
        self.built(OPAQUE, self.opaque(), |d| edit(d.bundle.as_mut().unwrap()))
    }

    fn head(&self, edit: impl Fn(&mut Plan, &mut Head)) -> Checked<String> {
        self.told(&self.person(CHECKED), self.checked(), false, |p, a| edit(p, &mut a.head))
    }

    fn load(&self, suite: usize, edit: impl Fn(&mut Copy)) -> Checked<String> {
        let (mut p, mut copy) = (self.person(suite), Scene::founded(&self.fw, suite));
        edit(&mut copy);
        p.join(&copy);
        let Shown::Loaded { t, n, .. } = p.load()?.shown[1] else { unreachable!() };
        Ok(format!("loads as {t} of {n}"))
    }

    /// A plan of a shared account that lists a coin under `policy`, with a bundle.
    fn shared_coin(&self, suite: usize) -> Checked<String> {
        let mut p = self.person(suite);
        p.join(&Scene::founded(&self.fw, suite));
        let mut export = p.export().unwrap();
        let alone = coin_policy(1, vec![prime_ledger::coin::key_digest(&export.coin_key)]);
        export.policy.get_or_insert(alone);
        let order = Order { coins: vec![CoinIn::own(&export, 0, int(77), SUBSIDY, int(0))], ..Default::default() };
        let draft =
            Draft::opaque(NETWORK, &self.fw.branches[0], &export, &order, self.net.tip(), b"", &mut Random::new(1));
        p.approve(&draft.unwrap().seal().request(0, 0, false, false)).map(|_| "the coin is signed".into())
    }

    fn update(&self, edit: impl Fn(&mut Firmware)) -> Checked<String> {
        let (mut p, mut new) = (self.person(CHECKED), self.fw.clone());
        edit(&mut new);
        p.device.update(new).map(|_| "installed".into())
    }

    /// Pays Bob from a plan signed with the entry and note that `make` gives, and lets Bob scan.
    fn scanned(&self, rule: &'static str, make: impl Fn(&Coins, &Pay) -> (Vec<u8>, Word)) -> Checked<String> {
        let mut draft = self.checked();
        let pay = Pay { text: vec![0; 16], ..self.to_bob() };
        let (bytes, rcm) = make(&self.coins_of_plan(), &pay);
        let b = draft.bundle.as_mut().unwrap();
        entries(b)[0] = DraftEntry { piece: Piece::Filler(bytes.clone()), bytes, leaf: ZERO };
        paid(b).note.rcm = rcm;
        let mut plan = draft.seal();
        without(&["M5.path"], || self.person(CHECKED).sign(&mut plan)).unwrap();
        let mut net = self.net.clone();
        net.mine(&[1; 4], &[plan.prove(&net, None).unwrap()]).unwrap();
        let mut wallet = Wallet::new(&self.fw, vec![self.bob.clone()], net.tip(), 1);
        wallet.sync(&net).unwrap();
        wallet.file.notes.first().map(|n| format!("credits {}", n.owned.note.v)).ok_or(Refusal(rule))
    }

    fn synced(&self, edit: impl Fn(&mut crate::net::Block)) -> Checked<String> {
        let mut net = self.net.clone();
        let at = net.blocks.iter().position(|b| b.txs.len() > 1).unwrap();
        edit(Arc::make_mut(&mut net.blocks[at]));
        let mut wallet = Wallet::new(&self.fw, vec![self.alice.clone()], 0, 1);
        wallet.sync(&net)?;
        Ok(format!("reads {} of 2 notes", wallet.credited(&net, 0).count()))
    }

    fn planned(&self, edit: impl Fn(&mut Wallet, &mut Order)) -> Checked<String> {
        let mut wallet = Wallet::new(&self.fw, vec![self.alice.clone()], 0, 1);
        wallet.sync(&self.net).unwrap();
        let mut order = Order { spends: self.notes.clone(), pays: vec![self.to_bob()], ..Default::default() };
        edit(&mut wallet, &mut order);
        wallet.plan(&self.net, 0, order).map(|_| "planned".into())
    }
}

fn entries(b: &mut DraftBundle) -> &mut Vec<DraftEntry> {
    let DraftMemo::Checked { entries, .. } = &mut b.memo else { unreachable!() };
    entries
}

fn memo_head(b: &mut DraftBundle) -> &mut Vec<u8> {
    let DraftMemo::Checked { head, .. } = &mut b.memo else { unreachable!() };
    head
}

fn paid(b: &mut DraftBundle) -> &mut Item {
    b.items.iter_mut().find(|y| matches!(y.role, Role::Paid { .. })).unwrap()
}

fn change(b: &mut DraftBundle) -> &mut Item {
    b.items.iter_mut().find(|y| matches!(y.role, Role::Own { .. })).unwrap()
}

fn opening(a: &mut Approval, role: fn(&Opening) -> bool) -> &mut Opening {
    a.bundle.as_mut().unwrap().actions.iter_mut().map(|x| &mut x.opening).find(|o| role(o)).unwrap()
}

fn entry_claim(a: &mut Approval) -> &mut Payee {
    let Opening::Paid { payee, .. } = opening(a, |o| matches!(o, Opening::Paid { .. })) else { unreachable!() };
    payee
}

/// Moves `v` out of the change and restates the record.
fn take_change(s: &Scene, b: &mut DraftBundle, v: u64) {
    change(b).note.v -= v;
    let (y, feemax) = (change(b).note.v, b.fee.feemax);
    if matches!(b.memo, DraftMemo::Checked { .. }) {
        *memo_head(b) = s.coins_of_plan().head(1, y, feemax);
    }
}

/// Replaces Bob's address, text and KEM in a checked plan.
fn repay(s: &Scene, b: &mut DraftBundle, kem: Kem, address: Address, text: Vec<u8>) {
    let keys = KeySet { kem, g: 8 };
    let (entry, note) = payee_entry(NETWORK, &s.coins_of_plan(), keys, 0, &address, paid(b).note.v, &text);
    entries(b)[0] = entry;
    (paid(b).note, paid(b).role) = (note, Role::Paid { k: ZERO, address, text, entry: 0 });
}

/// An output of `v` to Mallory, approved by the host's throwaway account.
fn foreign_output(s: &Scene, d: &mut Draft, v: u64) {
    d.parties.push(s.throwaway().export);
    let b = d.bundle.as_mut().unwrap();
    take_change(s, b, v);
    let note = Note { pk: s.mallory_pk(), v, rcm: int(1), psi: ZERO };
    b.items.push(Item { party: 1, note, theta: int(2), role: Role::Own { index: ZERO, k: int(3) } });
}

/// The fee note is approved by the host's throwaway account.
fn foreign_fee(s: &Scene, d: &mut Draft) {
    d.parties.push(s.throwaway().export);
    d.bundle.as_mut().unwrap().fee_party = 1;
}

pub struct Lie {
    /// The check that refuses, or none if the device's signature simply fits no transaction of the host's.
    pub rule: &'static str,
    /// Further checks that must be deleted for the lie to pass.
    pub also: &'static [&'static str],
    pub folded: bool,
    pub what: &'static str,
    pub run: fn(&Scene) -> Checked<String>,
}

fn lie(rule: &'static str, what: &'static str, run: fn(&Scene) -> Checked<String>) -> Lie {
    Lie { rule, also: &[], folded: false, what, run }
}

const OFF: u64 = 20_000_000;

pub fn lies() -> Vec<Lie> {
    let mut all = firmware_lies();
    all.extend(approval_lies());
    all.extend(memo_lies());
    all.extend(wallet_lies());
    all
}

fn firmware_lies() -> Vec<Lie> {
    vec![
        lie("V1.update-network", "an update moves to another network", |s| s.update(|f| f.network = 8)),
        lie("V1.update-suites", "an update drops a suite", |s| s.update(|f| drop(f.suites.pop()))),
        lie("V1.update-names", "an update adds an opaque suite under the checked one's name", |s| {
            let (mut p, mut new) = (s.person(CHECKED), s.fw.clone());
            new.suites.push(Suite { profile: Profile::Opaque, ..new.suites[CHECKED].clone() });
            p.device.update(new)?;
            p.entered.suite = 3;
            let order = Order { spends: s.notes.clone(), ..Default::default() };
            let (branch, tip) = (&s.fw.branches[0], s.net.tip());
            let mut plan = Draft::opaque(NETWORK, branch, &s.alice, &order, tip, b"", &mut Random::new(1))?.seal();
            p.sign(&mut plan)?;
            let (mut net, mut restored) = (s.net.clone(), Wallet::new(&s.fw, vec![s.alice.clone()], 0, 1));
            net.mine(&[1; 4], &[plan.prove(&net, None)?])?;
            net.wait(10);
            restored.sync(&net)?;
            Ok(format!("the change is stranded, and a restore finds {}", restored.balance(&net, 0)))
        }),
        lie("V1.update-numbers", "an update adds another build under the old number", |s| {
            let (mut p, mut new) = (s.person(CHECKED), s.fw.clone());
            new.schemes.push(Arc::new(HashSigner { build: Build::OtherStart(1 << 20), ..HashSigner::full() }));
            p.device.update(new)?;
            let request = s.checked().seal().request(0, 0, false, false);
            let first = p.approve(&request)?.1;
            p.entered.scheme = 1;
            let differ = p.export()?.account == s.alice.account && p.approve(&request)?.1 != first;
            Ok(format!("one key signs one message in two ways: {differ}"))
        }),
        lie("V1.update-branches", "an update changes a branch's format", |s| s.update(|f| f.branches[0].format = 2)),
        lie("V1.update-memo", "a branch raises the hold under the old memo version", |s| {
            s.update(|f| {
                f.branches.push(Branch { id: 2, memo: version(1, Kem::MlKem768, 20, false), ..f.branches[0].clone() })
            })
        }),
        lie("V1.update-schemes", "an update drops a scheme", |s| s.update(|f| f.schemes.clear())),
        lie("V1.update-bytes", "a build starts its searches elsewhere", |s| {
            s.update(|f| {
                f.schemes[0] = Arc::new(HashSigner { build: Build::OtherStart(1 << 20), ..HashSigner::full() })
            })
        }),
        lie("V1.update-bytes", "a build hedges its searches", |s| {
            s.update(|f| f.schemes[0] = Arc::new(HashSigner { build: Build::HedgedCounters, ..HashSigner::full() }))
        }),
        lie("V1.admitted", "a scheme that the branch does not admit", |s| {
            let mut p = s.person(CHECKED);
            p.device.firmware.schemes.push(Arc::new(HashSigner::small(Build::Specified)));
            p.entered.scheme = 1;
            p.address(false, &[1; 16]).map(|_| "an address is shown".into())
        }),
        lie("V1.network", "a transaction of another network", |s| s.head(|p, h| (p.tx.network, h.network) = (8, 8))),
        lie("V3.index", "account 8, which no restore scans", |s| {
            let mut p = s.person(CHECKED);
            p.entered.index = 8;
            p.address(false, &[1; 16]).map(|_| "an address is shown".into())
        }),
        lie("V3.threshold", "t = 0", |s| s.load(CHECKED, |c| c.t = 0)),
        lie("V3.threshold", "t above n", |s| s.load(CHECKED, |c| c.t = 3)),
        lie("V3.gaps", "a gap between seats", |s| s.load(CHECKED, |c| c.seats[1].number = 5)),
        lie("V3.lengths", "a part of 31 bytes", |s| s.load(CHECKED, |c| c.seats[1].part.truncate(31))),
        lie("V3.lengths", "a key for coins outside the annex Keys", |s| {
            s.load(CHECKED, |c| c.seats[1].coin = vec![1; 32])
        }),
        lie("V3.distinct-keys", "one key at two seats", |s| {
            s.load(CHECKED, |c| c.seats.push(Seat { number: 2, uw: vec![1; 32], ..c.seats[1].clone() }))
        }),
        lie("V3.distinct-words", "one upgrade word at two seats", |s| {
            s.load(CHECKED, |c| c.seats[1].uw = c.seats[0].uw.clone())
        }),
        lie("V3.own-leaf", "the device's key is replaced", |s| s.load(CHECKED, |c| c.seats[0].key = vec![1; 32])),
        lie("V3.own-part", "the device's part is at another seat", |s| {
            s.load(CHECKED, |c| (c.seats[0].part, c.seats[1].part) = (c.seats[1].part.clone(), c.seats[0].part.clone()))
        }),
        lie("V4.consent", "the owner declines", |s| {
            let mut cable = Cable::approval(None, &s.checked().seal().request(0, 0, false, false));
            let p = s.person(CHECKED);
            p.device.approve(&p.entered, &mut cable, &mut Screens { shown: vec![], consents: false })?;
            Ok(format!("{} signature leaves", cable.replies.len()))
        }),
        lie("V4.consent", "the owner declines an export", |s| {
            let (p, mut request) = (s.person(CHECKED), Writer::default());
            request.u32(1);
            let mut cable = Cable::new(request);
            p.device.export(&p.entered, &mut cable, &mut Screens { shown: vec![], consents: false })?;
            Ok(format!("{} export leaves", cable.replies.len()))
        }),
        lie("V4.fault", "a glitch in a signature on a coin", |s| {
            let p = s.person(CHECKED);
            p.device.coin_glitch.set(true);
            s.told(&p, s.clear(int(6)), false, |_, _| ())
        }),
        lie("V4.fault", "a glitch moves the search for counters", |s| {
            let p = s.person(CHECKED);
            p.device.glitch.set(Some(Arc::new(HashSigner { build: Build::OtherStart(1 << 20), ..HashSigner::full() })));
            s.told(&p, s.checked(), false, |_, _| ())
        }),
        lie("V5.single", "a coin address for a shared account", |s| {
            let mut p = s.person(CHECKED);
            p.join(&s.copy);
            p.address(true, &[0; 16]).map(|_| "an address is shown".into())
        }),
        lie("V5.coin-index", "a coin address with index 2^16", |s| {
            s.person(CHECKED).address(true, &(1u128 << 16).to_le_bytes()).map(|_| "an address is shown".into())
        }),
        lie("Keys.annex", "a suite of the annex Keys, not entered", |s| {
            let mut p = s.person(KEYS);
            p.entered.keys = false;
            p.export().map(|_| "exported".into())
        }),
        lie("Keys.own-key", "the member's key for coins is replaced", |s| {
            s.load(KEYS, |c| c.seats[0].coin = vec![1; 32])
        }),
        lie("Keys.no-bundle", "a shared coin is shielded", |s| s.shared_coin(KEYS)),
    ]
}

fn approval_lies() -> Vec<Lie> {
    vec![
        lie("V6.branch", "an unknown branch", |s| s.head(|p, h| (p.tx.branch, h.branch) = (9, 9))),
        lie("V6.format", "an unknown format", |s| s.head(|p, h| (p.tx.format, h.format) = (9, 9))),
        lie("V6.unused", "nonzero unused bytes", |s| s.head(|_, h| h.unused = [1, 0])),
        lie("V6.unused", "a count of actions with no bundle", |s| {
            s.told(&s.person(CHECKED), s.clear(int(6)), false, |_, a| a.head.actions = 1)
        }),
        lie("V6.fit", "a mark beyond the outputs", |s| s.built(CHECKED, s.clear(int(6)), |d| d.marked = 2)),
        lie("V6.fit", "a flag of 2", |s| {
            s.told(&s.person(CHECKED), s.clear(int(6)), false, |_, a| a.coins[0].listed = 2)
        }),
        lie("V6.fit", "a position beyond the tree", |s| {
            s.told(&s.person(CHECKED), s.checked(), false, |_, a| {
                let Payee::Entry { position, .. } = entry_claim(a) else { unreachable!() };
                *position += 1 << 20;
            })
        }),
        lie("V6.trailing", "bytes after the request", |s| {
            s.told(&s.person(CHECKED), s.checked(), false, |_, a| a.trailing = vec![0])
        }),
        lie("V6.vbal", "vBal above MAX", |s| s.head(|_, h| h.vbal = MAX as i64 + 1)),
        lie("V6.vbal-action", "vBal with no action", |s| {
            let order = Order { coins: s.opaque_coins.clone(), ..Default::default() };
            s.built(OPAQUE, s.opaque_order(order), |d| d.bundle.as_mut().unwrap().items.clear())
        }),
        lie("V6.expiry", "no bundle and no expiry", |s| s.built(CHECKED, s.clear(int(6)), |d| d.expiry = 0)),
        lie("V6.coinbase", "a coinbase", |s| {
            s.told(&s.person(CHECKED), s.clear(int(6)), false, |_, a| a.coins[0].kind = 2)
        }),
        lie("V6.amount", "an input above MAX", |s| {
            s.built(CHECKED, s.clear(int(6)), |d| d.coins[0].record.amount = MAX + 1)
        }),
        lie("V6.amount", "an output above MAX", |s| {
            s.built(CHECKED, s.clear(int(6)), |d| d.outputs[0].value = MAX + 1)
        }),
        lie("V6.single", "a shared account lists a coin", |s| s.shared_coin(OPAQUE)),
        lie("V6.all-listed", "no bundle: two approvals list one coin each", |s| {
            s.by_halves(&s.person(CHECKED), s.clear(int(6)))
        }),
        lie("V6.repeat", "an id twice, held", |s| {
            s.built(CHECKED, s.clear(int(6)), |d| d.coins[1] = d.coins[0].clone())
        }),
        lie("V6.repeat", "an id twice, replayed", |s| {
            let mut d = s.clear(int(6));
            d.coins[1] = d.coins[0].clone();
            s.told(&s.person(CHECKED), d, true, |_, _| ())
        }),
        lie("V6.same-ids", "an id twice, with another sorted list", |s| {
            let mut d = s.clear(int(6));
            d.coins[1] = d.coins[0].clone();
            s.told(&s.person(CHECKED), d, true, |_, a| a.sorted[1] = [u64::MAX; 4])
        }),
        lie("V6.link", "an own coin passed as foreign is replayed in a second approval", |s| {
            let (p, mut d) =
                (s.person(OPAQUE), s.opaque_order(Order { coins: s.opaque_coins.clone(), ..Default::default() }));
            d.coins[1].listed = None;
            let replies = p.approve(&d.clone().seal().request(0, 0, true, false)).unwrap().1;
            s.told(&p, d, true, |plan, a| {
                a.links[0].1 = s.opaque_coins[1].id;
                plan.take(0, 0, &s.opaque.coin_key, replies[1..].to_vec());
            })
        }),
        lie("V6.value", "a note above MAX", |s| s.o(|b| paid(b).note.v = MAX + 1)),
        lie("V6.value", "a fee note above MAX", |s| s.o(|b| b.fee.w = MAX + 1)),
        lie("V6.order", "a word twice", |s| {
            s.o(|b| {
                let twin = paid(b).clone();
                b.items.push(twin);
            })
        }),
        lie("V6.order", "words out of order", |s| {
            s.told(&s.person(CHECKED), s.checked(), false, |_, a| a.bundle.as_mut().unwrap().actions.swap(0, 1))
        }),
        lie("V6.whole", "an unopened output to the host", |s| {
            s.built(CHECKED, s.checked(), |d| foreign_output(s, d, OFF))
        }),
        lie("V6.whole", "a fee note of another account", |s| {
            let (p, mut d) = (s.person(OPAQUE), s.opaque());
            foreign_fee(s, &mut d);
            s.told(&p, d, false, |plan, a| a.bundle = plan.request(0, 0, false, true).bundle)
        }),
        lie("V6.rk", "change is shown, and the word pays the host", |s| {
            let mut d = s.checked();
            change(d.bundle.as_mut().unwrap()).note.pk = s.mallory_pk();
            s.told(&s.person(CHECKED), d, false, |_, _| ())
        }),
        lie("V6.fcw", "the cap is larger than shown", |s| {
            let mut d = s.opaque();
            let b = d.bundle.as_mut().unwrap();
            b.fee.w += OFF;
            b.fee.feemax += OFF;
            change(b).note.v -= OFF;
            s.told(&s.person(OPAQUE), d, false, |_, a| a.bundle.as_mut().unwrap().fee.feemax -= OFF)
        }),
        lie("V6.feemax", "a cap above the fee note", |s| s.o(|b| b.fee.feemax += 1)),
        lie("V6.fee-change", "fee change goes to the host", |s| {
            s.o(|b| {
                (b.fee.pk, b.fee_index) = (s.mallory_pk(), None);
                b.fee.w += OFF;
                change(b).note.v -= OFF;
            })
        }),
        lie("V6.emax", "no last epoch and no expiry", |s| {
            s.built(OPAQUE, s.opaque(), |d| (d.expiry, d.bundle.as_mut().unwrap().fee.emax) = (0, ELAST))
        }),
        lie("V6.nothing", "nothing of the account is spent", |s| {
            let mut p = s.person(OPAQUE);
            p.entered.name_all = true;
            s.told(
                &p,
                s.opaque_order(Order { coins: vec![s.mallory_coin.clone()], ..Default::default() }),
                false,
                |_, _| (),
            )
        }),
        lie("V6.holds-fcw", "joint, under another account's cap: two approvals list one coin each", |s| {
            let (mut p, mut d) =
                (s.person(OPAQUE), s.opaque_order(Order { coins: s.opaque_coins.clone(), ..Default::default() }));
            p.entered.joint = true;
            foreign_fee(s, &mut d);
            s.by_halves(&p, d)
        }),
        lie("Joint.undated", "joint: an unopened cap with no last epoch", |s| {
            let (mut p, mut d) = (s.person(OPAQUE), s.opaque());
            (d.expiry, d.bundle.as_mut().unwrap().fee.emax) = (0, ELAST);
            (p.entered.joint, p.entered.name_all) = (true, true);
            foreign_fee(s, &mut d);
            s.told(&p, d, false, |_, _| ())
        }),
        lie("V7.own", "a foreign coin is listed", |s| {
            s.built(CHECKED, s.clear(int(6)), |d| {
                d.coins.push(CoinIn { listed: Some((0, ZERO)), ..s.mallory_coin.clone() })
            })
        }),
        lie("V7.range", "change goes to a shown address", |s| {
            s.o(|b| {
                let index = shown_index(s.keys(), &[1; 16]);
                (change(b).note.pk, change(b).role) = (s.opaque.account.keys(&index).pk, Role::Own { index, k: ZERO });
            })
        }),
        lie("V7.range", "fee change goes to a shown address", |s| {
            s.o(|b| {
                let index = shown_index(s.keys(), &[1; 16]);
                (b.fee.pk, b.fee_index) = (s.opaque.account.keys(&index).pk, Some(index));
                b.fee.w += OFF;
                change(b).note.v -= OFF;
            })
        }),
        lie("V7.mark-asked", "the host marks change unasked", |s| {
            s.built(CHECKED, s.clear(s.back()), |d| d.marked = 1)
        }),
        lie("V7.marked-own", "marked change goes to the host", |s| {
            let (p, d) = s.marked(s.mallory_coin.record.owner());
            s.told(&p, d, false, |_, _| ())
        }),
        lie("V7.marked-own", "marked change has the host's upgrade word", |s| {
            let salt = s.alice.account.salt(&marked_index(&s.coins[0].id));
            let (p, d) = s.marked(owner_word(&salt, &s.alice.policy.as_ref().unwrap().word(), &int(1)));
            s.told(&p, d, false, |_, _| ())
        }),
        lie("V7.marked-own", "marked change has a second key", |s| {
            let digests = vec![s.alice.policy.as_ref().unwrap().digests[0], s.mallory_key.digest()];
            let (p, d) = s.marked(s.alice.account.owner(&coin_policy(1, digests), &marked_index(&s.coins[0].id)));
            s.told(&p, d, false, |_, _| ())
        }),
        lie("V7.marked-own", "a shared account marks change", |s| {
            let mut p = s.person(OPAQUE);
            p.join(&Scene::founded(&s.fw, OPAQUE));
            p.entered.mark_change = true;
            let export = p.export().unwrap();
            let alone = coin_policy(1, vec![prime_ledger::coin::key_digest(&export.coin_key)]);
            let index = change_index(&ZERO);
            let note = Note { pk: export.account.keys(&index).pk, v: SUBSIDY, rcm: ZERO, psi: ZERO };
            let outputs = vec![Output { owner: export.account.owner(&alone, &marked_index(&ZERO)), value: 0 }];
            let order = Order { spends: vec![Owned { note, index }], outputs, ..Default::default() };
            let draft = Draft::opaque(NETWORK, &s.fw.branches[0], &export, &order, 0, b"", &mut Random::new(1))?;
            p.approve(&Draft { marked: 0, ..draft }.seal().request(0, 0, false, false)).map(|_| "approved".into())
        }),
        lie("V7.marked-value", "notes are unshielded as marked change", |s| {
            let owner = s.alice.account.owner(s.alice.policy.as_ref().unwrap(), &marked_index(&s.coins[0].id));
            let outputs = vec![Output { owner, value: SUBSIDY + 1 }];
            let order = Order { spends: s.notes.clone(), coins: s.coins[..1].into(), outputs, ..Default::default() };
            let mut p = s.person(CHECKED);
            p.entered.mark_change = true;
            s.told(&p, Draft { marked: 0, ..s.checked_order(order) }, false, |_, _| ())
        }),
        lie("V8.kind", "a note is paid to a coin's address", |s| {
            s.o(|b| {
                (paid(b).note.pk, paid(b).role) =
                    (int(5), Role::Paid { k: ZERO, address: Address::coin(&int(5)), text: vec![], entry: 0 })
            })
        }),
        lie("V8.name", "no input is named", |s| s.head(|_, h| h.named = 2)),
        lie("", "a coin's amount is understated", |s| {
            s.built(CHECKED, s.clear(int(6)), |d| d.coins[0].record.amount -= UNIT)
        }),
        lie("", "a note's value is understated", |s| {
            s.c(|b| {
                b.items[0].note.v -= OFF;
                take_change(s, b, OFF);
            })
        }),
        lie("", "an output is left off the request", |s| {
            s.told(&s.person(CHECKED), s.clear(int(6)), false, |_, a| {
                a.outputs.pop();
                a.head.outputs -= 1;
            })
        }),
        lie("", "an own coin is passed as foreign", |s| {
            let order = Order { coins: s.opaque_coins.clone(), ..Default::default() };
            s.built(OPAQUE, s.opaque_order(order), |d| d.coins[1].listed = None)
        }),
    ]
}

fn memo_lies() -> Vec<Lie> {
    vec![
        lie("M0.joint", "a joint payment with checked memos", |s| {
            let (mut p, mut d) = (s.person(CHECKED), s.checked());
            p.entered.joint = true;
            foreign_output(s, &mut d, OFF);
            s.told(&p, d, false, |_, _| ())
        }),
        lie("M1.version", "another memo version", |s| s.c(|b| memo_head(b)[0] = 2)),
        lie("M1.text", "texts of 8 bytes", |s| s.c(|b| repay(s, b, Kem::MlKem768, s.to_bob().address, vec![1; 8]))),
        lie("M1.text", "texts of 513 bytes", |s| s.c(|b| repay(s, b, Kem::MlKem768, s.to_bob().address, vec![1; 513]))),
        lie("M1.entries", "1,469 entries", |s| {
            s.c(|b| {
                let (zero, filler) = (change(b).clone(), s.coins_of_plan().filler(s.keys(), 0, 16));
                for i in 0..memo::MAX_ENTRIES as u64 + 2 {
                    b.items.push(Item { note: Note { v: 0, rcm: int(i), ..zero.note }, ..zero.clone() });
                }
                let filler = DraftEntry { piece: Piece::Filler(filler.clone()), bytes: filler, leaf: ZERO };
                entries(b).resize(memo::MAX_ENTRIES + 1, filler);
            })
        }),
        lie("M1.mark", "a wrong mark", |s| s.c(|b| memo_head(b)[17] ^= 1)),
        lie("M1.record", "a record above MAX, and no change", |s| {
            s.c(|b| {
                *memo_head(b) = s.coins_of_plan().head(1, MAX + 1, b.fee.feemax);
                let v = std::mem::take(&mut change(b).note.v);
                paid(b).note.v += v;
                repay(s, b, Kem::MlKem768, s.to_bob().address, vec![0; 16]);
            })
        }),
        Lie {
            also: &["M3.text"],
            ..lie("M1.kem", "an address of another KEM, padded by its text", |s| {
                let address = s.bob.account.address(KeySet { kem: Kem::MlKem512, g: 8 }, &[1; 16]);
                s.c(|b| repay(s, b, Kem::MlKem512, address.clone(), vec![0; 16 + 320]))
            })
        },
        lie("M2.k", "another blinding word for the cap", |s| s.c(|b| b.k = int(1))),
        lie("M2.expiry", "expiry 0", |s| s.built(CHECKED, s.checked(), |d| d.expiry = 0)),
        lie("M2.listed", "a foreign coin", |s| {
            let coins = vec![s.mallory_coin.clone()];
            s.built(CHECKED, s.checked_order(Order { spends: s.notes.clone(), coins, ..Default::default() }), |_| ())
        }),
        lie("M2.key", "the fee note at another own key", |s| {
            let index = change_index(&int(1));
            s.c(|b| (b.fee.pk, b.fee_index) = (s.alice.account.keys(&index).pk, Some(index)))
        }),
        lie("M2.rcm", "the fee note with other randomness", |s| s.c(|b| b.fee.rcm = int(1))),
        lie("M2.feemax", "a record with another cap", |s| {
            s.c(|b| *memo_head(b) = s.coins_of_plan().head(1, change(b).note.v, b.fee.feemax + 1))
        }),
        lie("M2.w", "change moved into the fee note", |s| {
            s.c(|b| {
                take_change(s, b, OFF);
                b.fee.w += OFF;
            })
        }),
        Lie {
            folded: true,
            ..lie("M2.w", "folded: a record with another worth", |s| {
                s.c(|b| *memo_head(b) = s.coins_of_plan().head(1, b.fee.w - 1, b.fee.feemax))
            })
        },
        lie("M2.emax", "a later last epoch", |s| s.c(|b| b.fee.emax += 1)),
        lie("address.checksum", "an address of another network", |s| {
            s.c(|b| {
                let Piece::Payee { address, .. } = &mut entries(b)[0].piece else { unreachable!() };
                *address = s.to_bob().address.encode(8);
            })
        }),
        lie("address.key", "a KEM key with a coefficient above the modulus", |s| {
            let mut address = s.to_bob().address;
            address.body[48..50].copy_from_slice(&[0xff, 0x0f]);
            s.c(|b| repay(s, b, Kem::MlKem768, address.clone(), vec![0; 16]))
        }),
        lie("M3.text", "texts of 15 and 17 bytes", |s| {
            let pays = vec![Pay { v: OFF, ..s.to_bob() }; 2];
            s.built(CHECKED, s.checked_order(Order { spends: s.notes.clone(), pays, ..Default::default() }), |d| {
                let b = d.bundle.as_mut().unwrap();
                for (a, len) in [15, 17].into_iter().enumerate() {
                    let (address, text) = (s.to_bob().address, vec![1; len]);
                    let (entry, note) =
                        payee_entry(NETWORK, &s.coins_of_plan(), s.keys(), a as u32, &address, OFF, &text);
                    entries(b)[a] = entry;
                    let y =
                        b.items.iter_mut().find(|y| matches!(y.role, Role::Paid { entry, .. } if entry == a)).unwrap();
                    (y.note, y.role) = (note, Role::Paid { k: ZERO, address, text, entry: a });
                }
            })
        }),
        lie("", "the memo holds another entry than the one described", |s| s.c(|b| entries(b)[0].bytes[0] ^= 1)),
        Lie {
            folded: true,
            ..lie("M4.folded", "folded: a change output beside the fee note", |s| {
                let coins = vec![s.coins[0].clone()];
                s.built(CHECKED, s.checked_order(Order { spends: s.notes.clone(), coins, ..Default::default() }), |d| {
                    let (b, c) = (d.bundle.as_mut().unwrap(), s.coins_of_plan());
                    b.fee.w /= 2;
                    *memo_head(b) = c.head(1, b.fee.w, b.fee.feemax);
                    let note = Note { pk: b.fee.pk, v: b.fee.w, rcm: c.change_rcm(), psi: ZERO };
                    b.items.push(Item { party: 0, note, theta: ZERO, role: Role::Own { index: c.index(), k: ZERO } });
                })
            })
        },
        lie("M4.value", "change of another value than the record's", |s| {
            s.c(|b| *memo_head(b) = s.coins_of_plan().head(1, 1, b.fee.feemax))
        }),
        lie("M4.rcm", "change with the host's randomness", |s| s.c(|b| change(b).note.rcm = int(1))),
        lie("M4.once", "the change note twice", |s| {
            s.c(|b| {
                let half = change(b).note.v / 2;
                take_change(s, b, half);
                let twin = Item { theta: int(1), ..change(b).clone() };
                b.items.push(twin);
            })
        }),
        lie("M4.key", "change at another own key", |s| {
            let index = change_index(&int(1));
            s.c(|b| {
                (change(b).note.pk, change(b).role) = (s.alice.account.keys(&index).pk, Role::Own { index, k: ZERO })
            })
        }),
        Lie {
            also: &["V9.record-key"],
            ..lie("M4.value", "a line that pays the record's key", |s| {
                let mut address = s.to_bob().address;
                let pk = s.alice.account.keys(&s.coins_of_plan().index()).pk;
                address.body[16..48].copy_from_slice(&prime_ledger::word::to_bytes(&pk));
                s.c(|b| repay(s, b, Kem::MlKem768, address.clone(), vec![0; 16]))
            })
        },
        lie("M5.path", "the payee's note has the host's randomness", |s| s.c(|b| paid(b).note.rcm = int(1))),
        lie("M5.path", "the payee's entry is a filler", |s| {
            let filler = s.coins_of_plan().filler(s.keys(), 0, 16);
            s.c(|b| {
                entries(b)[0] = DraftEntry { piece: Piece::Filler(filler.clone()), bytes: filler.clone(), leaf: ZERO }
            })
        }),
        lie("M5.path", "another text is shown", |s| {
            s.told(&s.person(CHECKED), s.checked(), false, |_, a| {
                let Payee::Entry { text, .. } = entry_claim(a) else { unreachable!() };
                text[0] = b't';
            })
        }),
        lie("M5.path", "the payee's fingerprint is shown for the host's key", |s| {
            let mut d = s.checked();
            let address = s.mallory.account.address(s.keys(), &[2; 16]);
            repay(s, d.bundle.as_mut().unwrap(), Kem::MlKem768, address, vec![0; 16]);
            s.told(&s.person(CHECKED), d, false, |_, a| {
                let Payee::Entry { fp, .. } = entry_claim(a) else { unreachable!() };
                *fp = s.to_bob().address.fingerprint(NETWORK);
            })
        }),
    ]
}

fn wallet_lies() -> Vec<Lie> {
    vec![
        lie("7.decapsulate", "a ciphertext that is no encapsulation", |s| {
            s.scanned("7.decapsulate", |c, p| {
                let (k, mut ct) = Kem::MlKem768.encapsulate(p.address.ek(), &[1; 32]);
                ct[0] ^= 1;
                let e = c.seal(&k, ct, &p.address, p.v, &p.text);
                (e.bytes, e.rcm)
            })
        }),
        lie("7.key-number", "an entry under another of the eight keys", |s| {
            s.scanned("7.key-number", |c, p| {
                let other = (s.bob.account.kem_number(s.keys(), &p.address.j()) + 1) % 8;
                let (k, ct) = Kem::MlKem768.encapsulate(&s.bob.account.kem_key(s.keys(), other).ek, &[1; 32]);
                let e = c.seal(&k, ct, &p.address, p.v, &p.text);
                (e.bytes, e.rcm)
            })
        }),
        lie("7.box", "a box with another key", |s| {
            s.scanned("7.box", |c, p| {
                let mut e = c.entry(s.keys(), 0, &p.address, p.v, &p.text);
                e.bytes[1088 + 57] ^= 1;
                (e.bytes, e.rcm)
            })
        }),
        lie("7.published", "an entry for a note that is not made", |s| {
            s.scanned("7.published", |c, p| {
                let e = c.entry(s.keys(), 0, &p.address, 2 * p.v, &p.text);
                (e.bytes, e.rcm)
            })
        }),
        lie("10.txids", "a server spoils a memo", |s| {
            s.synced(|b| b.txs[1].tx.bundle.as_mut().unwrap().body.effects.memo[17] ^= 1)
        }),
        Lie {
            also: &["10.auth", "10.anchor"],
            ..lie("10.txids", "a server drops a transaction", |s| s.synced(|b| drop(b.txs.pop())))
        },
        Lie {
            also: &["10.anchor"],
            ..lie("10.auth", "a server changes a tachygram", |s| {
                s.synced(|b| b.txs[1].tx.bundle.as_mut().unwrap().body.pairs[0] = [int(1), int(2)])
            })
        },
        lie("10.auth", "a server changes the fee", |s| {
            s.synced(|b| b.txs[1].tx.bundle.as_mut().unwrap().body.fee -= 1)
        }),
        lie("10.anchor", "a server changes a tachygram below the first block scanned", |s| {
            let mut net = s.net.clone();
            let at = net.blocks.iter().position(|b| b.txs.len() > 1).unwrap();
            Arc::make_mut(&mut net.blocks[at]).txs[1].tx.bundle.as_mut().unwrap().body.pairs[0] = [int(1), int(2)];
            let mut wallet = Wallet::new(&s.fw, vec![s.bob.clone()], at as u32 + 101, 1);
            wallet.sync(&net).map(|_| "a false epoch is kept as evidence".into())
        }),
        lie("12.coin", "a specified coin is spent", |s| {
            s.planned(|_, o| o.coins = vec![CoinIn { id: int(1), ..s.coins[0].clone() }])
        }),
        lie("12.short", "the specified notes do not cover the fee", |s| s.planned(|_, o| o.pays[0].v *= 2)),
        lie("13.spent", "a specified note is spent", |s| s.planned(|w, _| w.file.notes[0].spent = Some(1))),
        lie("13.locked", "a specified note is locked", |s| {
            s.planned(|w, o| w.file.locks.extend([(o.spends[0].note.cm(), u32::MAX)]))
        }),
        lie("14.small", "a plan under throwaway keys leaves a remainder of 5,000", |s| {
            let outputs = vec![Output { owner: int(5), value: SUBSIDY - 7 * UNIT - SMALL }];
            let order = Order { coins: vec![s.mallory_coin.clone()], outputs, ..Default::default() };
            let mut wallet = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 1);
            wallet.plan_unowned(&s.net, 0, order, &s.throwaway()).map(|_| "planned".into())
        }),
        Lie {
            folded: true,
            ..lie("14.small", "folded: the same remainder in the fee note", |s| {
                let outputs = vec![Output { owner: int(5), value: SUBSIDY - 7 * UNIT - SMALL }];
                let order = Order { coins: vec![s.mallory_coin.clone()], outputs, ..Default::default() };
                let mut wallet = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 1);
                wallet.plan_unowned(&s.net, 0, order, &s.throwaway()).map(|_| "planned".into())
            })
        },
        lie("14.unowned", "a plan under throwaway keys needs own notes", |s| {
            let outputs = vec![Output { owner: int(5), value: SUBSIDY }];
            let order = Order { coins: vec![s.mallory_coin.clone()], outputs, ..Default::default() };
            let mut wallet = Wallet::new(&s.fw, vec![s.alice.clone()], 0, 1);
            wallet.sync(&s.net).unwrap();
            wallet.plan_unowned(&s.net, 0, order, &s.throwaway()).map(|_| "planned".into())
        }),
        lie("14.expiry", "a member proposes a later expiry", |s| {
            let order = Order { spends: s.notes.clone(), ..Default::default() };
            let mut wallet = Wallet::new(&s.fw, vec![s.alice.clone()], 0, 1);
            wallet.second(&s.net, 0, &order, Z, s.net.tip() + 41).map(|_| "rebuilt".into())
        }),
        lie("4.cap", "a fee above the cap", |s| {
            s.planned(|_, o| (o.pays, o.text_len) = (vec![Pay { v: 1, ..s.to_bob() }; 48], 512))
        }),
    ]
}

/// Runs a lie with all checks, and then without those that it names.
pub fn run(lie: &Lie, scene: &Scene) -> (Checked<String>, Checked<String>) {
    ((lie.run)(scene), without(&[&[lie.rule], lie.also].concat(), || (lie.run)(scene)))
}
