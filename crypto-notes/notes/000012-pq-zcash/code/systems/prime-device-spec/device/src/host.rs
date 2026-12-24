//! The host's side of an approval: laying out a plan (memo rules 3 to 6, G1 to G3), writing the request for each
//! account, and completing the transaction from the replies.
use crate::account::*;
use crate::device::{Branch, Link, Reply};
use crate::kem::Kem;
use crate::memo::{self, Coins, Tree, Version, EPOCH};
use crate::net::{Act, Approved, Group, Net, Witness};
use crate::prf::{blind, prf};
use crate::request::*;
use crate::scheme::Scheme;
use prime_ledger::check::{need, Checked};
use prime_ledger::coin::{key_digest, Policy, Record, Signer, OUTPUT};
use prime_ledger::notes::{self, FeeNote, Link as Kind13, Note};
use prime_ledger::tx::{self, Body, Effects, Input, Output, Tx};
use prime_ledger::word::{byte_key, sorted, Word, ELAST, ZERO};

/// The assumed price of a fee unit, in base units.
pub const UNIT: u64 = 10_000;

/// U6.
pub fn fee_units(kem: Kem, actions: usize, memo_len: usize, coins: usize) -> u64 {
    let divisor = if kem == Kem::MlKem1024 { 1800 } else { 1300 };
    (2.max(actions.saturating_sub(2)).max(memo_len.div_ceil(divisor)) + 5 * coins) as u64
}

/// The host's generator, seeded for repeatable runs.
#[derive(Clone)]
pub struct Random(Word, u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random([seed, 0, 0, 0], 0)
    }

    pub fn word(&mut self) -> Word {
        self.1 += 1;
        prf("host random", &self.0).int(self.1).finish()
    }

    pub fn nonce(&mut self) -> [u8; 16] {
        prf("nonce", &self.word()).array()
    }
}

/// A request in memory, and the replies to it.
pub struct Cable {
    request: Vec<u8>,
    at: usize,
    /// Where the request ends. What follows is read only after the owner's consent.
    end: usize,
    pub replies: Vec<Reply>,
}

impl Cable {
    pub fn new(request: Writer) -> Cable {
        Cable { end: request.0.len(), request: request.0, at: 0, replies: vec![] }
    }

    pub fn approval(copy: Option<&Copy>, a: &Approval) -> Cable {
        let mut w = Writer::default();
        if let Some(copy) = copy {
            w.copy(copy);
        }
        a.write(&mut w);
        let end = w.0.len();
        a.write_links(&mut w);
        Cable { end, ..Cable::new(w) }
    }

    /// The same request after `edit`, which may also shorten it.
    pub fn edited(&self, edit: impl Fn(&mut Vec<u8>)) -> Cable {
        let mut request = self.request.clone();
        edit(&mut request);
        Cable { end: self.end.min(request.len()), request, at: 0, replies: vec![] }
    }

    pub fn request_len(&self) -> usize {
        self.request.len()
    }
}

impl Link for Cable {
    fn read(&mut self, buf: &mut [u8]) -> bool {
        let Some(bytes) = self.request.get(self.at..self.at + buf.len()) else { return false };
        buf.copy_from_slice(bytes);
        self.at += buf.len();
        true
    }

    fn ended(&mut self) -> bool {
        std::mem::replace(&mut self.at, self.end) == self.end
    }

    fn send(&mut self, reply: Reply) {
        self.replies.push(reply)
    }
}

/// A note with the index of its address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owned {
    pub note: Note,
    pub index: Word,
}

/// A coin with the opening of its owner word.
#[derive(Clone, Debug)]
pub struct CoinIn {
    pub id: Word,
    pub record: Record,
    /// The party that lists the coin, and the index of its owner word.
    pub listed: Option<(usize, Word)>,
}

impl CoinIn {
    pub fn own(export: &Export, party: usize, id: Word, amount: u64, j: Word) -> CoinIn {
        let policy: Policy = export.policy.clone().unwrap();
        let record = Record { amount, salt: export.account.salt(&j), uw: ZERO, policy, signers: vec![] };
        CoinIn { id, record, listed: Some((party, j)) }
    }
}

#[derive(Clone, Debug)]
pub enum Role {
    Spend {
        index: Word,
    },
    Own {
        index: Word,
        k: Word,
    },
    /// `entry` is the place of the payee's entry in the draft, with checked memos.
    Paid {
        k: Word,
        address: Address,
        text: Vec<u8>,
        entry: usize,
    },
}

#[derive(Clone, Debug)]
pub struct Item {
    pub party: usize,
    pub note: Note,
    pub theta: Word,
    pub role: Role,
}

#[derive(Clone, Debug)]
pub struct DraftEntry {
    pub piece: Piece,
    pub bytes: Vec<u8>,
    pub leaf: Word,
}

#[derive(Clone, Debug)]
pub enum DraftMemo {
    Opaque(Vec<u8>),
    Checked { head: Vec<u8>, entries: Vec<DraftEntry> },
}

#[derive(Clone, Debug)]
pub struct DraftBundle {
    pub items: Vec<Item>,
    pub memo: DraftMemo,
    pub fee: FeeNote,
    pub fee_party: usize,
    pub fee_index: Option<Word>,
    pub k: Word,
}

/// A plan before its words are computed.
#[derive(Clone, Debug)]
pub struct Draft {
    pub network: u32,
    pub branch: Branch,
    pub parties: Vec<Export>,
    pub lock: u32,
    pub expiry: u32,
    pub coins: Vec<CoinIn>,
    pub outputs: Vec<Output>,
    pub marked: u32,
    pub bundle: Option<DraftBundle>,
}

/// A payment to a note's address.
#[derive(Clone, Debug)]
pub struct Pay {
    pub address: Address,
    pub v: u64,
    pub text: Vec<u8>,
}

/// What one account is to spend and pay.
#[derive(Clone, Debug, Default)]
pub struct Order {
    pub spends: Vec<Owned>,
    pub coins: Vec<CoinIn>,
    pub pays: Vec<Pay>,
    pub outputs: Vec<Output>,
    /// The length of texts, if above 16 bytes.
    pub text_len: usize,
}

impl Order {
    fn surplus(&self) -> i128 {
        let sum = |values: &mut dyn Iterator<Item = u64>| values.map(|v| v as i128).sum::<i128>();
        sum(&mut self.spends.iter().map(|s| s.note.v)) + sum(&mut self.coins.iter().map(|c| c.record.amount))
            - sum(&mut self.pays.iter().map(|p| p.v))
            - sum(&mut self.outputs.iter().map(|o| o.value))
    }

    /// Rule 4: the numbers of zeros, actions and entries. A plan that would have no action gets one zero, since
    /// value can enter the pool only with an action (C1).
    pub fn shape(&self, version: &Version) -> (usize, usize, usize) {
        let base = self.spends.len() + self.pays.len() + !version.folded as usize;
        let count = |zeros: usize| memo::count(base + zeros, !self.coins.is_empty());
        let most = 3 + version.folded as usize;
        let zeros = (0..most).find(|z| count(*z) >= self.pays.len() && base + z > 0).unwrap_or(most);
        (zeros, base + zeros, count(zeros))
    }

    /// The fee units of the plan with a checked memo.
    pub fn units(&self, version: &Version) -> u64 {
        let (_, actions, entries) = self.shape(version);
        let memo_len = version.memo_len(entries, self.text_len.max(memo::MIN_TEXT));
        fee_units(version.keys.kem, actions, memo_len, self.coins.len())
    }
}

/// G2 and rule 12: the last epoch for a plan made at `tip`.
pub fn host_emax(tip: u32, hold: u64, j: u64) -> u64 {
    ((tip as u64).saturating_sub(hold) / EPOCH + j).min(ELAST - 1)
}

impl Draft {
    fn new(network: u32, branch: &Branch, export: &Export, order: &Order, tip: u32) -> Draft {
        Draft {
            network,
            branch: branch.clone(),
            parties: vec![export.clone()],
            lock: 0,
            expiry: tip + memo::LIFE as u32,
            coins: order.coins.clone(),
            outputs: order.outputs.clone(),
            marked: UNMARKED,
            bundle: None,
        }
    }

    /// A plan on coins alone. What the outputs leave is the fee.
    pub fn transparent(network: u32, branch: &Branch, export: &Export, order: &Order, tip: u32) -> Draft {
        Draft::new(network, branch, export, order, tip)
    }

    /// A plan by the memo standard, for a host that takes `hold` for the hold in force.
    pub fn checked(
        network: u32,
        branch: &Branch,
        export: &Export,
        order: &Order,
        at: (u32, u64),
        z: [u8; 16],
    ) -> Checked<Draft> {
        let (version, coins) = (&branch.memo, Coins::new(&export.account, z));
        let (zeros, _, count) = order.shape(version);
        let text_len = order.text_len.max(memo::MIN_TEXT);
        let fee = order.units(version) * UNIT;
        let change = order.surplus() - fee as i128;
        need("12.short", change >= 0)?;
        let (change, index) = (change as u64, coins.index());
        let pk = export.account.keys(&index).pk;
        let (mut items, mut entries) = (vec![], vec![]);
        let mut add = |note, role: &dyn Fn(Word) -> Role| {
            let i = items.len();
            items.push(Item { party: 0, note, theta: coins.value("theta", i), role: role(coins.value("k", i)) });
        };
        for s in &order.spends {
            add(s.note, &|_| Role::Spend { index: s.index });
        }
        for (a, p) in order.pays.iter().enumerate() {
            let mut text = p.text.clone();
            text.resize(text_len, 0);
            let (entry, note) = payee_entry(network, &coins, version.keys, a as u32, &p.address, p.v, &text);
            add(note, &|k| Role::Paid { k, address: p.address.clone(), text: text.clone(), entry: a });
            entries.push(entry);
        }
        if !version.folded {
            add(Note { pk, v: change, rcm: coins.change_rcm(), psi: ZERO }, &|k| Role::Own { index, k });
        }
        for i in 0..zeros {
            add(Note { pk, v: 0, rcm: coins.value("zero", i), psi: ZERO }, &|k| Role::Own { index, k });
        }
        for i in entries.len()..count {
            let bytes = coins.filler(version.keys, i, text_len);
            entries.push(DraftEntry { piece: Piece::Filler(bytes.clone()), bytes, leaf: ZERO });
        }
        let w = if version.folded { fee + change } else { fee };
        let head = coins.head(version.number, if version.folded { w } else { change }, fee);
        let emax = host_emax(at.0, at.1, !version.folded as u64);
        let bundle = DraftBundle {
            items,
            memo: DraftMemo::Checked { head, entries },
            fee: FeeNote { pk, rcm: coins.fee_rcm(), w, feemax: fee, emax },
            fee_party: 0,
            fee_index: Some(index),
            k: coins.fee_k(),
        };
        Ok(Draft { bundle: Some(bundle), ..Draft::new(network, branch, export, order, at.0) })
    }

    /// A plan with an opaque memo and fresh randomness (G1, G2).
    pub fn opaque(
        network: u32,
        branch: &Branch,
        export: &Export,
        order: &Order,
        tip: u32,
        memo: &[u8],
        g: &mut Random,
    ) -> Checked<Draft> {
        let actions = order.spends.len() + order.pays.len() + 1;
        let fee = fee_units(branch.memo.keys.kem, actions, memo.len(), order.coins.len()) * UNIT;
        let change = order.surplus() - fee as i128;
        need("12.short", change >= 0)?;
        let index = change_index(&g.word());
        let pk = export.account.keys(&index).pk;
        let mut items = vec![];
        for s in &order.spends {
            items.push(Item { party: 0, note: s.note, theta: g.word(), role: Role::Spend { index: s.index } });
        }
        for p in &order.pays {
            let note = Note { pk: p.address.key(), v: p.v, rcm: g.word(), psi: ZERO };
            let role = Role::Paid { k: g.word(), address: p.address.clone(), text: vec![], entry: 0 };
            items.push(Item { party: 0, note, theta: g.word(), role });
        }
        let note = Note { pk, v: change as u64, rcm: g.word(), psi: ZERO };
        items.push(Item { party: 0, note, theta: g.word(), role: Role::Own { index, k: g.word() } });
        let bundle = DraftBundle {
            items,
            memo: DraftMemo::Opaque(memo.to_vec()),
            fee: FeeNote { pk, rcm: g.word(), w: fee, feemax: fee, emax: host_emax(tip, branch.memo.hold, 1) },
            fee_party: 0,
            fee_index: Some(index),
            k: g.word(),
        };
        Ok(Draft { bundle: Some(bundle), ..Draft::new(network, branch, export, order, tip) })
    }

    /// Computes the words, puts them in order and fixes the transaction.
    pub fn seal(mut self) -> Plan {
        let mut tx = Tx {
            format: self.branch.format,
            network: self.network,
            branch: self.branch.id,
            lock: self.lock,
            expiry: self.expiry,
            inputs: self.coins.iter().map(|c| Input { id: c.id, record: Some(c.record.clone()) }).collect(),
            outputs: self.outputs.clone(),
            bundle: None,
        };
        let mut witness = None;
        let mut places = vec![];
        if let Some(b) = &mut self.bundle {
            let parties = &self.parties;
            b.items.sort_by_cached_key(|y| byte_key(&open(y, &parties[y.party].account).0.rk()));
            let link = |kind, first, beta| Approved { kind, first, beta };
            let mut links = vec![vec![]; parties.len()];
            let mut acts = vec![];
            for y in &b.items {
                let (act, beta) = open(y, &parties[y.party].account);
                links[y.party].push(link(Kind13::Rk, act.opening().0, beta));
                acts.push(act);
            }
            let mut be = blind(&b.k);
            for c in self.coins.iter().filter(|c| c.listed.is_some_and(|l| l.0 == b.fee_party)) {
                be.push(&c.id);
            }
            let fee_au = notes::ak(&parties[b.fee_party].account.avk, &be.finish());
            links[b.fee_party].push(link(Kind13::Fcw, b.fee.terms(), be.finish()));
            let memo = match &b.memo {
                DraftMemo::Opaque(bytes) => bytes.clone(),
                DraftMemo::Checked { head, entries } => {
                    places = (0..entries.len()).collect();
                    places.sort_by_key(|i| &entries[*i].bytes);
                    head.iter().chain(places.iter().flat_map(|i| &entries[*i].bytes)).copied().collect()
                }
            };
            let signed =
                |y: &Item| if matches!(y.role, Role::Spend { .. }) { y.note.v as i128 } else { -(y.note.v as i128) };
            let vbal = (b.items.iter().map(signed).sum::<i128>() - b.fee.w as i128) as i64;
            let effects = Effects { vbal, rks: acts.iter().map(Act::rk).collect(), fcw: b.fee.fcw(&fee_au), memo };
            tx.bundle = Some(tx::Bundle { body: Body { effects, ..Default::default() }, stamp: None });
            let group = |(p, links): (&Export, Vec<Approved>)| Group {
                alg: p.alg,
                t: p.t,
                leaves: p.leaves.clone(),
                hv: notes::hv(&p.account.vr),
                links,
                signatures: vec![],
            };
            witness =
                Some(Witness { acts, fee_note: b.fee, fee_au, groups: parties.iter().zip(links).map(group).collect() });
        }
        Plan { draft: self, tx, witness, places }
    }
}

/// An entry with its leaf, and the payee's note.
pub fn payee_entry(
    network: u32,
    coins: &Coins,
    keys: KeySet,
    a: u32,
    address: &Address,
    v: u64,
    text: &[u8],
) -> (DraftEntry, Note) {
    let e = coins.entry(keys, a, address, v, text);
    let leaf = memo::leaf(&address.key(), v, &e.rcm, &address.fingerprint(network), text);
    let piece = Piece::Payee { a, address: address.encode(network), v, text: text.to_vec() };
    (DraftEntry { piece, bytes: e.bytes, leaf }, Note { pk: address.key(), v, rcm: e.rcm, psi: ZERO })
}

/// The witness of an action, and the `beta` under its approver.
fn open(y: &Item, account: &Account) -> (Act, Word) {
    match &y.role {
        Role::Spend { index } => {
            let keys = account.keys(index);
            (Act::Spend { note: y.note, ak: keys.ak, nk: keys.nk, theta: y.theta }, keys.beta)
        }
        Role::Own { k, .. } | Role::Paid { k, .. } => {
            let beta = blind(k).finish();
            (Act::Output { note: y.note, theta: y.theta, au: notes::ak(&account.avk, &beta) }, beta)
        }
    }
}

/// A sealed plan, which collects signatures.
#[derive(Clone)]
pub struct Plan {
    pub draft: Draft,
    pub tx: Tx,
    pub witness: Option<Witness>,
    /// The draft's entries in the memo's order.
    places: Vec<usize>,
}

impl Plan {
    /// The request to a device of `party`. With `open`, the words of other parties are opened.
    pub fn request(&self, party: usize, named: u32, replay: bool, open: bool) -> Approval {
        let (d, effects) = (&self.draft, self.tx.body().map(|b| &b.effects));
        let head = Head {
            format: self.tx.format,
            network: self.tx.network,
            branch: self.tx.branch,
            lock: d.lock,
            expiry: d.expiry,
            bundle: d.bundle.is_some() as u8,
            replay: replay as u8,
            unused: [0; 2],
            inputs: d.coins.len() as u32,
            outputs: d.outputs.len() as u32,
            actions: self.tx.actions() as u32,
            vbal: effects.map_or(0, |x| x.vbal),
            memo_len: effects.map_or(0, |x| x.memo.len() as u32),
            named,
            marked: d.marked,
        };
        let coin = |c: &CoinIn| {
            let j = c.listed.filter(|l| l.0 == party).map(|l| l.1);
            let (amount, owner) = (c.record.amount, c.record.owner());
            Coin { id: c.id, kind: OUTPUT, amount, owner, listed: j.is_some() as u8, j: j.unwrap_or(ZERO) }
        };
        let coins: Vec<Coin> = d.coins.iter().map(coin).collect();
        let mut approval = Approval { head, coins, outputs: d.outputs.clone(), ..Default::default() };
        if replay {
            approval.sorted = sorted(d.coins.iter().map(|c| c.id).collect());
            let mut below = ZERO;
            for c in approval.coins.iter().filter(|c| c.listed == 1) {
                approval.links.insert(0, (below, c.id));
                below = id_link(&below, &c.id);
            }
        }
        approval.bundle = d.bundle.as_ref().map(|b| self.bundle_request(b, party, open));
        approval
    }

    fn bundle_request(&self, b: &DraftBundle, party: usize, open: bool) -> Bundle {
        let w = self.witness.as_ref().unwrap();
        let (memo, tree) = match &b.memo {
            DraftMemo::Opaque(bytes) => (Memo::Opaque(bytes.clone()), None),
            DraftMemo::Checked { head, entries } => {
                let pieces = self.places.iter().map(|i| entries[*i].piece.clone()).collect();
                let leaves: Vec<Word> = self.places.iter().map(|i| entries[*i].leaf).collect();
                (Memo::Checked { head: head.clone(), pieces }, Some(Tree::new(&leaves)))
            }
        };
        let action = |(y, act): (&Item, &Act)| {
            let (theta, Note { pk, v, rcm, psi }) = (y.theta, y.note);
            let opening = match (&y.role, act) {
                _ if y.party != party && !open => Opening::Foreign,
                (_, Act::Spend { ak, .. }) if y.party != party => {
                    Opening::ForeignSpend { theta, cm: y.note.cm(), ak: *ak }
                }
                (_, Act::Output { au, .. }) if y.party != party => {
                    Opening::ForeignOutput { theta, rcm, pk, v, au: *au }
                }
                (Role::Spend { index }, _) => Opening::Spend { theta, index: *index, v, rcm, psi },
                (Role::Own { index, k }, _) => Opening::Own { theta, k: *k, index: *index, v, rcm },
                (Role::Paid { k, address, text, entry }, _) => {
                    let payee = match &tree {
                        None => Payee::Address(address.encode(self.tx.network)),
                        Some(tree) => {
                            let at = self.places.iter().position(|i| i == entry).unwrap();
                            let fp = address.fingerprint(self.tx.network);
                            Payee::Entry { pk, fp, text: text.clone(), position: at as u32, path: tree.path(at) }
                        }
                    };
                    Opening::Paid { theta, k: *k, v, rcm, payee }
                }
            };
            Action { rk: act.rk(), opening }
        };
        let f = &b.fee;
        let key = match b.fee_index {
            _ if b.fee_party != party && !open => FeeKey::Unopened,
            _ if b.fee_party != party => FeeKey::Foreign { pk: f.pk, au: w.fee_au },
            Some(index) => FeeKey::Own { index },
            None => FeeKey::Other { pk: f.pk },
        };
        let fee = Fee { fcw: f.fcw(&w.fee_au), key, rcm: f.rcm, w: f.w, feemax: f.feemax, emax: f.emax };
        Bundle { k: b.k, memo, actions: b.items.iter().zip(&w.acts).map(action).collect(), fee }
    }

    /// Takes the replies of a device that holds `seat` of `party` and has the key `coin_key` for coins.
    pub fn take(&mut self, party: usize, seat: u8, coin_key: &[u8], replies: Vec<Reply>) {
        for reply in replies {
            match reply {
                Reply::Signature(s) => {
                    if let Some(w) = &mut self.witness {
                        w.groups[party].signatures.push((seat, s));
                    }
                }
                Reply::Coin { id, signature } => {
                    for record in self.tx.inputs.iter_mut().filter(|i| i.id == id).filter_map(|i| i.record.as_mut()) {
                        let at = record.policy.digests.iter().position(|d| *d == key_digest(coin_key)).unwrap_or(0);
                        record.signers.push(Signer {
                            seat: at as u8,
                            key: coin_key.to_vec(),
                            signature: signature.clone(),
                        });
                    }
                }
                _ => {}
            }
        }
    }

    /// The message that `party` signs.
    pub fn message(&self, party: usize) -> Word {
        let avk = self.draft.parties[party].account.avk;
        let step = |c: Word, l: &Approved| {
            let au = notes::ak(&avk, &l.beta);
            let word = if l.kind == Kind13::Rk { notes::rk(&l.first, &au) } else { notes::fcw(&l.first, &au) };
            notes::chain_step(&c, l.kind, &word)
        };
        let c = self.witness.iter().flat_map(|w| &w.groups[party].links).fold(notes::chain_start(), step);
        notes::message(&self.tx.sighash(&self.tx.txid()), &c, &avk)
    }

    /// A proved version, at the given fee or else at the cap.
    pub fn prove(&self, net: &Net, fee: Option<u64>) -> Checked<Tx> {
        match &self.witness {
            None => Ok(self.tx.clone()),
            Some(w) => net.prove(&self.tx, w, fee.unwrap_or(w.fee_note.feemax)),
        }
    }
}

/// G3: an account of fresh keys, which signs in software.
pub struct Throwaway {
    seed: Word,
    pub export: Export,
}

impl Throwaway {
    pub fn new(scheme: &dyn Scheme, g: &mut Random) -> Throwaway {
        let (seed, uw, vr) = (g.word(), g.word(), g.word());
        let leaf = (scheme.public(&seed), uw);
        let account = Account::new(scheme.alg(), 1, &[notes::key_leaf(&leaf.0, &leaf.1)], &vr);
        let export = Export {
            suite: String::new(),
            alg: scheme.alg(),
            who: Who::Index(0),
            account,
            t: 1,
            leaves: vec![leaf],
            coin_key: vec![],
            policy: None,
        };
        Throwaway { seed, export }
    }

    pub fn sign(&self, scheme: &dyn Scheme, plan: &mut Plan, party: usize) {
        let signature = scheme.sign(&self.seed, &plan.message(party), &ZERO);
        plan.take(party, 0, &[], vec![Reply::Signature(signature)]);
    }
}
