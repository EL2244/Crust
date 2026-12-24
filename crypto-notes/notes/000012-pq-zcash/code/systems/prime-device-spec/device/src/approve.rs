//! The approval (V6 to V9, M0 to M5, and the annexes Joint, Undated and Keys), in one pass over the request.
use crate::account::*;
use crate::device::*;
use crate::memo::{self, Coins, Version, EPOCH};
use crate::prf::{blind, hash, prf, Hasher};
use crate::request::{id_link, Head, UNMARKED};
use crate::screen::*;
use prime_ledger::b2::B2;
use prime_ledger::check::{active, need, Checked};
use prime_ledger::coin::{record_message, Policy, OUTPUT};
use prime_ledger::notes::{self, FeeNote, Link as Approved, Note};
use prime_ledger::tx::stream;
use prime_ledger::word::{byte_key, Word, ELAST, MAX, ZERO};

/// The number of ids that the device can hold. Longer lists are replayed.
pub const HELD_IDS: usize = 128;
const ADDRESS_ROOM: usize = 1 + 1616 + CHECKSUM;
const TEXT_ROOM: usize = 1024;

/// A sum of PRF values over a multiset of ids, modulo 2^256.
#[derive(Default, PartialEq)]
struct SetSum([u128; 2]);

impl SetSum {
    fn add(&mut self, key: &Word, id: &Word) {
        let w = prf("set", key).word(id).finish();
        let (low, carry) = self.0[0].overflowing_add(w[0] as u128 | (w[1] as u128) << 64);
        self.0 = [low, self.0[1].wrapping_add(w[2] as u128 | (w[3] as u128) << 64).wrapping_add(carry as u128)];
    }
}

/// What M1 leaves for the later tests.
struct Checks {
    coins: Coins,
    record_key: Word,
    y: u64,
    feemax: u64,
    entries: usize,
    text_len: usize,
    root: Word,
    change_seen: bool,
}

#[derive(Default)]
struct Sums {
    listed: u128,
    foreign: u128,
    clear: u128,
    spent: u128,
    paid: u128,
    kept: u128,
    kept_count: u32,
    unopened: u32,
}

/// All that the device holds while it reads a request.
struct Pass<'a> {
    device: &'a Device,
    entered: &'a Entered,
    loaded: Loaded<'a>,
    version: Version,
    head: Head,
    r: Reader<'a>,
    panel: &'a mut dyn Panel,
    policy: Option<Policy>,
    sums: Sums,
    lines: u32,
    nameable: u32,
    name: Option<Name>,
    checks: Option<Checks>,
}

/// The ids, as far as the device keeps them.
struct Ids {
    first: Word,
    listed: u32,
    held: Vec<(Word, bool)>,
    chain: Word,
}

fn read_head(r: &mut Reader) -> Checked<Head> {
    Ok(Head {
        format: r.u32()?,
        network: r.u32()?,
        branch: r.u32()?,
        lock: r.u32()?,
        expiry: r.u32()?,
        bundle: r.flag()? as u8,
        replay: r.flag()? as u8,
        unused: r.array()?,
        inputs: r.u32()?,
        outputs: r.u32()?,
        actions: r.u32()?,
        vbal: r.u64()? as i64,
        memo_len: r.u32()?,
        named: r.u32()?,
        marked: r.u32()?,
    })
}

impl Device {
    pub fn approve(&self, entered: &Entered, link: &mut dyn Link, panel: &mut dyn Panel) -> Checked<()> {
        let mut r = Reader(link);
        let loaded = self.account_test(entered, &mut r)?;
        let head = read_head(&mut r)?;
        let branch = self.branch(head.branch, loaded.scheme.alg())?;
        need("V1.network", head.network == self.firmware.network)?;
        need("V6.format", head.format == branch.format)?;
        let idle = head.bundle == 0 && (head.actions, head.memo_len) != (0, 0);
        need("V6.unused", head.unused == [0; 2] && !idle)?;
        need("V6.vbal", head.vbal.unsigned_abs() <= MAX)?;
        need("V6.vbal-action", head.vbal == 0 || head.actions > 0)?;
        need("V6.expiry", head.expiry > 0 || head.bundle == 1 || entered.undated)?;
        panel.show(self.heading(Request::Approve, head.branch, &loaded));
        let policy = (head.inputs > 0 || entered.mark_change).then(|| self.policy(&loaded));
        let pass = Pass {
            device: self,
            entered,
            loaded,
            version: branch.memo,
            head,
            r,
            panel,
            policy,
            sums: Sums::default(),
            lines: 0,
            nameable: 0,
            name: None,
            checks: None,
        };
        pass.run()
    }
}

impl Pass<'_> {
    fn run(mut self) -> Checked<()> {
        let bundle = self.head.bundle == 1;
        let checked = bundle && self.loaded.suite.profile == Profile::Checked;
        need("M0.joint", !(checked && self.entered.joint))?;
        let mut memo = stream::memo(self.head.memo_len as usize);
        let k = if bundle { self.r.word()? } else { ZERO };
        if checked {
            self.memo_head(&mut memo, &k)?;
        }
        let mut be = blind(&k);
        let (ids_digest, spent_digest, ids) = self.inputs(&mut be)?;
        let outputs = self.outputs(&ids.first)?;
        let mut chain = notes::chain_start();
        let mut fee = None;
        let commitment = if bundle {
            if checked {
                self.entries(&mut memo)?;
            } else {
                self.unread(&mut memo, self.head.memo_len as usize)?;
            }
            let rks = self.actions(&mut chain)?;
            let fcw = self.fee(&be, &mut chain, &mut fee)?;
            need("V6.holds-fcw", ids.listed == 0 || fee.is_some_and(|f: (FeeNote, bool)| f.1))?;
            stream::bundle(&rks, self.head.vbal, &fcw, &memo.finish())
        } else {
            stream::no_bundle()
        };
        self.r.end()?;
        need("V6.nothing", self.nameable > 0)?;
        need("V8.name", self.name.is_some() || self.entered.name_all)?;
        let h = &self.head;
        let tx = stream::txid([h.format, h.network, h.branch, h.lock, h.expiry], &ids_digest, &outputs, &commitment);
        let m = stream::sighash(&tx, &spent_digest);
        let message = notes::message(&m, &chain, &self.loaded.account.avk);
        self.summary(fee, &tx, &message);
        need("V4.consent", self.panel.consent())?;
        let signature = self.device.sign(&self.loaded, &message)?;
        self.r.0.send(Reply::Signature(signature));
        self.sign_coins(&ids, &m)
    }

    /// M1, and the tests of M2 on what has arrived.
    fn memo_head(&mut self, memo: &mut B2, k: &Word) -> Checked<()> {
        let head: [u8; memo::HEAD] = self.r.array()?;
        let entries = memo::count(self.head.actions as usize, self.head.inputs > 0);
        need("M1.version", head[0] == self.version.number)?;
        let text_len = self.version.text_len(self.head.memo_len as usize, entries).ok_or(MALFORMED)?;
        need("M1.text", (memo::MIN_TEXT..=memo::MAX_TEXT).contains(&text_len))?;
        need("M1.entries", entries <= memo::MAX_ENTRIES)?;
        let coins = Coins::new(&self.loaded.account, head[1..17].try_into().unwrap());
        need("M1.mark", head[17..20] == coins.mark())?;
        let (y, feemax) = coins.record(&head);
        need("M1.record", y <= MAX && feemax <= MAX)?;
        need("M2.k", *k == coins.fee_k())?;
        need("M2.expiry", self.head.expiry > 0)?;
        memo.piece(&head);
        let record_key = self.loaded.account.keys(&coins.index()).pk;
        self.checks = Some(Checks { coins, record_key, y, feemax, entries, text_len, root: ZERO, change_seen: false });
        Ok(())
    }

    /// V8: the name of a spent note (kind 1) or a listed coin (kind 0).
    fn nameable(&mut self, kind: u64, w: &Word) {
        let name = if self.loaded.single() {
            Name::Short(self.device.short(kind, w))
        } else {
            Name::Full(hash("full name").int(kind).word(w).finish())
        };
        if self.entered.name_all {
            self.panel.show(Shown::Name(name));
        } else if self.nameable == self.head.named {
            self.name = Some(name);
        }
        self.nameable += 1;
    }

    fn own_owner(&self, j: &Word) -> Word {
        self.loaded.account.owner(self.policy.as_ref().unwrap(), j)
    }

    fn inputs(&mut self, be: &mut Hasher) -> Checked<(Word, Word, Ids)> {
        let (n, replay, bundle) = (self.head.inputs as usize, self.head.replay == 1, self.head.bundle == 1);
        if !replay && n > HELD_IDS {
            return Err(MALFORMED);
        }
        let (mut digest, mut spent) = (stream::ids(n), stream::spent(n));
        let mut ids = Ids { first: ZERO, listed: 0, held: vec![], chain: ZERO };
        let (key, mut sum) = (self.device.set_key(), SetSum::default());
        for i in 0..n {
            let (id, kind, amount, owner) = (self.r.word()?, self.r.byte()?, self.r.u64()?, self.r.word()?);
            let listed = self.r.flag()?;
            need("V6.coinbase", kind == OUTPUT)?;
            need("V6.amount", amount <= MAX)?;
            if listed {
                let j = self.r.word()?;
                need("V6.single", self.loaded.single() || self.loaded.suite.keys)?;
                need("Keys.no-bundle", self.loaded.coin_digests.is_empty() || !bundle)?;
                need("V7.own", owner == self.own_owner(&j))?;
                be.push(&id);
                ids.listed += 1;
                self.sums.listed += amount as u128;
                self.nameable(0, &id);
            } else {
                need("V6.all-listed", bundle)?;
                need("M2.listed", self.checks.is_none())?;
                self.sums.foreign += amount as u128;
            }
            if i == 0 {
                ids.first = id;
            }
            if !replay {
                need("V6.repeat", ids.held.iter().all(|x| x.0 != id))?;
                ids.held.push((id, listed));
            } else {
                sum.add(&key, &id);
                if listed {
                    ids.chain = id_link(&ids.chain, &id);
                }
            }
            digest.word(&id);
            spent.int(kind as u64).int(amount).word(&owner);
        }
        if replay {
            let (mut again, mut last) = (SetSum::default(), None);
            for _ in 0..n {
                let id = self.r.word()?;
                need("V6.repeat", last < Some(byte_key(&id)))?;
                last = Some(byte_key(&id));
                again.add(&key, &id);
            }
            need("V6.same-ids", again == sum)?;
        }
        Ok((digest.finish(), spent.finish(), ids))
    }

    fn line(&mut self, value: u64, kind: Kind, fp: Word, text: Option<Vec<u8>>, marked: bool) {
        self.lines += 1;
        self.panel.show(Shown::Line(Line { number: self.lines, value, kind, fp, text, marked }));
    }

    fn outputs(&mut self, first_id: &Word) -> Checked<Word> {
        let mut digest = stream::outputs(self.head.outputs as usize);
        need("V6.fit", self.head.marked < self.head.outputs || self.head.marked == UNMARKED)?;
        need("V7.mark-asked", self.entered.mark_change == (self.head.marked < self.head.outputs))?;
        for i in 0..self.head.outputs {
            let (owner, value) = (self.r.word()?, self.r.u64()?);
            need("V6.amount", value <= MAX)?;
            let marked = i == self.head.marked;
            if marked {
                need("V7.marked-value", value as u128 <= self.sums.listed)?;
                let holds_coins = self.policy.is_some() && (self.loaded.single() || self.loaded.suite.keys);
                need("V7.marked-own", holds_coins && owner == self.own_owner(&marked_index(first_id)))?;
            }
            self.line(value, Kind::Coin, Address::coin(&owner).fingerprint(self.device.firmware.network), None, marked);
            self.sums.clear += value as u128;
            digest.word(&owner).int(value);
        }
        Ok(digest.finish())
    }

    fn unread(&mut self, memo: &mut B2, mut len: usize) -> Checked<()> {
        let mut buffer = [0; 64];
        while len > 0 {
            let piece = &mut buffer[..len.min(64)];
            self.r.0.read(piece).then_some(()).ok_or(MALFORMED)?;
            memo.piece(piece);
            len -= piece.len();
        }
        Ok(())
    }

    /// M3.
    fn entries(&mut self, memo: &mut B2) -> Checked<()> {
        let (entries, text_len) = self.checks.as_ref().map(|c| (c.entries, c.text_len)).unwrap();
        let (network, keys) = (self.device.firmware.network, self.version.keys);
        let mut root = memo::Root::default();
        for _ in 0..entries {
            if !self.r.flag()? {
                self.unread(memo, self.version.entry_len(text_len))?;
                root.push(ZERO);
                continue;
            }
            let (a, address, v) = (self.r.u32()?, self.r.blob(ADDRESS_ROOM)?, self.r.u64()?);
            let text = self.r.blob(TEXT_ROOM)?;
            let address = Address::decode(&address, network)?;
            let Kind::Note(kem) = address.kind else { return Err(MALFORMED) };
            need("M1.kem", kem == keys.kem)?;
            need("M3.text", text.len() == text_len)?;
            let entry = self.checks.as_ref().unwrap().coins.entry(KeySet { kem, ..keys }, a, &address, v, &text);
            memo.piece(&entry.bytes);
            root.push(memo::leaf(&address.key(), v, &entry.rcm, &address.fingerprint(network), &text));
        }
        self.checks.as_mut().unwrap().root = root.finish();
        Ok(())
    }

    /// The approver of an output.
    fn au(&self, be: &Hasher) -> Word {
        notes::ak(&self.loaded.account.avk, &be.finish())
    }

    fn keep(&mut self, v: u64) {
        self.sums.kept += v as u128;
        self.sums.kept_count += 1;
    }

    /// M4, for a note at the record's key.
    fn at_record_key(&mut self, note: &Note) -> Checked<()> {
        let c = self.checks.as_mut().unwrap();
        if note.v > 0 {
            need("M4.folded", !self.version.folded)?;
            need("M4.value", note.v == c.y)?;
            need("M4.rcm", note.rcm == c.coins.change_rcm())?;
            need("M4.once", !c.change_seen)?;
            c.change_seen = true;
        }
        self.keep(note.v);
        Ok(())
    }

    fn own_output(&mut self, note: &Note, index: &Word) -> Checked<()> {
        need("V7.range", in_change_range(index))?;
        match &self.checks {
            Some(c) if c.record_key == note.pk => self.at_record_key(note),
            checks => {
                need("M4.key", checks.is_none())?;
                self.keep(note.v);
                Ok(())
            }
        }
    }

    /// Reads what ties a paid output to its line, shows the line, and returns the output's key.
    fn paid_output(&mut self, v: u64, rcm: &Word) -> Checked<Word> {
        let Some(c) = &self.checks else {
            let address = Address::decode(&self.r.blob(ADDRESS_ROOM)?, self.device.firmware.network)?;
            need("V8.kind", address.kind != Kind::Coin)?;
            self.line(v, address.kind, address.fingerprint(self.device.firmware.network), None, false);
            self.sums.paid += v as u128;
            return Ok(address.key());
        };
        let (root, depth, record_key) = (c.root, memo::depth(c.entries), c.record_key);
        let [pk, fp] = self.r.words()?;
        let (text, position) = (self.r.blob(TEXT_ROOM)?, self.r.u32()?);
        let mut x = memo::leaf(&pk, v, rcm, &fp, &text);
        need("M5.nonzero", x != ZERO)?;
        for level in 0..depth {
            x = memo::climb(&x, &self.r.word()?, position >> level & 1 == 1);
        }
        if pk == record_key && active("V9.record-key") {
            self.at_record_key(&Note { pk, v, rcm: *rcm, psi: ZERO })?;
            return Ok(pk);
        }
        need("V6.fit", position >> depth == 0)?;
        need("M5.path", x == root)?;
        self.line(v, Kind::Note(self.version.keys.kem), fp, Some(text), false);
        self.sums.paid += v as u128;
        Ok(pk)
    }

    fn value(&mut self) -> Checked<u64> {
        let v = self.r.u64()?;
        need("V6.value", v <= MAX)?;
        Ok(v)
    }

    fn actions(&mut self, chain: &mut Word) -> Checked<Word> {
        let mut digest = stream::rks(self.head.actions as usize);
        let mut last = None;
        for _ in 0..self.head.actions {
            let (rk, role) = (self.r.word()?, self.r.byte()?);
            need("V6.order", last < Some(byte_key(&rk)))?;
            last = Some(byte_key(&rk));
            need("V6.whole", role < 3 || self.entered.joint)?;
            let computed = match role {
                0 => {
                    let [theta, index, rcm, psi] = self.r.words()?;
                    let keys = self.loaded.account.keys(&index);
                    let note = Note { pk: keys.pk, v: self.value()?, rcm, psi };
                    self.sums.spent += note.v as u128;
                    self.nameable(1, &note.cm());
                    notes::rk(&note.spend_alpha(&theta), &keys.ak)
                }
                1 => {
                    let [theta, k, rcm, index] = self.r.words()?;
                    let note = Note { pk: self.loaded.account.keys(&index).pk, v: self.value()?, rcm, psi: ZERO };
                    self.own_output(&note, &index)?;
                    notes::rk(&note.output_alpha(&theta), &self.au(&blind(&k)))
                }
                2 => {
                    let [theta, k, rcm] = self.r.words()?;
                    let v = self.value()?;
                    let note = Note { pk: self.paid_output(v, &rcm)?, v, rcm, psi: ZERO };
                    notes::rk(&note.output_alpha(&theta), &self.au(&blind(&k)))
                }
                3 => {
                    self.sums.unopened += 1;
                    rk
                }
                4 => {
                    let [theta, rcm, pk, au] = self.r.words()?;
                    let note = Note { pk, v: self.value()?, rcm, psi: ZERO };
                    self.panel.show(Shown::Opened { what: "output", value: Some(note.v), word: pk });
                    notes::rk(&note.output_alpha(&theta), &au)
                }
                5 => {
                    let [theta, cm, ak] = self.r.words()?;
                    self.panel.show(Shown::Opened { what: "spend", value: None, word: cm });
                    notes::rk(&prime_rows::gadgets::hx("sp", &[&theta, &cm]), &ak)
                }
                _ => return Err(MALFORMED),
            };
            need("V6.rk", computed == rk)?;
            if role < 3 {
                *chain = notes::chain_step(chain, Approved::Rk, &rk);
            }
            digest.word(&rk);
        }
        Ok(digest.finish())
    }

    /// Leaves in `fee` the fee note, if opened, and whether this account approves it.
    fn fee(&mut self, be: &Hasher, chain: &mut Word, fee: &mut Option<(FeeNote, bool)>) -> Checked<Word> {
        let (fcw, role) = (self.r.word()?, self.r.byte()?);
        need("V6.whole", role < 2 || self.entered.joint)?;
        let (pk, au) = match role {
            0 => {
                let index = self.r.word()?;
                need("V7.range", in_change_range(&index))?;
                (self.loaded.account.keys(&index).pk, self.au(be))
            }
            1 => (self.r.word()?, self.au(be)),
            2 => (self.r.word()?, self.r.word()?),
            3 => {
                need("Joint.undated", self.entered.undated)?;
                self.sums.unopened += 1;
                return Ok(fcw);
            }
            _ => return Err(MALFORMED),
        };
        let note = FeeNote { pk, rcm: self.r.word()?, w: self.value()?, feemax: self.r.u64()?, emax: self.r.u64()? };
        let own = role == 0 || self.checks.as_ref().is_some_and(|c| c.record_key == pk);
        need("V6.feemax", note.feemax <= note.w)?;
        need("V6.fee-change", own || role == 2 || note.feemax == note.w)?;
        let undated = self.entered.undated && self.checks.is_none() && note.emax == ELAST;
        need("V6.emax", note.emax < ELAST || undated)?;
        if let Some(c) = &self.checks {
            need("M2.key", pk == c.record_key)?;
            need("M2.rcm", note.rcm == c.coins.fee_rcm())?;
            need("M2.feemax", note.feemax == c.feemax)?;
            need("M2.w", note.w == if self.version.folded { c.y } else { note.feemax })?;
            need("M2.emax", note.emax == self.version.emax(self.head.expiry))?;
        }
        need("V6.fcw", note.fcw(&au) == fcw)?;
        if role == 2 {
            self.panel.show(Shown::Opened { what: "fee cap", value: Some(note.feemax), word: pk });
        } else {
            *chain = notes::chain_step(chain, Approved::Fcw, &fcw);
            if own && note.w > note.feemax {
                self.keep(note.w - note.feemax);
            } else {
                self.sums.paid += note.w.saturating_sub(note.feemax) as u128;
            }
        }
        *fee = Some((note, role < 2));
        Ok(fcw)
    }

    /// The part of V8 that follows the lines.
    fn summary(&mut self, fee: Option<(FeeNote, bool)>, tx: &Word, message: &Word) {
        let s = &self.sums;
        let [listed, foreign, clear, spent, paid, kept] =
            [s.listed, s.foreign, s.clear, s.spent, s.paid, s.kept].map(|x| x as i128);
        self.panel.show(Shown::Coins { listed: s.listed, foreign: s.foreign });
        if self.loaded.suite.profile == Profile::Opaque {
            self.panel.show(Shown::Kept { sum: s.kept, count: s.kept_count });
        }
        if self.entered.joint {
            let feemax = fee.filter(|f| f.1).map(|f| f.0.feemax);
            let holds = feemax.is_some() || self.head.bundle == 0;
            let rest = spent + listed - kept - paid - if holds { feemax.unwrap_or(0) as i128 + clear } else { 0 };
            let (unopened, spent, kept) = (s.unopened, s.spent + s.listed, s.kept);
            self.panel.show(Shown::Joint { unopened, spent, kept, feemax, rest, message: *message });
        } else {
            self.panel.show(Shown::Fee(spent + listed + foreign - kept - paid - clear));
        }
        let by_epoch = fee.filter(|f| f.0.emax < ELAST).map(|f| ((f.0.emax + 2) * EPOCH - 1) as u32);
        let by_expiry = Some(self.head.expiry).filter(|e| *e > 0);
        self.panel.show(Shown::Last([by_epoch, by_expiry].into_iter().flatten().min()));
        if self.loaded.suite.keys {
            self.panel.show(Shown::Lock(self.head.lock));
        }
        self.panel.show(Shown::Txid(*tx));
        if let Some(name) = self.name {
            self.panel.show(Shown::Name(name));
        }
    }

    fn sign_coins(&mut self, ids: &Ids, m: &Word) -> Checked<()> {
        if ids.listed == 0 {
            return Ok(());
        }
        let sign = self.device.coin_signer(&self.loaded);
        for (id, _) in ids.held.iter().filter(|x| x.1) {
            self.r.0.send(Reply::Coin { id: *id, signature: sign(&record_message(m, id))? });
        }
        let mut top = ids.chain;
        for _ in 0..ids.listed * self.head.replay as u32 {
            let [below, id] = self.r.words()?;
            need("V6.link", id_link(&below, &id) == top)?;
            top = below;
            self.r.0.send(Reply::Coin { id, signature: sign(&record_message(m, &id))? });
        }
        Ok(())
    }
}
