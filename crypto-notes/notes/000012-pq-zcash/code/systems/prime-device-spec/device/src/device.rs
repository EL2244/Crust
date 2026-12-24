//! The device: a seed, a firmware and four requests (V1 to V5). The approval is in [`crate::approve`].
use crate::account::*;
use crate::memo::Version;
use crate::prf::{hash, prf, Hasher};
use crate::scheme::Scheme;
use crate::screen::*;
use fips205::slh_dsa_sha2_128f as slh;
use fips205::traits::{KeyGen, SerDes, Signer};
use prime_ledger::check::{active, need, Checked, Refusal};
use prime_ledger::coin::{key_digest, Policy};
use prime_ledger::notes::key_leaf;
use prime_ledger::word::{distinct, from_bytes, to_bytes, Word, ZERO};
use std::cell::Cell;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Checked,
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Suite {
    pub name: String,
    pub profile: Profile,
    /// A suite of the annex Keys.
    pub keys: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Branch {
    pub id: u32,
    pub format: u32,
    pub memo: Version,
    pub schemes: Vec<u8>,
}

#[derive(Clone)]
pub struct Firmware {
    pub version: u32,
    pub network: u32,
    pub suites: Vec<Suite>,
    pub schemes: Vec<Arc<dyn Scheme>>,
    pub branches: Vec<Branch>,
}

impl Firmware {
    /// The digest of a scheme's key and signatures on fixed test inputs.
    pub fn vector(scheme: &dyn Scheme) -> Word {
        let seed = hash("vector").finish();
        let signed = |h: Hasher, i: u64| h.bytes(&scheme.sign(&seed, &[i; 4], &hash("vector").int(i).finish()));
        (0..4).fold(hash("vector").word(&scheme.public(&seed)), signed).finish()
    }

    /// V1: what those who write an update must keep. The last test runs the vectors of each scheme.
    pub fn admits(&self, new: &Firmware) -> Checked<()> {
        need("V1.update-network", new.network == self.network)?;
        need("V1.update-suites", new.suites.starts_with(&self.suites))?;
        need("V1.update-names", distinct(new.suites.iter().map(|s| &s.name)))?;
        need("V1.update-numbers", distinct(new.schemes.iter().map(|s| s.alg())))?;
        need("V1.update-branches", new.branches.starts_with(&self.branches))?;
        let same_rules = |a: &Branch, b: &Branch| a.memo.number != b.memo.number || a.memo == b.memo;
        need("V1.update-memo", new.branches.iter().all(|a| new.branches.iter().all(|b| same_rules(a, b))))?;
        for (i, old) in self.schemes.iter().enumerate() {
            need("V1.update-schemes", new.schemes.get(i).is_some_and(|s| s.alg() == old.alg()))?;
            let kept = new.schemes.get(i).is_none_or(|s| Firmware::vector(&**s) == Firmware::vector(&**old));
            need("V1.update-bytes", kept)?;
        }
        Ok(())
    }
}

/// The cable to the host.
pub trait Link {
    /// Fills `buf`, or fails if the request ends first.
    fn read(&mut self, buf: &mut [u8]) -> bool;
    /// Whether the request has ended.
    fn ended(&mut self) -> bool;
    fn send(&mut self, reply: Reply);
}

/// All that leaves the device.
#[derive(Clone, Debug, PartialEq)]
pub enum Reply {
    Export(Export),
    /// Annex Founding: a key leaf and a part, and under the annex Keys the digest of a key for coins.
    Seat(Seat),
    Signature(Vec<u8>),
    Coin {
        id: Word,
        signature: Vec<u8>,
    },
}

pub(crate) const MALFORMED: Refusal = Refusal("malformed");

pub(crate) struct Reader<'a>(pub &'a mut dyn Link);

impl Reader<'_> {
    pub fn array<const N: usize>(&mut self) -> Checked<[u8; N]> {
        let mut b = [0; N];
        self.0.read(&mut b).then_some(b).ok_or(MALFORMED)
    }

    pub fn byte(&mut self) -> Checked<u8> {
        Ok(self.array::<1>()?[0])
    }

    pub fn flag(&mut self) -> Checked<bool> {
        let b = self.byte()?;
        need("V6.fit", b <= 1)?;
        Ok(b != 0)
    }

    pub fn u32(&mut self) -> Checked<u32> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub fn u64(&mut self) -> Checked<u64> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub fn word(&mut self) -> Checked<Word> {
        Ok(from_bytes(&self.array()?))
    }

    pub fn words<const N: usize>(&mut self) -> Checked<[Word; N]> {
        let mut out = [ZERO; N];
        for w in &mut out {
            *w = self.word()?;
        }
        Ok(out)
    }

    /// A string that fits the device's buffer of `room` bytes.
    pub fn blob(&mut self, room: usize) -> Checked<Vec<u8>> {
        let len = u16::from_le_bytes(self.array()?) as usize;
        let mut b = vec![0; len.min(room)];
        (len <= room && self.0.read(&mut b)).then_some(b).ok_or(MALFORMED)
    }

    pub fn end(&mut self) -> Checked<()> {
        need("V6.trailing", self.0.ended())
    }
}

/// The result of the account test.
pub(crate) struct Loaded<'a> {
    pub suite: &'a Suite,
    pub scheme: &'a dyn Scheme,
    pub who: Who,
    pub account: Account,
    pub t: u8,
    pub leaves: Vec<(Word, Word)>,
    pub seat: u8,
    /// Digests of the members' keys for coins, under the annex Keys.
    pub coin_digests: Vec<Word>,
}

impl Loaded<'_> {
    pub fn single(&self) -> bool {
        matches!(self.who, Who::Index(_))
    }
}

pub struct Device {
    seed: Word,
    pub firmware: Firmware,
    /// The hardware generator.
    noise: Box<dyn Fn() -> Word>,
    /// Test hooks: a glitch that spoils the next signature of the shielded signer, and one for the next on a coin.
    pub glitch: Cell<Option<Arc<dyn Scheme>>>,
    pub coin_glitch: Cell<bool>,
}

/// The randomness that SLH-DSA draws.
struct Fixed([u8; 16]);

impl rand_core::RngCore for Fixed {
    fn next_u32(&mut self) -> u32 {
        unreachable!()
    }
    fn next_u64(&mut self) -> u64 {
        unreachable!()
    }
    fn fill_bytes(&mut self, out: &mut [u8]) {
        out.copy_from_slice(&self.0)
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), rand_core::Error> {
        self.fill_bytes(out);
        Ok(())
    }
}

impl rand_core::CryptoRng for Fixed {}

/// A field of a copy as a word. Once its length is tested this is the field itself.
fn field(b: &[u8]) -> Word {
    let mut w = [0; 32];
    let n = b.len().min(32);
    w[..n].copy_from_slice(&b[..n]);
    from_bytes(&w)
}

impl Device {
    /// Setup: makes the seed, and returns it once for the owner's backup.
    pub fn setup(firmware: Firmware, noise: Box<dyn Fn() -> Word>) -> (Device, [u8; 32]) {
        let backup = to_bytes(&noise());
        (Device::restore(firmware, &backup, noise), backup)
    }

    pub fn restore(firmware: Firmware, backup: &[u8; 32], noise: Box<dyn Fn() -> Word>) -> Device {
        Device { seed: from_bytes(backup), firmware, noise, glitch: Cell::new(None), coin_glitch: Cell::new(false) }
    }

    pub fn update(&mut self, new: Firmware) -> Checked<()> {
        self.firmware.admits(&new)?;
        self.firmware = new;
        Ok(())
    }

    /// V2: the derivation for one use.
    fn derive(&self, usage: &str, suite: &Suite, alg: u8, who: &Who) -> Hasher {
        let tag = format!("{usage} by {}", if matches!(who, Who::Index(_)) { "index" } else { "label" });
        let h = prf(&tag, &self.seed).int(self.firmware.network as u64).int(alg as u64).bytes(suite.name.as_bytes());
        match who {
            Who::Index(i) => h.int(*i as u64),
            Who::Label(label) => h.word(label),
        }
    }

    fn key_leaf(&self, suite: &Suite, scheme: &dyn Scheme, who: &Who) -> (Word, Word) {
        let get = |usage| self.derive(usage, suite, scheme.alg(), who).finish();
        (scheme.public(&get("signing seed")), get("upgrade word"))
    }

    fn coin_keys(&self, suite: &Suite, alg: u8, who: &Who) -> (slh::PublicKey, slh::PrivateKey) {
        let seeds: [u8; 48] = self.derive("coin key", suite, alg, who).array();
        let part = |i: usize| -> &[u8; 16] { seeds[16 * i..16 * i + 16].try_into().unwrap() };
        slh::KG::keygen_with_seeds(part(0), part(1), part(2))
    }

    fn coin_public(&self, suite: &Suite, alg: u8, who: &Who) -> Vec<u8> {
        self.coin_keys(suite, alg, who).0.into_bytes().to_vec()
    }

    /// The policy of the account's coins: one key for a single account, and one for each member under the annex Keys.
    pub(crate) fn policy(&self, l: &Loaded) -> Policy {
        if l.coin_digests.is_empty() {
            coin_policy(1, vec![key_digest(&self.coin_public(l.suite, l.scheme.alg(), &l.who))])
        } else {
            coin_policy(l.t, l.coin_digests.clone())
        }
    }

    fn hedge(&self, key: &[u8], m: &Word) -> Hasher {
        prf("hedge", &self.seed).bytes(key).word(m).word(&(self.noise)())
    }

    /// Signs twice, and gives nothing if the results differ.
    pub(crate) fn sign(&self, l: &Loaded, m: &Word) -> Checked<Vec<u8>> {
        let seed = self.derive("signing seed", l.suite, l.scheme.alg(), &l.who).finish();
        let key = to_bytes(&l.leaves[l.seat as usize].0);
        let hedge = if active("V2.no-randomness") { ZERO } else { self.hedge(&key, m).finish() };
        let glitch = self.glitch.take();
        let first = glitch.as_deref().unwrap_or(l.scheme).sign(&seed, m, &hedge);
        need("V4.fault", !first.is_empty() && first == l.scheme.sign(&seed, m, &hedge))?;
        Ok(first)
    }

    /// The signer for coins, which also signs twice.
    pub(crate) fn coin_signer(&self, l: &Loaded) -> impl Fn(&Word) -> Checked<Vec<u8>> + '_ {
        let (public, secret) = self.coin_keys(l.suite, l.scheme.alg(), &l.who);
        let public = public.into_bytes();
        move |m| {
            let noise = self.hedge(&public, m).array();
            let sign = || secret.try_sign_with_rng(&mut Fixed(noise), &to_bytes(m), &[], true).unwrap();
            let mut first = sign();
            first[0] ^= self.coin_glitch.take() as u8;
            need("V4.fault", first == sign())?;
            Ok(first.to_vec())
        }
    }

    /// V4: the short name of a word.
    pub(crate) fn short(&self, kind: u64, w: &Word) -> u64 {
        prf("name", &prf("name key", &self.seed).finish()).int(kind).word(w).finish()[0]
    }

    /// A key for sums over sets of ids, which never leaves the device.
    pub(crate) fn set_key(&self) -> Word {
        prf("set key", &self.seed).finish()
    }

    fn entered(&self, e: &Entered) -> Checked<(&Suite, &dyn Scheme)> {
        let suite = self.firmware.suites.get(e.suite).ok_or(Refusal("V1.suite"))?;
        let scheme = self.firmware.schemes.get(e.scheme).ok_or(Refusal("V1.scheme"))?;
        need("Keys.annex", !suite.keys || e.keys)?;
        Ok((suite, &**scheme))
    }

    /// V3: the account test.
    pub(crate) fn account_test(&self, e: &Entered, r: &mut Reader) -> Checked<Loaded<'_>> {
        let (suite, scheme) = self.entered(e)?;
        let alg = scheme.alg();
        if !e.shared {
            need("V3.index", e.index < 8)?;
            let who = Who::Index(e.index);
            let leaf = self.key_leaf(suite, scheme, &who);
            let vr = self.derive("viewing root", suite, alg, &who).finish();
            let account = Account::new(alg, 1, &[key_leaf(&leaf.0, &leaf.1)], &vr);
            return Ok(Loaded { suite, scheme, who, account, t: 1, leaves: vec![leaf], seat: 0, coin_digests: vec![] });
        }
        let (label, t, n) = (r.word()?, r.byte()?, r.byte()?);
        need("V3.threshold", 1 <= t && t <= n)?;
        if n > 16 {
            return Err(Refusal("V3.seats"));
        }
        let mut seats = vec![];
        for i in 0..n {
            let s = Seat { number: r.byte()?, key: r.blob(64)?, uw: r.blob(64)?, part: r.blob(64)?, coin: r.blob(64)? };
            need("V3.gaps", s.number == i)?;
            let lengths = [&s.key, &s.uw, &s.part].iter().all(|f| f.len() == 32);
            need("V3.lengths", lengths && s.coin.len() == if suite.keys { 32 } else { 0 })?;
            seats.push(s);
        }
        need("V3.distinct-keys", distinct(seats.iter().map(|s| &s.key)))?;
        need("V3.distinct-words", distinct(seats.iter().map(|s| &s.uw)))?;
        let who = Who::Label(label);
        let own = self.seat(suite, scheme, &label);
        let at = seats.iter().position(|s| s.key == own.key && s.uw == own.uw);
        need("V3.own-leaf", at.is_some())?;
        let at = at.unwrap_or(0);
        need("V3.own-part", seats.get(at).is_some_and(|s| s.part == own.part))?;
        need("Keys.own-key", seats.get(at).is_some_and(|s| s.coin == own.coin))?;
        let mut leaves = vec![(ZERO, ZERO); n as usize];
        let mut hashed = vec![ZERO; 16];
        for (i, s) in seats.iter().enumerate() {
            leaves[i] = (field(&s.key), field(&s.uw));
            hashed[s.number as usize % 16] = key_leaf(&leaves[i].0, &leaves[i].1);
        }
        let coin_digests = seats.iter().filter(|_| suite.keys).map(|s| field(&s.coin)).collect();
        let vr = Copy { label, t, seats }.viewing_root(self.firmware.network, &suite.name, alg);
        let account = Account::new(alg, t, &hashed, &vr);
        Ok(Loaded { suite, scheme, who, account, t, leaves, seat: at as u8, coin_digests })
    }

    /// The device's key leaf and part under a label.
    fn seat(&self, suite: &Suite, scheme: &dyn Scheme, label: &Word) -> Seat {
        let who = Who::Label(*label);
        let (key, uw) = self.key_leaf(suite, scheme, &who);
        let part = self.derive("part", suite, scheme.alg(), &who).finish();
        let coin = suite.keys.then(|| key_digest(&self.coin_public(suite, scheme.alg(), &who)));
        let bytes = |w: Word| to_bytes(&w).to_vec();
        Seat { number: 0, key: bytes(key), uw: bytes(uw), part: bytes(part), coin: coin.map_or(vec![], bytes) }
    }

    /// The branch that a request names, which must admit the account's scheme.
    pub(crate) fn branch(&self, id: u32, alg: u8) -> Checked<&Branch> {
        let known = self.firmware.branches.iter().find(|b| b.id == id);
        need("V6.branch", known.is_some())?;
        let branch = known.unwrap_or(&self.firmware.branches[0]);
        need("V1.admitted", branch.schemes.contains(&alg))?;
        Ok(branch)
    }

    pub(crate) fn heading(&self, request: Request, branch: u32, l: &Loaded) -> Shown {
        let account = match l.who {
            Who::Index(i) => Called::Index(i),
            Who::Label(_) => Called::Shared(self.short(2, &l.account.avk)),
        };
        self.head(request, branch, l.suite, l.scheme.alg(), account)
    }

    fn head(&self, request: Request, branch: u32, suite: &Suite, alg: u8, account: Called) -> Shown {
        let f = &self.firmware;
        Shown::Heading {
            request,
            network: f.network,
            branch,
            firmware: f.version,
            suite: suite.name.clone(),
            alg,
            account,
        }
    }

    /// V5. The request is the branch, a flag for coins and the index.
    pub fn address(&self, e: &Entered, link: &mut dyn Link, panel: &mut dyn Panel) -> Checked<()> {
        let r = &mut Reader(link);
        let l = self.account_test(e, r)?;
        let id = r.u32()?;
        let set = self.branch(id, l.scheme.alg())?.memo.keys;
        let (coin, j) = (r.flag()?, r.array::<16>()?);
        r.end()?;
        let number = u128::from_le_bytes(j);
        let address = if coin {
            need("V5.single", l.single() || l.suite.keys)?;
            need("V5.coin-index", number < 1 << 16)?;
            Address::coin(&l.account.owner(&self.policy(&l), &[number as u64, (number >> 64) as u64, 0, 0]))
        } else if l.suite.profile == Profile::Checked {
            l.account.address(set, &j)
        } else {
            l.account.bare_address(set, &j)
        };
        panel.show(self.heading(Request::Address, id, &l));
        let fp = address.fingerprint(self.firmware.network);
        panel.show(Shown::Address { kind: address.kind, fp, j: coin.then_some(number as u16) });
        Ok(())
    }

    /// The request is the branch.
    pub fn load(&self, e: &Entered, link: &mut dyn Link, panel: &mut dyn Panel) -> Checked<()> {
        let r = &mut Reader(link);
        let l = self.account_test(e, r)?;
        let id = r.u32()?;
        self.branch(id, l.scheme.alg())?;
        r.end()?;
        panel.show(self.heading(Request::Load, id, &l));
        let seat = active("V4.seat").then_some(l.seat);
        panel.show(Shown::Loaded { avk: l.account.avk, t: l.t, n: l.leaves.len() as u8, seat });
        Ok(())
    }

    /// The request is the branch, and under the annex Founding a label before it.
    pub fn export(&self, e: &Entered, link: &mut dyn Link, panel: &mut dyn Panel) -> Checked<()> {
        let r = &mut Reader(link);
        let reply = if e.founding {
            let (suite, scheme) = self.entered(e)?;
            let (label, id) = (r.word()?, r.u32()?);
            self.branch(id, scheme.alg())?;
            r.end()?;
            panel.show(self.head(Request::Export, id, suite, scheme.alg(), Called::Founding(label)));
            Reply::Seat(self.seat(suite, scheme, &label))
        } else {
            let l = self.account_test(e, r)?;
            let id = r.u32()?;
            self.branch(id, l.scheme.alg())?;
            r.end()?;
            panel.show(self.heading(Request::Export, id, &l));
            Reply::Export(Export {
                suite: l.suite.name.clone(),
                alg: l.scheme.alg(),
                who: l.who,
                account: l.account,
                t: l.t,
                coin_key: self.coin_public(l.suite, l.scheme.alg(), &l.who),
                policy: (l.single() || l.suite.keys).then(|| self.policy(&l)),
                leaves: l.leaves,
            })
        };
        need("V4.consent", panel.consent())?;
        r.0.send(reply);
        Ok(())
    }
}
