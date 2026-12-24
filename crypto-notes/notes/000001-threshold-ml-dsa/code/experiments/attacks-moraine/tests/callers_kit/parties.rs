//! The parties around the calls: signers that keep a log, descriptions of lists, and the texts of votes.
use aggregate_verify::{Message, PreHash};
use core::cell::RefCell;
use mldsa::Set::MlDsa65;
use mldsa::keccak::Xof;
use mldsa::sign::SigningKey;

pub type Key = [u8; 1952];
pub type Sig = [u8; 3309];

/// A message of FIPS 204: pure, or pre-hashed with a digest of 64 bytes under SHAKE256 as its body.
#[derive(Clone, Debug, PartialEq)]
pub struct Text {
    pub hashed: bool,
    pub ctx: Vec<u8>,
    pub body: Vec<u8>,
}
pub const SHAKE256: [u8; 11] = [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0c];
impl Text {
    pub fn pure(ctx: &[u8], body: &[u8]) -> Self {
        Self { hashed: false, ctx: ctx.to_vec(), body: body.to_vec() }
    }
    /// M'.
    pub fn bytes(&self) -> Vec<u8> {
        let oid = if self.hashed { &SHAKE256[..] } else { &[] };
        [&[u8::from(self.hashed), self.ctx.len() as u8][..], &self.ctx, oid, &self.body].concat()
    }
    pub fn message(&self) -> Message {
        match self.hashed {
            false => Message::new(&self.ctx, &self.body).unwrap(),
            true => {
                Message::prehashed(&self.ctx, PreHash::Shake256, self.body[..].try_into().unwrap()).unwrap()
            }
        }
    }
}

/// The context of votes, and that of intake.
pub const VOTES: &[u8] = b"votes";
pub const INTAKE: &[u8] = b"intake";

/// A holder of one key. Its logs hold each value mu that the key signed and each approval. Judges alone read them.
pub struct Party {
    pub name: &'static str,
    pub key: Key,
    secret: Box<SigningKey>,
    signed: RefCell<Vec<[u8; 64]>>,
    approved: RefCell<Vec<(Description, u64, Vec<u8>)>>,
}
pub fn mu(key: &Key, text: &Text) -> [u8; 64] {
    mldsa::hash::mu_internal(&mldsa::hash::tr(key), &text.bytes())
}
/// Whether the signature verifies. Stock verifiers judge the pure form.
pub fn valid(key: &Key, text: &Text, sig: &Sig) -> bool {
    match text.hashed {
        false => harness::stock::verifies(key, &text.ctx, &text.body, sig),
        true => mldsa::verify::verify_internal(MlDsa65, key, &text.bytes(), sig),
    }
}
impl Party {
    /// Names that begin with h are honest parties, and the others are the attacker's.
    pub fn new(name: &'static str) -> Self {
        let (mut key, mut sk) = ([0; 1952], vec![0; MlDsa65.sk_len()]);
        let seed = Xof::shake256().with(name.as_bytes()).digest32();
        assert!(mldsa::sign::keygen(MlDsa65, &seed, &mut key, &mut sk));
        let secret = Box::new(SigningKey::expand(MlDsa65, &sk).unwrap());
        Self { name, key, secret, signed: <_>::default(), approved: <_>::default() }
    }
    pub fn honest(&self) -> bool {
        self.name.starts_with('h')
    }
    fn on_mu(&self, mu: &[u8; 64]) -> Sig {
        let mut sig = [0; 3309];
        assert!(self.secret.sign_mu(mu, &[0; 32], &mut sig));
        self.signed.borrow_mut().push(*mu);
        sig
    }
    /// Signs with no test. Honest parties do so in plays that read no rule on texts.
    pub fn sign(&self, text: &Text) -> Sig {
        self.on_mu(&mu(&self.key, text))
    }
    pub fn signed(&self, text: &Text) -> bool {
        self.signed.borrow().contains(&mu(&self.key, text))
    }
    /// Approves m for a list at an epoch, and signs its text. The caller offers a hash of a list and a text.
    pub fn approve(&self, r: Rules, d: &Description, epoch: u64, m: &[u8], offer: (&[u8], &Text)) -> Sig {
        let hash = if r.drops(Rule::SignerForms) { offer.0.to_vec() } else { d.hash(r) };
        let own = r.text(&r.body(&hash, epoch, m));
        self.approved.borrow_mut().push((d.clone(), epoch, m.to_vec()));
        self.sign(&if r.drops(Rule::SignerHashes) { Text { body: offer.1.body.clone(), ..own } } else { own })
    }
    pub fn approved(&self, d: &Description, epoch: u64, m: &[u8]) -> bool {
        self.approved.borrow().contains(&(d.clone(), epoch, m.to_vec()))
    }
    /// Signs for another application, which may ask for any string. 'early' is the time before the key serves a list or
    /// knows an intake.
    pub fn sign_elsewhere(&self, r: Rules, text: &Text, early: bool) -> Option<Sig> {
        let form = if text.hashed { Rule::ReservedHashed } else { Rule::Reserved };
        let votes = text.ctx == VOTES && !r.drops(form) && !(early && r.drops(Rule::FromBirth));
        let intake =
            text.ctx == INTAKE && !r.drops(Rule::EntryReserved) && !(early && r.drops(Rule::EntryFromBirth));
        (!votes && !intake).then(|| self.sign(text))
    }
    /// Enters its key at an intake, which knows it under this name.
    pub fn enter(&self, r: Rules, name: &str, intake: &str) -> Sig {
        self.sign(&r.entry(name, intake))
    }
    /// Signs a value mu that the caller has formed.
    pub fn sign_mu(&self, r: Rules, mu: &[u8; 64]) -> Option<Sig> {
        r.drops(Rule::FormsMu).then(|| self.on_mu(mu))
    }
}

/// A list of keys with weights and a threshold.
#[derive(Clone, PartialEq)]
pub struct Description {
    pub keys: Vec<Key>,
    pub weights: Vec<u64>,
    pub threshold: u64,
}
impl Description {
    pub fn new(members: &[(&Party, u64)], threshold: u64) -> Self {
        let (keys, weights) = members.iter().map(|m| (m.0.key, m.1)).unzip();
        Self { keys, weights, threshold }
    }
    /// The hash before the last line: the label, the threshold, the count of lines and the other lines.
    pub fn begun(&self, r: Rules) -> Xof {
        let mut xof = Xof::shake256().with(b"list of votes, level 1");
        if !r.drops(Rule::Threshold) {
            xof.absorb(&self.threshold.to_le_bytes())
        }
        xof.absorb(&(self.keys.len() as u64).to_le_bytes());
        (0..self.keys.len() - 1).fold(xof, |xof, i| line(r, xof, &self.keys[i], self.weights[i]))
    }
    /// The bytes that name list and threshold in a vote.
    pub fn hash(&self, r: Rules) -> Vec<u8> {
        let last = self.keys.len() - 1;
        line(r, self.begun(r), &self.keys[last], self.weights[last]).digest64()[..r.length()].to_vec()
    }
}
pub fn line(r: Rules, xof: Xof, key: &Key, weight: u64) -> Xof {
    let key = if r.drops(Rule::Keys) { &[][..] } else { key };
    xof.with(key).with(&weight.to_le_bytes()[..if r.drops(Rule::Weights) { 0 } else { 8 }])
}

/// A rule on votes or on intake.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rule {
    /// The text holds the hash of list and threshold.
    Hash,
    /// The hash holds the keys, the weights and the threshold.
    Keys,
    Weights,
    Threshold,
    /// The hash has 64 bytes, and not this many.
    Length(usize),
    /// Each signer forms the hash, and hashes a pre-hashed body.
    SignerForms,
    SignerHashes,
    /// The verifier writes the hash, and hashes a pre-hashed body.
    VerifierWrites,
    VerifierHashes,
    /// A key signs nothing else under the context, in the pure form, in the pre-hashed one and from its birth, and
    /// it forms mu.
    Reserved,
    ReservedHashed,
    FromBirth,
    FormsMu,
    /// The text holds the epoch.
    Epoch,
    /// Intake refuses a taken address.
    Address,
    /// The string that a key signs at intake names sender and intake, and its context serves nothing else, from
    /// the key's birth on.
    EntrySender,
    EntryIntake,
    EntryReserved,
    EntryFromBirth,
}
/// The form of texts, and the rule that honest parties drop.
#[derive(Clone, Copy)]
pub struct Rules {
    pub hashed: bool,
    pub dropped: Option<Rule>,
}
impl Rules {
    pub fn without(dropped: Option<Rule>) -> Self {
        Self { hashed: false, dropped }
    }
    pub fn drops(self, rule: Rule) -> bool {
        self.dropped == Some(rule)
    }
    fn length(self) -> usize {
        match self.dropped {
            Some(Rule::Hash) => 0,
            Some(Rule::Length(n)) => n,
            _ => 64,
        }
    }
    pub fn body(self, hash: &[u8], epoch: u64, m: &[u8]) -> Vec<u8> {
        [hash, &epoch.to_le_bytes()[..if self.drops(Rule::Epoch) { 0 } else { 8 }], m].concat()
    }
    pub fn text(self, body: &[u8]) -> Text {
        let digest = || Xof::shake256().with(body).digest64().to_vec();
        Text {
            hashed: self.hashed,
            ctx: VOTES.to_vec(),
            body: if self.hashed { digest() } else { body.to_vec() },
        }
    }
    /// The string that a key signs to enter an intake.
    pub fn entry(self, sender: &str, intake: &str) -> Text {
        let sender = if self.drops(Rule::EntrySender) { "" } else { sender };
        let intake = if self.drops(Rule::EntryIntake) { "" } else { intake };
        Text::pure(INTAKE, &[&[sender.len() as u8], sender.as_bytes(), intake.as_bytes()].concat())
    }
    /// The text that the verifier of a list checks. The sender offers a hash of a list and a text.
    pub fn checked(self, d: &Description, epoch: u64, m: &[u8], hash: &[u8], text: &Text) -> Text {
        let hash = if self.drops(Rule::VerifierWrites) { hash.to_vec() } else { d.hash(self) };
        let own = self.text(&self.body(&hash, epoch, m));
        if self.drops(Rule::VerifierHashes) { Text { body: text.body.clone(), ..own } } else { own }
    }
}

/// The intake "here". It holds lines of a name and a key, one for each name, and reads addresses under a mask.
pub struct Intake {
    pub rules: Rules,
    /// Whether it asks each key to sign.
    pub asks: bool,
    pub mask: u64,
    pub lines: Vec<(&'static str, Key)>,
}
impl Intake {
    pub fn new(asks: bool, dropped: Option<Rule>) -> Self {
        Self { rules: Rules::without(dropped), asks, mask: u64::MAX, lines: Vec::new() }
    }
    /// The link gives the name of the sender. A stored line is answered again.
    pub fn enter(&mut self, sender: &'static str, key: &Key, sig: &Sig) -> bool {
        if self.lines.contains(&(sender, *key)) {
            return true;
        }
        let address = |k: &Key| crate::near::address(k) & self.mask;
        let free =
            self.rules.drops(Rule::Address) || self.lines.iter().all(|l| address(&l.1) != address(key));
        let signed = !self.asks || valid(key, &self.rules.entry(sender, "here"), sig);
        let good = free && signed && self.lines.iter().all(|l| l.0 != sender);
        if good {
            self.lines.push((sender, *key))
        }
        good
    }
    pub fn keys(&self) -> Vec<Key> {
        self.lines.iter().map(|l| l.1).collect()
    }
}

/// x1 enters a copy of the key of h1 with each signature that it can get, and else its own key. Links are authentic
/// and not secret, so it hears the entry of h1. It also runs an intake that knows h1 under the name x1, and asks h1
/// through another application.
pub fn copy(intake: &mut Intake, h1: &Party, x1: &Party) {
    let r = intake.rules;
    let held = [
        Some(h1.enter(r, "h1", "here")),
        Some(h1.enter(r, "x1", "there")),
        h1.sign_elsewhere(r, &r.entry("x1", "here"), true),
        Some(x1.enter(r, "x1", "here")),
    ];
    if !held.iter().flatten().any(|s| intake.enter("x1", &h1.key, s)) {
        assert!(intake.enter("x1", &x1.key, &x1.enter(r, "x1", "here")))
    }
}
