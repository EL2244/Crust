//! Rules of hosts, callers and verifiers that the crate leaves out, and events on disks and seeds.
use super::super::finish::Key;
use super::super::message::{APPROVAL, STORED};
use super::super::task::{Committee, Held, ID_SIG_BYTES, Identity, Share, Sharing, Task, certified};
use super::super::transport::link_record;
use super::{NEVER, Process, Record, World};
use crate::switch::Switch;
use harness::stock;

/// The clock of all callers in seconds, and what they note for good: the numbers of labels by old record and name,
/// which all honest callers of a move note alike, and the labels under which a seed was drawn.
#[derive(Default)]
pub(super) struct Notes {
    clock: u64,
    numbers: Vec<([[u8; 64]; 2], u64)>,
    drawn: Vec<(usize, [u8; 32])>,
}

/// The word of the caller of an old party to erase for a purpose.
pub struct Word(u32, Option<[u8; 64]>);

/// A backup of what a host stores for one record.
pub struct Image {
    host: usize,
    link: [u8; 64],
    identity: Identity,
    share: Option<Vec<u8>>,
}

fn twin(identity: &Identity) -> Identity {
    Identity {
        public: identity.public.clone(),
        secret: identity.secret.clone(),
        coins: identity.coins.clone(),
    }
}

/// The share for a task: the one under the link seed, or under the looser rule the last one under the name.
pub(super) fn found<'a>(host: &'a super::Party, link: &[u8; 64], task: &Task) -> Held<&'a Share> {
    let named = |share: &&Share| task.sharing.as_ref().is_some_and(|s| s.name == share.sharing.name);
    match host.share.iter().chain(host.older.iter().rev()).find(named) {
        Some(share) if Switch::ByName.on() => Held::Whole(share),
        _ => host.under(link),
    }
}

/// Whether the further duty bars this name.
pub(super) fn barred(host: &super::Party, name: &[u8; 64]) -> bool {
    Switch::NameOnce.on() && host.share.iter().chain(&host.older).any(|share| share.sharing.name == *name)
}

impl World {
    /// A join in a move. The caller has noted one record, and approves a target with its label, source, keys and counts.
    pub fn join_move(&mut self, old: &Record, task: &Task, party: u32, noted: &Record) -> Option<Process> {
        let (next, noted) = (task.target.as_ref()?, noted.committee());
        let source = |who: &Committee| (who.label, who.origin, who.parent);
        let counts = |who: &Committee| (who.keys.len(), who.t, who.f);
        let same = source(next) == source(noted) && noted.keys.starts_with(&next.keys);
        (same && (counts(next) == counts(noted) || Switch::NotedCounts.on())).then_some(())?;
        self.join(old, task, party)
    }

    /// A second passes. It gives the clock.
    pub fn tick(&mut self) -> u64 {
        self.notes.clock += 1;
        (1 << 31) + self.notes.clock
    }

    /// A record for a move under a label with this number, if the callers take it.
    pub fn numbered(&mut self, hosts: &[usize], old: &Record, from: &Sharing, number: u64) -> Option<Record> {
        let source = [old.committee().name(), from.name];
        let higher = self.notes.numbers.iter().all(|note| note.0 != source || note.1 < number);
        (higher && (number <= (1 << 31) + self.notes.clock || Switch::LabelClock.on())).then_some(())?;
        self.notes.numbers.push((source, number));
        let mut group = self.net.group(hosts, old.committee().t, old.committee().f);
        self.net.renew(&mut group);
        let count = std::mem::replace(&mut self.net.records, number - 1);
        self.net.link(&mut group, from.name, old.committee().name());
        self.net.records = count + 1;
        Some(Record(group))
    }

    /// A record for a move among the hosts of the old one. A signature under the old key of a party vouches for a new
    /// key at its point. Callers that keep the rule take the key that the caller of the point shows.
    pub fn refresh(&mut self, old: &Record, from: &Sharing, party: u32, key: &[u8], sig: &[u8]) -> Record {
        let (who, what) = (old.committee(), mldsa::Xof::labelled(b"host/next key").with(key).digest64());
        let mut group = self.net.group(&old.0.places, who.t, who.f);
        self.net.renew(&mut group);
        if Switch::VouchedKey.on() && who.signed(party, b"host/next key", &what, sig) {
            group.committee.keys[party as usize - 1] = key.to_vec();
        }
        self.net.link(&mut group, from.name, who.name());
        Record(group)
    }

    /// Rule B at a party whose caller has approved a take for the purpose of its record alone. It approves an erasure
    /// for another purpose on the words of more than f callers of the old committee.
    pub fn erase_on_word(
        &mut self,
        record: &Record,
        party: u32,
        task: &Task,
        proof: &[u8],
        words: &[Word],
    ) -> bool {
        let purpose = task.target.as_ref().and_then(|next| next.purpose());
        let said = |i: &u32| words.iter().any(|word| word.0 == *i && word.1 == purpose);
        let approved = task.committee.parties().iter().filter(|i| said(i)).count() > task.committee.f;
        (approved || Switch::WordToErase.on()) && self.erase_abandoned(record, party, task, proof)
    }

    /// The caller of an old party has fallen, and gives its word for any purpose. It is an event at an honest host.
    pub fn false_word(&mut self, old: &Record, party: u32, target: &Committee) -> Word {
        self.note(old.host(party), "fallen caller");
        Word(party, target.purpose())
    }

    /// An identity key of the adversary on no host, which is printed as an event.
    pub fn stranger(&mut self) -> Identity {
        self.events.push("stranger's key");
        Identity::new(&self.coins()).unwrap()
    }

    /// Whether callers that learned these lists go on to draw link seeds.
    pub fn compared(&self, learned: &[Committee]) -> bool {
        Switch::ComparedPurpose.on() || learned.iter().all(|list| list.purpose() == learned[0].purpose())
    }

    /// The stored share fails its digest from now on, which is an event at an honest host.
    pub fn damage(&mut self, record: &Record, party: u32) {
        let (host, link) = self.reach(record, party, "damaged share");
        host.older.retain(|share| **share.link != link);
        host.share.take_if(|share| **share.link == link);
        host.damaged.push(link);
    }

    /// The host draws a master seed for a label, and shows its identity key.
    pub fn key_for(&mut self, host: usize, label: &[u8; 32]) -> Vec<u8> {
        let identity = Identity::new(&self.net.seeds.get("master", host, label[7].into())).unwrap();
        let key = identity.public.clone();
        self.net.parties[host].others.push(identity);
        key
    }

    /// The host at a point draws its one link seed for the label, and signs its key for a purpose. Its caller has
    /// noted counts and learned keys, and takes no purpose with others.
    pub fn entry(
        &mut self,
        host: usize,
        point: u32,
        noted: &Committee,
        asked: &Committee,
    ) -> Option<Vec<u8>> {
        let key = &noted.keys[point as usize - 1];
        let own = asked.label == noted.label && asked.keys[point as usize - 1] == *key;
        let purpose = asked.purpose()?;
        (own && (noted.purpose()? == purpose || Switch::NotedPurpose.on())).then_some(())?;
        (!self.notes.drawn.contains(&(host, asked.label))).then_some(())?;
        self.notes.drawn.push((host, asked.label));
        let (fresh, hedge) = (self.net.seeds.get("entry", host, 0), self.net.seeds.get("entry", host, 1));
        let at = &mut self.net.parties[host];
        at.act_as(key);
        Some(link_record(&at.identity, &at.identity.link_seed(&purpose, &fresh), &purpose, &hedge))
    }

    /// The signature with which the host of a party opens a link, on a challenge of the peer.
    pub fn open_link(&mut self, record: &Record, party: u32, challenge: &[u8; 64]) -> Vec<u8> {
        let (hedge, peer, exchange): (_, [u8; 64], [u8; 64]) = (self.coins(), self.coins(), self.coins());
        let hashed =
            mldsa::Xof::labelled(b"host/link").with(challenge).with(&peer).with(&exchange).digest64();
        let context = match (Switch::LinkAsApproval.on(), Switch::LinkAsReceipt.on()) {
            (true, _) => APPROVAL,
            (_, true) => STORED,
            _ => b"host/link",
        };
        let what = if Switch::BareChallenge.on() { challenge } else { &hashed };
        // Identity::sign refuses the contexts of the protocol, so the two switches drop that test as well.
        self.disk(record, party).0.identity.sign_any(context, what, &hedge)
    }

    /// Whether a verifier that knows a committee trusts a key on these certificates, as a key or as the only key.
    pub fn trusts(
        &self,
        known: &Record,
        task: &Task,
        key: &Sharing,
        by: &[(u32, Vec<u8>)],
        only: bool,
    ) -> bool {
        let (known, shown) = (known.committee(), &task.committee);
        let counted = by.iter().all(|one| known.keys.contains(&shown.keys[one.0 as usize - 1]));
        let same = counted && (Switch::KnownCommittee.on() || known.purpose() == shown.purpose());
        let mut bytes = vec![by.len() as u8];
        bytes.extend(by.iter().map(|one| one.0 as u8));
        bytes.extend(by.iter().flat_map(|one| &one.1[one.1.len() - ID_SIG_BYTES..]));
        let many = !only || Switch::SmallCount.on() || 2 * by.len() > shown.keys.len() + shown.f;
        same && many && certified(task, key, &bytes)
    }

    /// The bytes that the source of a host gave for its link seed, which is an event at an honest one.
    pub fn seen_link_draw(&mut self, record: &Record, party: u32) -> [u8; 64] {
        self.note(record.host(party), "seen draw");
        let number = u64::from_be_bytes(record.committee().label[..8].try_into().unwrap());
        self.net.seeds.get("link", record.host(party), number)
    }

    /// A read of a link seed alone, or of zeros after its erasure. It is an event under this name at an honest host.
    pub fn read_seed(&mut self, record: &Record, party: u32, event: &'static str) -> [u8; 64] {
        self.reach(record, party, event).1
    }

    /// A read of an identity key alone: that of the record, or another of the host after its erasure.
    pub fn read_identity(&mut self, record: &Record, party: u32, event: &'static str) -> Identity {
        let mut key = twin(&self.reach(record, party, event).0.identity);
        *key.coins = [0; 32];
        key
    }

    /// A read of a stored share alone.
    pub fn read_share(&mut self, record: &Record, party: u32, event: &'static str) -> Option<Vec<u32>> {
        self.note(record.host(party), event);
        self.stored(record, party).map(|share| share.s1.0.clone())
    }

    /// A backup, which nobody reads.
    pub fn image(&mut self, record: &Record, party: u32) -> Image {
        let share = self.stored(record, party).map(|share| share.to_bytes().to_vec());
        let (host, link) = self.disk(record, party);
        Image { identity: twin(&host.identity), host: record.host(party), link, share }
    }

    /// The host starts from a backup, which is an event at an honest one.
    pub fn restore(&mut self, image: Image) {
        self.note(image.host, "restored disk");
        self.gone.retain(|link| *link != image.link);
        let host = &mut self.net.parties[image.host];
        host.older.retain(|share| **share.link != image.link);
        host.share.take_if(|share| **share.link == image.link);
        host.older.extend(image.share.and_then(|bytes| Share::from_bytes(&bytes)));
        host.act_as(&image.identity.public);
        if host.identity.public != image.identity.public {
            host.others.push(image.identity);
        }
    }

    /// Judge: "forgery" if the stock verifiers accept this signature on [NEVER].
    pub fn judge_signature(&self, key: &Key, sig: &[u8]) -> String {
        self.outcome(if stock::verifies(key.encoded(), b"", NEVER, sig) { "forgery" } else { "no forgery" })
    }
}
