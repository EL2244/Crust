//! The coordinator's side of disclosure and replay after End (Algorithm 10 of specs/moulin-majority.md). It tests
//! the disclosed early secrets against their hashes and against each other, and then runs each party's steps
//! again on what the party disclosed.
use std::sync::Arc;

use crate::End;
use crate::audit::{seed_hash, seeds_of};
use crate::coordinator::channel::Replay;
use crate::coordinator::{Inbound, Round, blame, nothing};
use crate::field::Fp;
use crate::hash::{Digest, hash_long};
use crate::link::{RUN_KEY, Reply, Stand, key_hashes};
use crate::packed::given::{Gives, given_part, given_sides};
use crate::packed::reveal::Reveal;
use crate::plan::Finding;
use crate::quorum::Quorum;
use crate::secret::Secret;
use crate::task::{Kind, Task};
use crate::wire::{Field, Route, len};

/// The hash of a message with the tags of each field removed.
pub fn untagged(fields: &[Field], quorum: &Quorum, place: usize, message: &[u8]) -> Digest {
    let (mut bare, mut at) = (Vec::with_capacity(message.len()), 0);
    for i in 0..fields.len() {
        let field = &fields[i];
        let (form, tags) = (field.sent_in(quorum, place), field.tags_in(quorum, place));
        let end = at + len(&form);
        bare.extend_from_slice(&message[at..end - tags]);
        at = end;
    }
    hash_long("message", &bare)
}

/// What the log keeps of the private parts of one reply in a packed batch, for a replay.
#[derive(Default)]
pub struct Kept {
    /// The number of places that received the reply.
    places: usize,
    /// The fields of the reply other than Echo fields, in order.
    parts: Vec<Part>,
    /// For each place, its whole private part if its length differs from what the fields give, and None
    /// otherwise.
    odd: Vec<Option<Vec<u8>>>,
}

/// What the log keeps of one field's private parts.
enum Part {
    /// The bytes of each place.
    Bytes(Vec<Vec<u8>>),
    /// A give field's tables and shows, with the held values of its shows.
    Given(Arc<Gives>, Vec<Reveal>, Vec<Vec<u8>>),
}

/// The private parts of a reply as a replay reads them, without Echo fields, with a give field kept as its
/// held values.
fn kept_parts(fields: &[Field], quorum: &Quorum, held: &[Vec<Vec<u8>>], replies: &[Reply]) -> Kept {
    let mut kept = Kept { places: replies.len(), parts: Vec::new(), odd: Vec::with_capacity(replies.len()) };
    let mut formed = Vec::with_capacity(replies.len());
    for place in 0..replies.len() {
        let mut whole = 0;
        for i in 0..fields.len() {
            whole += len(&fields[i].private_in(quorum, place));
        }
        let fits = whole == replies[place].private.len();
        formed.push(fits);
        kept.odd.push(if fits { None } else { Some(replies[place].private.clone()) });
    }
    let mut starts = vec![0; replies.len()];
    for i in 0..fields.len() {
        let packing = &fields[i].packing;
        let given = matches!(fields[i].route(), Route::Give) && packing.gives.is_some() && i < held.len();
        let mut bytes = Vec::new();
        for place in 0..replies.len() {
            let length = len(&fields[i].private_in(quorum, place));
            if formed[place] && !given {
                bytes.push(replies[place].private[starts[place]..starts[place] + length].to_vec());
            } else {
                bytes.push(Vec::new());
            }
            starts[place] += length;
        }
        if matches!(fields[i].route(), Route::Echo(_)) {
            continue;
        }
        match &packing.gives {
            Some(gives) if given => {
                kept.parts.push(Part::Given(gives.clone(), packing.reveals.clone(), held[i].clone()))
            }
            _ => kept.parts.push(Part::Bytes(bytes)),
        }
    }
    kept
}

/// What the coordinator keeps of a batch up to the commit point.
pub struct Log {
    task: Task,
    quorum: Arc<Quorum>,
    params: usize,
    /// For each round, the hash of each sender's message without its tags, and the common part of the reply.
    sent: Vec<Vec<Option<Digest>>>,
    commons: Vec<Arc<Vec<u8>>>,
    /// The fields of the deal, and for each place the hashes of its seeds from round 1 and of its run keys
    /// from round 2.
    deal: Vec<Field>,
    told: Vec<Vec<Vec<u8>>>,
    /// In a packed batch, what a replay reads of each reply's private part from round 3 on, and nothing
    /// before. These parts carry the returned shares, which the coordinator forms from the messages of all
    /// parties, so a replay of one party cannot form them again. For a give field the log keeps the held
    /// values of its shows, from which a replay forms each place's returned shares, so the log holds no copy
    /// of the replies. Echo fields are left out, since a replay neither forms nor reads their tags.
    privates: Vec<Kept>,
    /// The fields of the current round, in a packed batch.
    fields: Vec<Field>,
}

impl Log {
    pub fn new(task: Task, quorum: Arc<Quorum>, params: usize) -> Self {
        let (sent, commons, deal, told, privates) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Self { task, quorum, params, sent, commons, deal, told, privates, fields: Vec::new() }
    }

    pub fn open(&mut self, fields: &[Field]) {
        self.sent.push(vec![None; self.quorum.len()]);
        if self.sent.len() == 2 {
            self.deal = fields.to_vec();
        }
        if self.quorum.kind == Kind::Packed {
            self.fields = fields.to_vec();
        }
    }

    pub fn sent(&mut self, place: usize, hash: Digest) {
        let last = self.sent.len() - 1;
        self.sent[last][place] = Some(hash);
    }

    /// Takes in a whole round: its inbound messages, the index of the field that carries the hashes of seeds
    /// or run keys, if any, and its replies.
    pub fn received(&mut self, inbound: &Inbound, told: Option<usize>, replies: &[Reply]) {
        let mut privates = Kept::default();
        if self.quorum.kind == Kind::Packed && self.commons.len() >= 2 {
            privates = kept_parts(&self.fields, &self.quorum, &inbound.held, replies);
        }
        self.privates.push(privates);
        self.commons.push(inbound.common.clone());
        if let Some(i) = told
            && self.told.len() < 2
        {
            self.told.push(inbound.held[i].clone());
        }
    }

    fn nonce(&self, place: usize) -> &[u8] {
        &self.commons[0][64 * place..64 * place + 64]
    }

    /// The length in bytes of the seeds in a place's disclosure.
    fn seeds(&self, place: usize) -> usize {
        RUN_KEY * seeds_of(&self.quorum, place, self.task.attempts as usize)
    }

    /// The length in bytes of a place's whole disclosure.
    fn length(&self, place: usize) -> usize {
        self.seeds(place) + RUN_KEY * self.quorum.partners(place).len()
    }

    /// Whether the seeds and run keys of a disclosure match the hashes sent in rounds 1 and 2.
    fn meets(&self, place: usize, disclosure: &[u8]) -> bool {
        let (party, rid, seeds) =
            (self.quorum.number(place), self.task.rid(&self.commons[0]), self.seeds(place));
        let mut hashes = Vec::new();
        for c in 0..seeds / RUN_KEY {
            hashes.extend_from_slice(&seed_hash(
                &disclosure[RUN_KEY * c..RUN_KEY * (c + 1)],
                self.nonce(place),
                party,
                c,
            ));
        }
        hashes[..] == self.told[0][place][..]
            && key_hashes(&rid, &self.quorum, place, &disclosure[seeds..])[..] == self.told[1][place][..]
    }

    /// Where the run key that place i shares with place j begins in the disclosure of i, or None if they
    /// share none.
    fn end(&self, i: usize, j: usize) -> Option<usize> {
        let partners = self.quorum.partners(i);
        for k in 0..partners.len() {
            if partners[k] == j {
                return Some(self.seeds(i) + RUN_KEY * k);
            }
        }
        None
    }
}

/// The disclosures of a batch that failed before its commit point.
pub struct Inquiry {
    log: Log,
    /// For each kept reply and each of its fields, the values that a give field returned, formed again once.
    given: Vec<Vec<Option<[Vec<Fp>; 3]>>>,
    /// Whether each place has answered, and its disclosure, which stays empty if the answer was not a
    /// disclosure.
    answered: Vec<bool>,
    disclosures: Vec<Vec<u8>>,
    found: Finding,
}

/// The replay of a party after the deal, with the private part of the reply that it reads next.
pub struct Waiting {
    steps: Replay,
    private: Vec<u8>,
}

/// The earliest round so far in which a message differs from the replay's, and the places whose message
/// differs there.
pub struct First {
    pub round: usize,
    pub places: Vec<usize>,
}

impl First {
    pub fn new(inquiry: &Inquiry) -> Self {
        Self { round: inquiry.log.sent.len(), places: Vec::new() }
    }

    /// Takes in the round in which the message of a place differs, if there is one.
    pub fn note(&mut self, place: usize, differs: Option<usize>) {
        if let Some(round) = differs {
            if round < self.round {
                self.places = Vec::new();
            }
            if round <= self.round {
                self.places.push(place);
                self.round = round;
            }
        }
    }
}

/// A way to run the replays of all parties from round 3 on. It returns, in rising order, the places whose
/// message differs first.
pub trait Sides {
    fn follow(&self, inquiry: &Inquiry, parties: Vec<Option<Waiting>>) -> Vec<usize>;
}

/// Runs the replays one party after another.
pub struct InTurn;

impl Sides for InTurn {
    fn follow(&self, inquiry: &Inquiry, mut parties: Vec<Option<Waiting>>) -> Vec<usize> {
        let mut first = First::new(inquiry);
        for place in 0..parties.len() {
            // Each replay holds the memory of a party's batch, so it is dropped once it is done.
            if let Some(party) = parties[place].take() {
                let differs = inquiry.follow(party, place, first.round);
                first.note(place, differs);
            }
        }
        first.places
    }
}

/// What the replay of a party gives in one round.
enum Replayed {
    /// The recomputed message matches the one the party sent; it is empty where the party has no field.
    Met(Vec<u8>),
    Differs,
    /// The replay ended on a reply of the coordinator's own, which shows nothing about the party.
    Ended,
}

impl Inquiry {
    pub fn new(log: Log) -> Self {
        let parties = log.quorum.len();
        let mut given = Vec::with_capacity(log.privates.len());
        for at in 0..log.privates.len() {
            let mut parts = Vec::new();
            for p in 0..log.privates[at].parts.len() {
                parts.push(match &log.privates[at].parts[p] {
                    Part::Given(gives, disclosures, held) => Some(given_sides(gives, disclosures, held).0),
                    Part::Bytes(_) => None,
                });
            }
            given.push(parts);
        }
        Self {
            answered: vec![false; parties],
            disclosures: vec![Vec::new(); parties],
            log,
            given,
            found: nothing(),
        }
    }

    /// The private part of the kept reply at this index for the place, without Echo fields, or None if the
    /// log keeps none for the place.
    fn private_of(&self, at: usize, place: usize) -> Option<Vec<u8>> {
        let kept = &self.log.privates[at];
        if place >= kept.places {
            return None;
        }
        if let Some(odd) = &kept.odd[place] {
            return Some(odd.clone());
        }
        let mut private = Vec::new();
        for p in 0..kept.parts.len() {
            match (&kept.parts[p], &self.given[at][p]) {
                (Part::Bytes(bytes), _) => private.extend_from_slice(&bytes[place]),
                (Part::Given(gives, ..), Some(sides)) => {
                    private.extend_from_slice(&given_part(gives, sides, place))
                }
                (Part::Given(..), None) => {}
            }
        }
        Some(private)
    }

    pub fn owing(&self) -> Vec<usize> {
        let mut owing = Vec::new();
        for place in 0..self.answered.len() {
            if !self.answered[place] {
                owing.push(place);
            }
        }
        owing
    }

    /// Takes a disclosure, or another answer in its place. An answer of the wrong length goes to `blame`
    /// against its sender.
    pub fn take(&mut self, place: usize, answer: &[u8]) -> Result<(), End> {
        if place >= self.answered.len() || self.answered[place] {
            return Err(End::NoRun);
        }
        self.answered[place] = true;
        if answer.len() == self.log.length(place) {
            self.disclosures[place] = answer.to_vec();
        } else {
            blame(&self.log.quorum, place, answer, &mut self.found);
        }
        Ok(())
    }

    /// Whether every place has disclosed.
    fn whole(&self) -> bool {
        for place in 0..self.disclosures.len() {
            if self.disclosures[place].is_empty() {
                return false;
            }
        }
        true
    }

    /// Whether places i and j disclose different bytes for the run key they share, or only one of them has
    /// such a key.
    fn unequal(&self, i: usize, j: usize) -> bool {
        match (self.log.end(i, j), self.log.end(j, i)) {
            (Some(a), Some(b)) => self.disclosures[i][a..a + RUN_KEY] != self.disclosures[j][b..b + RUN_KEY],
            (None, None) => false,
            _ => true,
        }
    }

    /// The pairs of parties whose disclosed ends of a run key differ.
    fn pairs(&self) -> Vec<(u8, u8)> {
        let (quorum, mut pairs) = (&*self.log.quorum, Vec::new());
        for i in 0..self.disclosures.len() {
            let partners = quorum.partners(i);
            for k in 0..partners.len() {
                let j = partners[k];
                if i < j && self.unequal(i, j) {
                    pairs.push((quorum.point(i), quorum.point(j)));
                }
            }
        }
        pairs
    }

    /// The finding of disclose and replay. If all parties have disclosed, each party whose disclosure misses
    /// its hashes is a cheater and each pair whose ends of a run key differ is a dispute pair. If that gives
    /// neither, the replay identifies the cheaters. If some party has not disclosed, it returns what the
    /// answers already found.
    pub fn finding<S: Sides>(self, sides: &S) -> Finding {
        if !self.whole() {
            return self.found;
        }
        let mut places = Vec::new();
        for place in 0..self.disclosures.len() {
            if !self.log.meets(place, &self.disclosures[place]) {
                places.push(place);
            }
        }
        let pairs = self.pairs();
        if places.is_empty() && pairs.is_empty() {
            places = self.replay(sides);
        }
        let mut cheaters = Vec::new();
        for k in 0..places.len() {
            cheaters.push(self.log.quorum.point(places[k]));
        }
        Finding { cheaters, pairs, silent: Vec::new(), misfit: None }
    }

    /// The replay of a place after it has formed its first message.
    fn start(&self, place: usize) -> Replay {
        let (log, disclosure) = (&self.log, &self.disclosures[place]);
        let (seeds, keys) =
            (Secret::new(disclosure[..log.seeds(place)].to_vec()), disclosure[log.seeds(place)..].to_vec());
        let nonce = log.nonce(place).to_vec();
        let mut deals = None;
        for i in 0..log.deal.len() {
            if matches!(log.deal[i].route(), Route::Pack) {
                deals = log.deal[i].packing.deals.clone();
            }
        }
        let mut steps =
            Replay::new(log.task.clone(), log.quorum.clone(), log.params, place, nonce, seeds, keys, deals);
        _ = steps.run(None);
        steps
    }

    /// The places whose message differs from the replay's in the earliest round after round 1 where any
    /// differs.
    fn replay<S: Sides>(&self, sides: &S) -> Vec<usize> {
        let mut parties = Vec::new();
        for place in 0..self.disclosures.len() {
            parties.push(Some(Waiting { steps: self.start(place), private: Vec::new() }));
        }
        // The private parts of the deal are formed again here, so the coordinator need not keep them while a
        // batch runs.
        let (mut deal, mut differ) =
            (Round::new(self.log.deal.clone(), Vec::new(), self.log.quorum.clone()), Vec::new());
        for place in 0..parties.len() {
            let mut party = parties[place].take().expect("each party waits");
            match self.next(&mut party, place, 2) {
                Replayed::Met(message) => {
                    assert!(
                        deal.take(place, &message).is_ok(),
                        "the message that the party sent had this form"
                    );
                }
                Replayed::Differs => differ.push(place),
                Replayed::Ended => return Vec::new(),
            }
            parties[place] = Some(party);
        }
        if !differ.is_empty() {
            return differ;
        }
        let mut strings = deal.strings();
        for place in 0..parties.len() {
            let mut party = parties[place].take().expect("each party waits");
            party.private = core::mem::replace(&mut strings[place], Vec::new());
            parties[place] = Some(party);
        }
        sides.follow(self, parties)
    }

    /// The first round from 3 up to `last` in which the message of a place differs from the replay's, or None
    /// if the replay ends first or all messages match.
    pub fn follow(&self, mut party: Waiting, place: usize, last: usize) -> Option<usize> {
        let mut round = 3;
        while round <= last {
            match self.next(&mut party, place, round) {
                Replayed::Met(_) => round += 1,
                Replayed::Differs => return Some(round),
                Replayed::Ended => return None,
            }
        }
        None
    }

    /// Runs the replay to this round on the reply to the round before, and compares its message with the
    /// logged hash.
    fn next(&self, party: &mut Waiting, place: usize, round: usize) -> Replayed {
        let mut private = core::mem::replace(&mut party.private, Vec::new());
        if let Some(kept) = self.private_of(round - 2, place) {
            private = kept;
        }
        let reply = Reply { common: self.log.commons[round - 2].clone(), private, round: round - 1 };
        let Ok(Stand::Waiting(message)) = party.steps.run(Some(Some(reply))) else { return Replayed::Ended };
        match (message, &self.log.sent[round - 1][place]) {
            (Some(message), Some(sent)) => {
                if hash_long("message", &message) == *sent {
                    Replayed::Met(message)
                } else {
                    Replayed::Differs
                }
            }
            (None, None) => Replayed::Met(Vec::new()),
            _ => Replayed::Differs,
        }
    }
}
