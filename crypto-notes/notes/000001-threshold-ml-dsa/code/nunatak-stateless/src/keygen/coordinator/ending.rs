//! The end at the coordinator: the last delivery, key tags in full, and repair.
use super::*;

impl Coordinator {
    /// Keeps the given tags of one giver that have the form of their kind, for each prover whose present part the
    /// giver was handed. Tags for another prover lie under an old pair key, or under none.
    pub(super) fn keep_all_given(&mut self, from: usize, given: &[Given]) {
        for k in 0..given.len() {
            if given_fits(&given[k], from) && !self.part_due(given[k].to, from) {
                self.keep_given(given[k].clone());
            }
        }
    }

    /// Keeps given tags, in place of earlier ones of the same giver, prover, verifier and kind.
    pub(super) fn keep_given(&mut self, g: Given) {
        let mut rest = Vec::new();
        for k in 0..self.ending.given.len() {
            let x = &self.ending.given[k];
            if x.from != g.from || x.to != g.to || x.about != g.about || x.full != g.full {
                rest.push(x.clone());
            }
        }
        rest.push(g);
        self.ending.given = rest;
    }

    /// Drops the tags given by a party or to it, since its pair keys change with a new draw.
    pub(super) fn drop_given(&mut self, party: usize) {
        let mut rest = Vec::new();
        for k in 0..self.ending.given.len() {
            let x = &self.ending.given[k];
            if x.from != party && x.to != party {
                rest.push(x.clone());
            }
        }
        self.ending.given = rest;
    }

    /// Drops the tags given by a party, which can lie under an old key if it lost its writes.
    fn drop_given_by(&mut self, party: usize) {
        let mut rest = Vec::new();
        for k in 0..self.ending.given.len() {
            let x = &self.ending.given[k];
            if x.from != party {
                rest.push(x.clone());
            }
        }
        self.ending.given = rest;
    }

    /// With 2 f + 1 final signatures, the delivery is due to each signer that is not named.
    pub(super) fn begin_delivery(&mut self) {
        self.rounds = 0;
        for j in 0..PARTIES {
            if self.circuit.finals[j].is_some() {
                self.make_due(j);
            }
        }
        self.after_delivery();
    }

    /// Makes a delivery due to a party that is not named, with its tries counted anew.
    pub(super) fn make_due(&mut self, j: usize) {
        self.ending.due[j] = !self.named[j];
        self.ending.held[j] = false;
        self.ending.asked[j] = false;
        self.ending.tries[j] = 0;
    }

    /// The stage after a change of what is due: sets in full first, then deliveries, then the end.
    pub(super) fn after_delivery(&mut self) {
        let mut due = false;
        for j in 0..PARTIES {
            due = due || self.ending.due[j];
        }
        self.stage = if !self.ending.wanted.is_empty() {
            Stage::Tags
        } else if due {
            Stage::Deliver
        } else {
            Stage::Done
        };
    }

    /// The last delivery to each party to which it is due: the final signatures, and the key tags given to it. Once
    /// its givers were asked for their sets, the party is told to end with what it holds. Each call stamps anew.
    pub fn deliveries(&mut self) -> Vec<(usize, Vec<u8>)> {
        let mut out = Vec::new();
        let finals = first_signatures(&self.circuit.finals, PARTIES);
        for j in 0..PARTIES {
            if self.ending.due[j] {
                let mut given = Vec::new();
                for k in 0..self.ending.given.len() {
                    if self.ending.given[k].to == j {
                        given.push(self.ending.given[k].clone());
                    }
                }
                let delivery = Delivery { finals: finals.clone(), given, last: self.ending.asked[j] };
                let bytes = self.stamps.put(&self.pi, &delivery.encode());
                self.stamps.awaited[j] = Some(wire::answers(&self.pi, j, &bytes));
                out.push((j, bytes));
            }
        }
        out
    }

    /// Takes the first outcome that names the last delivery to this party ([wire::answers]), and drops each other one.
    /// A caller whose timer runs out reports a refusal (Link) that names the delivery. A party that lacks key tags has
    /// each giver whose set it was not handed asked once for that set. A delivery that a party missed is made again,
    /// a few times at most.
    pub fn delivered(&mut self, party: usize, names: &View, outcome: Result<(), Abort>) {
        if party >= PARTIES || !self.ending.due[party] || !self.stamps.close(party, names) {
            return;
        }
        self.asked = [None; 4];
        match outcome {
            Ok(()) => {
                self.ending.due[party] = false;
                self.ending.held[party] = true;
                if !self.ending.asked[party] {
                    self.note_short(party, true);
                }
            }
            Err(Abort::Tag) if !self.ending.asked[party] => self.want_sets(party),
            Err(e) => {
                self.keep_refusal(party, e);
                self.ending.tries[party] += 1;
                self.ending.due[party] = self.ending.tries[party] < DELIVERIES;
            }
        }
        self.after_delivery();
    }

    /// Whether a giver's set in full for a prover about a verifier is at hand.
    pub(super) fn has_set(&self, g: usize, p: usize, w: usize) -> bool {
        let mut found = false;
        for k in 0..self.ending.given.len() {
            let x = &self.ending.given[k];
            found = found || (x.full && x.from == g && x.to == p && x.about == w);
        }
        found
    }

    /// Whether the last delivery to prover p can leave it without a set of giver g: p lacks the part that opens the
    /// set, or the set is not at hand and g cannot be asked for it now.
    fn left_short(&self, g: usize, p: usize) -> bool {
        let mut lacking = false;
        for w in 0..PARTIES {
            lacking = lacking || (w != g && w != p && !self.has_set(g, p, w));
        }
        let unable = self.circuit.finals[g].is_none() || self.part_due(p, g);
        g != p && (self.part_due(g, p) || (lacking && unable))
    }

    /// Notes anew the givers whose sets prover p can lack. A party takes a delivery that is not marked as last only
    /// with all its sets (whole). The note outlasts a dealing in another party's repair, which brings no set.
    fn note_short(&mut self, p: usize, whole: bool) {
        for g in 0..PARTIES {
            let short = !whole && self.left_short(g, p);
            self.ending.short[g][p] = short;
        }
    }

    /// Notes the sets in full that a prover was not handed, from givers that signed kd, are not named and hold its
    /// present part, and the other givers for repair.
    pub(super) fn want_sets(&mut self, p: usize) {
        self.note_short(p, false);
        self.ending.asked[p] = true;
        for w in 0..PARTIES {
            for g in 0..PARTIES {
                let giver = g != p && g != w && w != p && !self.named[g] && self.circuit.finals[g].is_some();
                if giver && !self.part_due(p, g) && !self.has_set(g, p, w) {
                    self.ending.wanted.push((g, p, w));
                }
            }
        }
    }

    /// A giver's request of key tags in full: the first that is wanted of it.
    pub(super) fn tags_ask(&self, j: usize) -> Option<Ask> {
        let mut ask = None;
        for k in 0..self.ending.wanted.len() {
            let (g, to, about) = self.ending.wanted[k];
            if g == j && ask.is_none() {
                ask = Some(Ask::Tags(to, about));
            }
        }
        ask
    }

    /// Takes sets in full. Each is asked for once in a delivery, so that a giver that falls silent holds nothing up,
    /// and one that does not come is noted for repair.
    pub(super) fn after_tags(&mut self) {
        for j in 0..PARTIES {
            let asked = self.asked[j];
            if let Some(Ask::Tags(to, about)) = asked {
                self.take_set(j, to, about);
            }
        }
        self.after_delivery();
    }

    /// Takes the set that giver j was asked for, or notes that it did not come.
    fn take_set(&mut self, j: usize, to: usize, about: usize) {
        let mut rest = Vec::new();
        for k in 0..self.ending.wanted.len() {
            if self.ending.wanted[k] != (j, to, about) {
                rest.push(self.ending.wanted[k]);
            }
        }
        self.ending.wanted = rest;
        match self.replies[j].take() {
            Some(Reply::Given(g)) if given_fits(&g, j) && (g.full, g.to, g.about) == (true, to, about) => {
                self.keep_given(g)
            }
            _ => self.ending.short[j][to] = true,
        }
    }

    /// Whether an item of one party for another is still to be asked for, or to be handed on.
    pub(super) fn part_due(&self, from: usize, to: usize) -> bool {
        self.dealt.served[from][to] != self.dealt.version[to] || self.dealt.unseen[to][from]
    }

    /// What a repair of a party still has to bring. At the party's own place: it has not taken its delivery, its
    /// last repair ended before it signed, or its hello is due. At the place of a party that signed kd: the two have not yet exchanged parts, or a
    /// set of key tags did not come or could not be asked for. A peer that stays silent stays marked, so the caller
    /// decides how often to try.
    pub fn repair_due(&self, party: usize) -> [bool; 4] {
        let mut due = [false; 4];
        if party >= PARTIES || self.named[party] {
            return due;
        }
        for j in 0..PARTIES {
            let peer = j != party && !self.named[j] && self.circuit.finals[j].is_some();
            let open = self.part_due(j, party) || self.part_due(party, j) || self.ending.short[j][party];
            due[j] = peer && open;
        }
        due[party] =
            !self.ending.held[party] || self.dealt.unseen[party][party] || self.dealt.hello_due[party];
        due
    }

    /// Whether [Coordinator::repair_due] marks anything.
    pub fn owes_repair(&self, party: usize) -> bool {
        self.repair_due(party) != [false; 4]
    }

    /// Starts the repair of a party that missed the run or lost its writes, also after it finished: its hello,
    /// dealings to it and from it, its contributions and the public replies, the pair parts of the others, and its
    /// key tags. False if the run did not end or the party is named.
    pub fn repair(&mut self, party: usize) -> bool {
        if party >= PARTIES || self.stage != Stage::Done || self.named[party] || self.circuit.tee.is_empty() {
            return false;
        }
        self.drop_given_by(party);
        self.dealt.unseen[party][party] = true;
        self.ending.repairing = Some(party);
        self.ending.held[party] = false;
        self.ending.forward_rounds = 0;
        self.ending.gave = false;
        self.asked = [None; 4];
        self.rounds = 0;
        self.stage = Stage::RepairHello;
        true
    }

    /// Ends a repair that the party or the holders did not serve; the caller may start it again.
    pub(super) fn end_repair(&mut self) {
        self.ending.repairing = None;
        self.stage = Stage::Done;
    }

    /// Keeps the repaired party's hello, and those that were lacking, then asks the dealers that have not dealt to
    /// all kept hellos.
    pub(super) fn after_repair_hello(&mut self) {
        let mut passed = false;
        for j in 0..PARTIES {
            let reply = self.replies[j].take();
            let taken = self.weigh(j, Ask::Hello, reply);
            passed = passed || (taken && self.ending.repairing == Some(j));
        }
        if !passed {
            self.end_repair();
            return;
        }
        let mut owed = false;
        for i in 0..PARTIES {
            owed = owed || (!self.named[i] && self.owes_deal(i));
        }
        self.stage = if owed { Stage::RepairDeal } else { Stage::RepairOpen };
    }

    /// Keeps the dealings or forwards that came, and waits for no other.
    pub(super) fn after_repair_items(&mut self) {
        for j in 0..PARTIES {
            let asked = self.asked[j];
            if let Some(ask) = asked {
                let reply = self.replies[j].take();
                self.weigh(j, ask, reply);
            }
        }
        self.stage = Stage::RepairOpen;
    }

    /// A holder's request to forward to the repaired party, if it has not yet done so.
    pub(super) fn repair_forward_ask(&self, h: usize) -> Option<Ask> {
        match self.ending.repairing {
            Some(l) if self.owes_forward(h, l) => Some(Ask::Forward(l)),
            _ => None,
        }
    }

    /// The request of repair: the list, the party's items and forwards, the four public replies, the final
    /// signatures and the commits.
    pub(super) fn repair_request(&self, j: usize) -> Request {
        let c = &self.circuit;
        Request::Repair {
            list: self.chosen.list.clone(),
            deals: self.deals_for(j),
            forwards: self.chosen.forwards[j].clone(),
            replies: self.replies(),
            finals: first_signatures(&c.finals, PARTIES),
            commits: first_signatures(&self.chosen.commits, COMMITS),
        }
    }

    /// Weighs the repaired party's reply: its final signature leads to the pair keys, a complaint that holds to the
    /// same request without the false item, and a want of bytes to the holders.
    pub(super) fn after_repair(&mut self) {
        let l = match self.ending.repairing {
            Some(l) => l,
            None => return,
        };
        let goes_on = match self.replies[l].take() {
            Some(Reply::Final { sig, given }) => self.take_repaired(l, sig, given),
            Some(Reply::Complaint(c)) => self.take_complaint(l, &c),
            Some(Reply::Missing(_)) => self.ask_holders(l),
            _ => false,
        };
        if !goes_on {
            self.end_repair();
        }
    }

    /// Takes the repaired party's final signature and the key tags that it gives; false if nobody can take its part.
    pub(super) fn take_repaired(&mut self, l: usize, sig: Vec<u8>, given: Vec<Given>) -> bool {
        self.ending.gave = !given.is_empty();
        if !self.take_final(l, sig, given, true) {
            return false;
        }
        let mut pairs = false;
        for j in 0..PARTIES {
            pairs = pairs || (!self.named[j] && self.pair_item(j).is_some());
        }
        self.stage = Stage::RepairPair;
        pairs
    }

    /// Asks the holders that have not yet forwarded to the repaired party; false if none is left.
    pub(super) fn ask_holders(&mut self, l: usize) -> bool {
        let mut owed = false;
        for h in 0..PARTIES {
            owed = owed || (!self.named[h] && self.owes_forward(h, l));
        }
        self.ending.forward_rounds += 1;
        self.stage = Stage::RepairForward;
        owed && self.ending.forward_rounds <= REPAIR_FORWARDS
    }

    /// The place of the repaired party's item for a party that signed kd, under the table of its last dealing.
    pub(super) fn pair_item(&self, j: usize) -> Option<usize> {
        let (l, header) = match self.ending.repairing {
            Some(l) => (l, &self.dealt.headers[l]),
            None => return None,
        };
        let mut at = None;
        if let Some(h) = header
            && self.circuit.finals[j].is_some()
        {
            for k in 0..self.dealt.items[l][j].len() {
                if self.dealt.items[l][j][k].0.table == h.table {
                    at = Some(k);
                }
            }
        }
        at
    }

    /// A finished party's request to take the repaired party's part from its item.
    pub(super) fn pair_request(&self, j: usize) -> Option<Request> {
        match (self.ending.repairing, self.pair_item(j)) {
            (Some(l), Some(k)) => {
                let (header, item) = self.dealt.items[l][j][k].clone();
                Some(Request::PairWith { header: Box::new(header), item: Box::new(item) })
            }
            _ => None,
        }
    }

    /// Takes the key tags that the others give the repaired party. Delivers to it, and to each party that was handed
    /// its part, now or before, and so can read the tags that it gave.
    pub(super) fn after_pairs(&mut self) {
        let l = match self.ending.repairing {
            Some(l) => l,
            None => return,
        };
        for j in 0..PARTIES {
            if let Some(Reply::Final { sig, given }) = self.replies[j].take()
                && self.final_holds(j, &sig)
            {
                self.dealt.unseen[j][l] = false;
                self.keep_all_given(j, &given);
                self.ending.short[j][l] = false;
            }
            if self.ending.gave && self.asked[j].is_some() && !self.dealt.unseen[j][l] {
                self.make_due(j);
            }
        }
        self.make_due(l);
        self.ending.repairing = None;
        self.after_delivery();
    }
}
