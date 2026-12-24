//! Part A at the coordinator: marks and commits, hellos, items, the list, complaints and forwards.
use super::*;
use crate::keygen::ending;

/// Whether a kept item stays in the place of a new one: it is under the same table, or under a higher draw where
/// both tables are listed or neither is.
fn outlasts(old: &Header, header: &Header, apart: bool) -> bool {
    old.table == header.table || (!apart && old.draw > header.draw)
}

impl Coordinator {
    /// The valid signatures of a kind on a list's digest, at their signers' places; none if the list is not valid.
    pub(super) fn shown_signatures(&self, list: &Listed, sigs: &Signatures, kind: &[u8]) -> Signed {
        let mut out: Signed = [None, None, None, None];
        if !seeds::list_valid(&self.ids, &self.pi, list) {
            return out;
        }
        let lambda = seeds::list_digest(&self.pi, list);
        for k in 0..sigs.len() {
            if signed(&self.ids, &self.pi, sigs[k].0, kind, &lambda, &sigs[k].1) {
                out[sigs[k].0] = Some(sigs[k].1.clone());
            }
        }
        out
    }

    /// Whether an answer shows no list, or a valid list with count signatures of this kind on it.
    pub(super) fn shows(&self, shown: &Option<(Listed, Signatures)>, kind: &[u8], count: usize) -> bool {
        match shown {
            Some((list, sigs)) => signers(&self.shown_signatures(list, sigs, kind)) >= count,
            None => true,
        }
    }

    /// Whether a list is valid, and a certificate of a named coordinator holds on it.
    pub(super) fn certified(&self, list: &Listed, certificate: &Certificate) -> bool {
        let lambda = seeds::list_digest(&self.pi, list);
        seeds::list_valid(&self.ids, &self.pi, list)
            && certificate.valid(&self.ids, &self.pi, &self.coordinators, &lambda)
    }

    /// Takes a party's mark and commits, if the commits show nothing or pass their test. A mark whose certificate
    /// fails counts as none, since an honest party can hold one of a coordinator that was named later. They are
    /// taken in answer to another request too, if they move the run to another list.
    pub(super) fn take_marks(
        &mut self,
        j: usize,
        mark: Option<(Listed, Box<Certificate>)>,
        commits: Option<(Listed, Signatures)>,
    ) -> bool {
        if !self.shows(&commits, b"commit", COMMITS) {
            return false;
        }
        let (due, before) = (self.marks_due[j], self.lambda);
        self.marks_due[j] = false;
        if let Some((list, sigs)) = commits {
            self.take_commits(j, list, &sigs);
        }
        if let Some((list, certificate)) = mark
            && self.certified(&list, &certificate)
        {
            self.take_mark(j, list, certificate);
        }
        due || before != self.lambda
    }

    /// Moves to a list with Q commits at any time, since its key may have opened and no other list can have them.
    pub(super) fn take_commits(&mut self, j: usize, list: Listed, sigs: &Signatures) {
        let good = self.shown_signatures(&list, sigs, b"commit");
        if self.chosen.bound && seeds::list_digest(&self.pi, &list) != self.lambda {
            return;
        }
        self.set_list(list);
        self.note_holders(j, &good);
        self.chosen.commits = good;
        self.chosen.bound = true;
    }

    /// Takes a party's final state on the list whose commits were shown. Once the parties show f + 1 final signatures
    /// on its key, its replies are true, and the others are repaired from them with no new run of part B.
    pub(super) fn take_last(&mut self, j: usize, last: Option<wire::Ending>) -> bool {
        let (list, replies, sigs) = match last {
            Some(x) => x,
            None => return true,
        };
        if !self.chosen.bound || seeds::list_digest(&self.pi, &list) != self.lambda {
            return true;
        }
        let (kd, body) = match ending(&self.pi, &self.lambda, &replies) {
            Some(x) => x,
            None => return false,
        };
        let mut good: Signed = [None, None, None, None];
        for k in 0..sigs.len() {
            if signed(&self.ids, &self.pi, sigs[k].0, b"final", &body, &sigs[k].1) {
                good[sigs[k].0] = Some(sigs[k].1.clone());
            }
        }
        self.chosen.endings[j] = Some((kd, good));
        let finals = self.finals_shown(&kd);
        if signers(&finals) > FAULTS {
            self.circuit.opened = [replies[0].clone(), replies[1].clone()];
            self.circuit.o3 = replies[2].clone();
            self.circuit.tee = replies[3].clone();
            self.circuit.stands = [true; 2];
            self.note_holders(j, &finals);
            self.chosen.ended = signers(&finals) >= QUORUM;
            for i in 0..PARTIES {
                if finals[i].is_some() {
                    self.moved = self.moved || self.circuit.finals[i].is_none();
                    self.circuit.finals[i] = finals[i].clone();
                }
            }
        }
        true
    }

    /// The final signatures on one kd that all parties showed together.
    pub(super) fn finals_shown(&self, kd: &View) -> Signed {
        let mut out: Signed = [None, None, None, None];
        for j in 0..PARTIES {
            if let Some((shown, sigs)) = &self.chosen.endings[j]
                && shown == kd
            {
                for i in 0..PARTIES {
                    if sigs[i].is_some() {
                        out[i] = sigs[i].clone();
                    }
                }
            }
        }
        out
    }

    /// Notes the party that showed the list and those that signed it as holders, who are asked to forward.
    pub(super) fn note_holders(&mut self, j: usize, sigs: &Signed) {
        self.chosen.holders[j] = true;
        self.note_signers(sigs);
    }

    /// Notes the parties that signed the list as holders.
    pub(super) fn note_signers(&mut self, sigs: &Signed) {
        for i in 0..PARTIES {
            self.chosen.holders[i] = self.chosen.holders[i] || sigs[i].is_some();
        }
    }

    /// Takes a list on which a mark shows a certificate, which becomes its own, if more parties marked it than the
    /// present list and the present list has no Q commits. Once the certificate of the present list was shown, it
    /// takes two marks, since the present list then reaches Q commits only with a corrupt party's. A first
    /// coordinator takes no mark, since each true one is on the list of its own certificate.
    pub(super) fn take_mark(&mut self, j: usize, list: Listed, certificate: Box<Certificate>) {
        let good = self.shown_signatures(&list, &certificate.accepts, b"accept");
        let lambda = seeds::list_digest(&self.pi, &list);
        if !self.took_over || (self.marks[j].is_some() && self.marks[j] != Some(lambda)) {
            return;
        }
        self.marks[j] = Some(lambda);
        let count = self.marks_on(&lambda);
        let wins = count > self.marks_on(&self.lambda) && (!self.chosen.shown || count > PARTIES - COMMITS);
        let kept = self.chosen.bound || signers(&self.chosen.commits) >= COMMITS;
        if lambda != self.lambda && (kept || !wins) {
            return;
        }
        self.set_list(list);
        self.note_holders(j, &good);
        if self.chosen.certificate.is_none() {
            self.chosen.certificate = Some(certificate);
        }
    }

    /// How many parties that are not named showed a mark on a list. An honest one commits to no other.
    pub(super) fn marks_on(&self, lambda: &View) -> usize {
        let mut count = 0;
        for j in 0..PARTIES {
            if self.marks[j] == Some(*lambda) && !self.named[j] {
                count += 1;
            }
        }
        count
    }

    /// Keeps a valid hello if it is the party's first or has a higher draw; with N - f hellos the dealers are asked.
    pub(super) fn take_hello(&mut self, j: usize, h: Hello) -> bool {
        if h.from != j || !h.valid(&self.ids, &self.pi) {
            return false;
        }
        let (newer, same) = match &self.dealt.hellos[j] {
            Some(old) => (h.draw > old.draw, h == *old),
            None => (true, false),
        };
        self.dealt.hello_due[j] = !newer && !same && self.dealt.hello_due[j];
        if newer {
            self.dealt.hellos[j] = Some(h);
            self.forget_hello(j);
            self.moved = true;
        }
        let mut count = 0;
        for i in 0..PARTIES {
            if self.dealt.hellos[i].is_some() {
                count += 1;
            }
        }
        self.dealt.open = self.dealt.open || count >= PARTIES - FAULTS;
        newer || same
    }

    /// Drops what belongs to a party's earlier hello: the items and forwards under its keys, its key tags, and its
    /// dealing, apart from items under its listed table, whose bytes others may still need.
    pub(super) fn forget_hello(&mut self, j: usize) {
        self.drop_given(j);
        self.dealt.version[j] += 1;
        self.dealt.headers[j].take();
        self.dealt.served[j] = [0; 4];
        self.chosen.forwards[j] = Vec::new();
        self.chosen.missing[j] = false;
        self.level[j] = NEW;
        for i in 0..PARTIES {
            self.dealt.items[i][j] = Vec::new();
            self.chosen.forwarded[i][j] = false;
            let mut keep = Vec::new();
            for k in 0..self.dealt.items[j][i].len() {
                if self.under_list(&self.dealt.items[j][i][k].0) {
                    keep.push(self.dealt.items[j][i][k].clone());
                }
            }
            self.dealt.items[j][i] = keep;
        }
    }

    /// Whether a header has the table that the present list names for its dealer.
    pub(super) fn under_list(&self, header: &Header) -> bool {
        seeds::under(&self.chosen.list, header)
    }

    /// Whether a dealer with a hello has not yet answered for the kept hello of some party.
    pub(super) fn owes_deal(&self, i: usize) -> bool {
        let mut owes = false;
        for j in 0..PARTIES {
            let kept = self.dealt.hellos[j].is_some() && !self.named[j];
            owes = owes || (j != i && kept && self.dealt.served[i][j] != self.dealt.version[j]);
        }
        owes && self.dealt.open && self.dealt.hellos[i].is_some()
    }

    /// Whether an item from a sender names the key hash of the kept hello of its receiver.
    pub(super) fn under_hello(&self, from: usize, item: &Item) -> bool {
        match &self.dealt.hellos[item.to] {
            Some(h) => item.to != from && item.key_hash == seeds::key_hash(&h.keys[from]),
            None => false,
        }
    }

    /// Takes a dealing whose signature holds, item by item: an item that fails its tests is skipped, and no dealing
    /// is refused whole, so that a hello that nobody serves holds nothing up.
    pub(super) fn take_deal(&mut self, i: usize, d: Dealing) -> bool {
        if d.header.from != i || !d.header.valid(&self.ids, &self.pi) {
            return false;
        }
        for k in 0..d.items.len() {
            let item = &d.items[k];
            if self.item_fits(&d.header, item) {
                self.keep_item(&d.header, item);
            }
        }
        for k in 0..self.shown.len() {
            let j = self.shown[k].from;
            self.dealt.served[i][j] = self.shown_version[j];
        }
        self.dealt.headers[i] = Some(d.header);
        self.moved = true;
        true
    }

    /// Whether a header names the item, which is under its receiver's kept hello and has the length of a deal.
    pub(super) fn item_fits(&self, header: &Header, item: &Item) -> bool {
        header.names(&item.digest()) && self.under_hello(header.from, item) && item.masked.len() == DEAL_BODY
    }

    /// Keeps an item beside one under the listed table. Under one table the first item stands, and among other
    /// tables the one of the highest draw, whose part its receiver keeps.
    pub(super) fn keep_item(&mut self, header: &Header, item: &Item) {
        let (i, j) = (header.from, item.to);
        let listed = self.under_list(header);
        let mut keep = Vec::new();
        let mut take = true;
        for k in 0..self.dealt.items[i][j].len() {
            let old = &self.dealt.items[i][j][k].0;
            let apart = listed != self.under_list(old);
            let stands = outlasts(old, header, apart);
            take = take && !stands;
            if stands || apart {
                keep.push(self.dealt.items[i][j][k].clone());
            }
        }
        if take {
            keep.push((header.clone(), item.clone()));
            self.dealt.items[i][j] = keep;
            self.dealt.fresh[j] = true;
            self.dealt.unseen[j][i] = true;
            self.chosen.missing[j] = self.still_missing(j);
        }
    }

    /// Whether a party that lacked bytes still lacks items or forwards for them.
    fn still_missing(&self, j: usize) -> bool {
        self.chosen.missing[j] && !self.supplied(j)
    }

    /// Whether the items and forwards for a party hold all bytes that it needs, apart from those of its own table.
    /// A forward holds the bytes of the sets that hold its sender.
    pub(super) fn supplied(&self, j: usize) -> bool {
        let need = seeds::needed(&self.chosen.list, j);
        let mut all = true;
        for k in 0..need.len() {
            let (i, l) = need[k];
            let mut found = false;
            if let Some(at) = seeds::listed_at(&self.chosen.list, i) {
                found = self.has_item(&self.chosen.list[at], j);
            }
            for x in 0..self.chosen.forwards[j].len() {
                found = found || self.chosen.forwards[j][x].from != l;
            }
            all = all && found;
        }
        all
    }

    /// The items for a party, each with its header. Those of a named dealer go only under its listed table.
    pub(super) fn deals_for(&self, j: usize) -> Vec<(Header, Item)> {
        let mut deals = Vec::new();
        for i in 0..PARTIES {
            for k in 0..self.dealt.items[i][j].len() {
                let goes = !self.named[i] || self.under_list(&self.dealt.items[i][j][k].0);
                if goes && deals.len() < wire::DEALS_CAP {
                    deals.push(self.dealt.items[i][j][k].clone());
                }
            }
        }
        deals
    }

    /// Whether a party has an item of a dealer under the table of this header, or is that dealer.
    pub(super) fn has_item(&self, header: &Header, j: usize) -> bool {
        let mut found = header.from == j;
        for k in 0..self.dealt.items[header.from][j].len() {
            found = found || self.dealt.items[header.from][j][k].0.table == header.table;
        }
        found
    }

    /// The list of two dealers, if neither is named and N - f parties have an item from each but themselves.
    pub(super) fn pair_list(&self, a: usize, b: usize) -> Option<Listed> {
        let (x, y) = match (&self.dealt.headers[a], &self.dealt.headers[b]) {
            (Some(x), Some(y)) if !self.named[a] && !self.named[b] => (x, y),
            _ => return None,
        };
        let mut count = 0;
        for j in 0..PARTIES {
            if self.dealt.hellos[j].is_some() && !self.named[j] && self.has_item(x, j) && self.has_item(y, j)
            {
                count += 1;
            }
        }
        if count >= PARTIES - FAULTS { Some(vec![x.clone(), y.clone()]) } else { None }
    }

    /// Lists the first f + 1 = 2 dealers that can be listed, if no list stands. A list falls only after a proof
    /// against a listed dealer, with fewer than 2 f + 1 accepts, and with no commits or certificate on it. So a
    /// coordinator that holds a certificate never needs to sign another one.
    pub(super) fn list_if_due(&mut self) {
        let kept = self.chosen.bound || self.chosen.certificate.is_some();
        if self.chosen.refuted && !kept && signers(&self.chosen.accepts) < QUORUM {
            self.drop_list();
        }
        if !self.chosen.list.is_empty() {
            return;
        }
        let mut found = None;
        for a in 0..PARTIES {
            for b in a + 1..PARTIES {
                if found.is_none() {
                    found = self.pair_list(a, b);
                }
            }
        }
        if let Some(list) = found {
            self.set_list(list);
        }
    }

    /// Drops the list with all that belongs to it.
    pub(super) fn drop_list(&mut self) {
        self.lambda = [0; 64];
        self.chosen = Chosen::default();
        self.circuit = Circuit::default();
        self.fails = [[0; SLOTS]; 4];
        self.open = [[false; SLOTS]; 4];
        self.cap_levels(NEW);
    }

    /// Moves to a list, unless it is the present one.
    pub(super) fn set_list(&mut self, list: Listed) {
        let lambda = seeds::list_digest(&self.pi, &list);
        if lambda == self.lambda {
            return;
        }
        self.drop_list();
        self.lambda = lambda;
        self.chosen.list = list;
        self.counts.lists += 1;
        self.moved = true;
        for i in 0..PARTIES {
            for j in 0..PARTIES {
                self.thin_items(i, j);
            }
        }
    }

    /// Keeps of a dealer's items for a party the one under the listed table and one of the highest draw among the
    /// others, so that all items for a party fit one request.
    fn thin_items(&mut self, i: usize, j: usize) {
        let mut top = None;
        for k in 0..self.dealt.items[i][j].len() {
            let header = &self.dealt.items[i][j][k].0;
            let higher = match top {
                Some((_, draw)) => header.draw >= draw,
                None => true,
            };
            if higher && !self.under_list(header) {
                top = Some((k, header.draw));
            }
        }
        let mut keep = Vec::new();
        for k in 0..self.dealt.items[i][j].len() {
            let header = &self.dealt.items[i][j][k].0;
            if self.under_list(header) || top == Some((k, header.draw)) {
                keep.push(self.dealt.items[i][j][k].clone());
            }
        }
        self.dealt.items[i][j] = keep;
    }

    /// Takes an accept whose signature holds and whose points fit the windows that were sent.
    pub(super) fn take_accept(&mut self, j: usize, with: bool, sig: Vec<u8>, points: Vec<Vec<u32>>) -> bool {
        if !signed(&self.ids, &self.pi, j, b"accept", &self.lambda, &sig)
            || !shaped(&self.windows_sent(0, with), j, &points)
        {
            return false;
        }
        self.chosen.accepts[j] = Some(sig);
        self.keep_points(0, j, with, points);
        self.handed(j);
        self.reach(j, ACCEPTED);
        true
    }

    /// Notes that a party holds its bytes of the list and took the items for it. If it was handed a new part, it
    /// gives its ends and vectors again, for the MACs that were absent. A party that signed the key gives key tags
    /// under a new part only in a repair, so for it the part stays due.
    pub(super) fn handed(&mut self, j: usize) {
        self.chosen.holders[j] = true;
        self.chosen.missing[j] = false;
        if self.circuit.finals[j].is_none() {
            self.dealt.unseen[j] = [false; 4];
        }
        if self.dealt.fresh[j] {
            self.dealt.fresh[j] = false;
            self.moved = true;
            let level = self.level[j];
            self.circuit.check.again[j] = [level >= ENDED, level >= CUBED, level >= KEYED];
        }
    }

    /// Judges a complaint. If it shows that the accused lied, names the accused and drops the false forward, or the false
    /// deal under any table, so that the party is shown the list again without it. All else stays, since a true item of
    /// the accused may hold the last copy of a byte, and one item can be signed as both kinds. Otherwise it names nobody.
    pub(super) fn take_complaint(&mut self, j: usize, c: &Complaint) -> bool {
        self.counts.complaints += 1;
        if !self.proves(j, c) {
            return false;
        }
        let (i, dealt) = (c.accused, c.header.is_some());
        self.name(i);
        self.chosen.refuted = self.chosen.refuted || seeds::listed_at(&self.chosen.list, i).is_some();
        let mut items = Vec::new();
        for k in 0..self.dealt.items[i][j].len() {
            if !dealt || self.dealt.items[i][j][k].1 != c.item {
                items.push(self.dealt.items[i][j][k].clone());
            }
        }
        self.dealt.items[i][j] = items;
        let mut forwards = Vec::new();
        for k in 0..self.chosen.forwards[j].len() {
            if dealt || self.chosen.forwards[j][k].item != c.item {
                forwards.push(self.chosen.forwards[j][k].clone());
            }
        }
        self.chosen.forwards[j] = forwards;
        self.chosen.missing[j] = !self.supplied(j);
        self.dealt.fresh[j] = true;
        true
    }

    /// Whether party j's complaint proves the accused false, beside j's kept hello.
    fn proves(&self, j: usize, c: &Complaint) -> bool {
        match &self.dealt.hellos[j] {
            Some(h) => c.by == j && seeds::judge(&self.pi, &self.ids, h, &self.chosen.list, c),
            None => false,
        }
    }

    /// Notes that a party lacks bytes of the list. It is shown the list again once items or forwards for it come,
    /// and is asked for its hello again if those at hand should have sufficed.
    pub(super) fn take_missing(&mut self, j: usize) -> bool {
        let known = self.chosen.missing[j];
        self.moved = !known || self.moved;
        self.chosen.missing[j] = true;
        self.dealt.hello_due[j] = self.supplied(j);
        self.dealt.fresh[j] = false;
        self.level[j] = NEW;
        true
    }

    /// Whether a holder of the list has not yet answered a request to forward to a party's kept hello. A holder
    /// that was shown this hello and dealt no item to it does not serve it, and is not asked.
    pub(super) fn owes_forward(&self, h: usize, to: usize) -> bool {
        let unserved =
            self.dealt.served[h][to] == self.dealt.version[to] && self.dealt.items[h][to].is_empty();
        h != to
            && !unserved
            && self.chosen.holders[h]
            && !self.named[to]
            && self.dealt.hellos[to].is_some()
            && !self.chosen.forwarded[h][to]
    }

    /// The request to forward to a party's kept hello.
    pub(super) fn forward_request(&self, to: usize) -> Option<Request> {
        match &self.dealt.hellos[to] {
            Some(hello) => Some(Request::Forward { list: self.chosen.list.clone(), hello: hello.clone() }),
            None => None,
        }
    }

    /// Takes a forward for the list and the hello that were sent, with the length of its kind and a valid signature.
    pub(super) fn take_forward(&mut self, h: usize, to: usize, f: Forward) -> bool {
        let length = 32 * seeds::shared(&self.chosen.list, h, to).len();
        if f.from != h
            || f.list != self.lambda
            || f.item.to != to
            || !self.under_hello(h, &f.item)
            || f.item.masked.len() != length
            || !f.valid(&self.ids, &self.pi)
        {
            return false;
        }
        self.chosen.forwarded[h][to] = true;
        self.chosen.forwards[to].push(f);
        self.chosen.missing[to] = !self.supplied(to);
        self.dealt.fresh[to] = true;
        self.moved = true;
        true
    }
}
