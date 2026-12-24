//! A party's part of a run: a plan that grows, and checks whose Verdict rides on a round.
use super::*;
use crate::draw::draw_among;

/// A claim of a run, with the numbers of its check and of its ring there.
pub(super) struct Active {
    check: usize,
    ring: usize,
    claim: Box<Claim>,
}

impl Active {
    /// Whether it comes before the claim of this check and ring.
    fn precedes(&self, check: usize, ring: usize) -> bool {
        self.check < check || (self.check == check && self.ring < ring)
    }
}

/// Puts a claim at its place in a list that goes by check and ring.
fn enter(list: &mut Vec<Active>, a: Active) {
    let (check, ring, mut at) = (a.check, a.ring, list.len());
    list.push(a);
    while at > 0 && !list[at - 1].precedes(check, ring) {
        list.swap(at - 1, at);
        at -= 1;
    }
}

/// Takes the claims of a check out of the list, and gives the points of their tested wires.
fn close(list: &mut Vec<Active>, plan: &Plan, store: &Store, check: usize) -> Vec<Data> {
    let (mut tested, mut at) = (Vec::with_capacity(3), 0);
    while at < list.len() {
        if list[at].check == check {
            let a = list.remove(at);
            tested.push(a.claim.tested(plan, &plan.checks[check].folds[a.ring], store));
        } else {
            at += 1;
        }
    }
    tested
}

/// Whether a name stands twice among the first count names.
fn twice(names: &[Digest], count: usize) -> bool {
    let mut out = false;
    for i in 0..count {
        for k in 0..i {
            out |= names[k] == names[i];
        }
    }
    out
}

/// Fills a list up to len items, and wipes the block that it leaves.
fn widen(list: &mut Vec<Data>, len: usize) {
    let mut wider = Vec::with_capacity(len);
    for i in 0..list.len() {
        wider.push(core::mem::replace(&mut list[i], Data::None));
    }
    for _ in list.len()..len {
        wider.push(Data::None);
    }
    crate::store::wipe(list);
    *list = wider;
}

/// The names under which the regions from this number on draw masks, or None if a region has no name in the list.
fn masking(plan: &Plan, regions: usize, names: usize) -> Option<Vec<bool>> {
    let (mut used, mut good) = (vec![false; names], true);
    for r in regions..plan.regions.len() {
        let name = plan.regions[r].name.0;
        if name < names {
            used[name] |= plan.regions[r].stream == Use::RunMask;
        } else {
            good = false;
        }
    }
    if good { Some(used) } else { None }
}

impl Run {
    /// Starts a run with the name g_0. names holds, for each attempt, the name of its streams (name::item). The caller
    /// gives what round 1 reads, and sends. Order on a plan of a batch, on other terms, on keys on a family, on a name that
    /// stands twice, and at a party that is not online.
    pub fn open(keys: &Keys, name: &Digest, names: &[Digest], plan: Plan) -> Result<Run, Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "firm")]
            if plan.is_firm() {
                return Err(Abort::Order);
            }
            Run::opened(keys, name, names, plan, 0)
        })
    }

    /// The same, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn open_without(
        keys: &Keys,
        name: &Digest,
        names: &[Digest],
        plan: Plan,
        rules: u64,
    ) -> Result<Run, Abort> {
        Run::opened(keys, name, names, plan, rules)
    }

    pub(super) fn opened(
        keys: &Keys,
        name: &Digest,
        names: &[Digest],
        plan: Plan,
        without: u64,
    ) -> Result<Run, Abort> {
        let twice = twice(names, if rule::off(without, rule::NAMES) { 0 } else { names.len() });
        if twice || !plan.run || !plan.serves(keys) || (plan.parties.preparers >> keys.me) & 1 == 0 {
            return Err(Abort::Order);
        }
        let store = Store {
            points: Vec::new(),
            values: Vec::new(),
            publics: Vec::new(),
            handed: Vec::new(),
            stars: Vec::new(),
        };
        let mut run = Run::empty(keys, name, plan, store, vec![0u8; 128], without);
        run.kept.clear();
        (run.names, run.stage) = (names.to_vec(), Stage::Ready);
        run.extend(keys, 0)?;
        Ok(run)
    }

    /// Takes a plan that extends the present one, after open or a reply, and draws its new masks. Order if it
    /// adds a place, a given value or weights to a round that is past.
    pub fn grow(&mut self, keys: &Keys, plan: Plan) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let mut result = Err(Abort::Order);
            #[cfg(feature = "firm")]
            if self.firm.is_some() && self.phase() != firm::Phase::Working {
                return result;
            }
            if self.stage == Stage::Ready && self.fits(keys) && plan.extends(&self.plan, self.done) {
                let regions = self.plan.regions.len();
                self.plan = plan;
                result = self.extend(keys, regions);
            }
            self.ends(result)
        })
    }

    /// Makes room for all that is new, and draws the masks of the regions from this number on.
    fn extend(&mut self, keys: &Keys, regions: usize) -> Result<(), Abort> {
        let first = self.store.points.len();
        widen(&mut self.store.points, self.plan.nodes.len());
        widen(&mut self.store.values, self.plan.nodes.len());
        widen(&mut self.store.publics, self.plan.publics.len());
        widen(&mut self.store.handed, self.plan.steps.len());
        self.store.stars.clear();
        for i in first..self.plan.nodes.len() {
            self.enlist(i);
        }
        self.wait_until(self.plan.rounds());
        self.dropped.resize(self.waiting.len(), Vec::new());
        let Some(used) = masking(&self.plan, regions, self.names.len()) else { return Err(Abort::Order) };
        for name in 0..used.len() {
            if used[name] {
                let among = (name, regions, self.plan.regions.len());
                draw_among(keys, &self.plan, Use::RunMask, among, &self.names[name], &mut self.store);
            }
        }
        Ok(())
    }

    /// Makes room for the wires that wait for round r.
    fn wait_until(&mut self, r: usize) {
        if self.waiting.len() <= r {
            self.waiting.resize(r + 1, Vec::new());
        }
    }

    /// Notes a new wire that the caller gives, or that waits for its round.
    fn enlist(&mut self, i: usize) {
        let ready = if self.plan.nodes[i].ready < self.done { self.done } else { self.plan.nodes[i].ready };
        self.wait_until(ready);
        if matches!(self.plan.nodes[i].op, Op::Given) {
            self.given.push(i);
        } else if !matches!(self.plan.nodes[i].op, Op::Drawn(..) | Op::Shown) {
            self.waiting[ready].push(i);
        }
    }

    /// Folds the claims that have a level in round r. False if a coin is a node.
    pub(super) fn fold_active(&mut self, r: usize, coins: &mut Stream) -> bool {
        let mut good = true;
        for i in 0..self.active.len() {
            let a = &mut self.active[i];
            let folds = &self.plan.checks[a.check].folds[a.ring];
            if good && r - folds.weighed <= folds.levels.len() {
                good = a.claim.fold(&self.plan, folds, &self.store, r - folds.weighed - 1, coins);
            }
        }
        good
    }

    /// Forms the claims whose weights come from the last round, and hands in the levels and Open of the next.
    pub(super) fn prepare_active(&mut self) {
        for check in 0..self.plan.checks.len() {
            self.begin_check(check);
        }
        for i in 0..self.active.len() {
            self.level_active(i);
            self.left_active(i);
        }
    }

    fn begin_check(&mut self, check: usize) {
        for ring in 0..self.plan.checks[check].folds.len() {
            self.begin_ring(check, ring);
        }
    }

    fn begin_ring(&mut self, check: usize, ring: usize) {
        let folds = &self.plan.checks[check].folds[ring];
        if let (Some(coins), true) = (&mut self.coins, folds.weighed == self.done) {
            let claim = Box::new(Claim::batch(&self.plan, folds, &self.store, coins, self.without));
            enter(&mut self.active, Active { check, ring, claim });
        }
    }

    fn level_active(&mut self, i: usize) {
        let a = &mut self.active[i];
        let folds = &self.plan.checks[a.check].folds[a.ring];
        let level = self.done - folds.weighed;
        if level < folds.levels.len() {
            self.store.handed[folds.levels[level].0] = a.claim.values(&self.plan, folds, &self.store, level);
        }
    }

    fn left_active(&mut self, i: usize) {
        let a = &self.active[i];
        if let Some((_, place)) = self.plan.checks[a.check].folds[a.ring].last
            && self.plan.round(place) == self.done + 1
        {
            self.store.handed[place.0] = a.claim.left();
        }
    }

    /// The message of the next round: its places, and then the Verdict of a check that ends in it.
    pub(super) fn round(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        let mut out = self.places(keys)?;
        if let Some(check) = self.plan.verdict_in(self.done + 1) {
            self.judge(keys, check, &mut out);
        }
        #[cfg(feature = "sealed")]
        self.seal(keys, &mut out);
        Ok(out)
    }

    /// Appends the Verdict of a check, and erases its claims and wires.
    fn judge(&mut self, keys: &Keys, check: usize, out: &mut Vec<u8>) {
        let weight = self.weight(self.plan.parties.preparers, 0);
        let c = &self.plan.checks[check];
        let among = (c.name, c.regions.0, c.regions.1);
        draw_among(keys, &self.plan, Use::RunBlind, among, &self.names[c.name], &mut self.store);
        #[cfg(feature = "lab")]
        crate::lab::spoil_these(&c.folds, &mut self.store, self.without);
        #[cfg_attr(not(feature = "lab"), allow(unused_mut))]
        let mut tested = close(&mut self.active, &self.plan, &self.store, check);
        let mut kept = core::mem::take(&mut self.kept);
        kept.zeroize();
        let targets = members(self.plan.parties.preparers);
        self.judge_all(keys, check, &tested, &targets, &weight, out, &mut kept);
        self.kept = kept;
        let wires = self.plan.checks[check].wires;
        for i in wires.0..wires.1 {
            self.store.points[i] = Data::None;
        }
        #[cfg(feature = "lab")]
        core::mem::swap(&mut self.tested, &mut tested);
    }

    /// The term of a check in its ring number i toward target v.
    fn judge_term(&self, check: usize, i: usize, tested: &[Data], v: usize, w: &Weight) -> Part {
        self.blinded(&self.plan.checks[check].folds[i], &tested[i], v, w)
    }

    /// These terms for the first count rings.
    fn judge_terms(&self, check: usize, count: usize, tested: &[Data], v: usize, w: &Weight) -> Vec<Part> {
        let mut parts = Vec::with_capacity(3);
        for i in 0..count {
            parts.push(self.judge_term(check, i, tested, v, w));
        }
        parts
    }

    /// Appends the message of a check toward target v to out, or to kept if v is this party.
    fn judge_one(
        &self,
        keys: &Keys,
        check: usize,
        tested: &[Data],
        v: usize,
        w: &Weight,
        out: &mut Vec<u8>,
        kept: &mut Vec<u8>,
    ) {
        let rings = self.plan.rings_in(self.done + 1);
        let mut parts = self.judge_terms(check, rings.len(), tested, v, w);
        let view = if self.holds(rule::VERDICT_VIEW) { self.g } else { self.rid };
        let name = if self.holds(rule::VERDICT_TARGET) { v as u8 } else { 0 };
        cover(keys, &mut parts, &members(self.plan.parties.preparers & !(1 << self.me)), name, &view);
        if v == self.me {
            put_all(kept, &parts, &rings);
        } else {
            put_all(out, &parts, &rings);
        }
    }

    /// The same for all targets.
    fn judge_all(
        &self,
        keys: &Keys,
        check: usize,
        tested: &[Data],
        targets: &[usize],
        w: &Weight,
        out: &mut Vec<u8>,
        kept: &mut Vec<u8>,
    ) {
        for t in 0..targets.len() {
            self.judge_one(keys, check, tested, targets[t], w, out, kept);
        }
    }

    /// Tests the sums of the Verdict of round r, which end the reply.
    pub(super) fn judged(&mut self, r: usize, reply: &[u8]) -> Result<(), Abort> {
        let Some(check) = self.plan.verdict_in(r) else { return Ok(()) };
        let expected = negated(&self.plan.rings_in(r), &reply[reply.len() - self.plan.tail(r)..])?;
        let passes = hash::same(&expected, &self.kept) | !self.holds(self.plan.checks[check].rule);
        self.kept.zeroize();
        if passes { Ok(()) } else { Err(Abort::Test) }
    }
}
