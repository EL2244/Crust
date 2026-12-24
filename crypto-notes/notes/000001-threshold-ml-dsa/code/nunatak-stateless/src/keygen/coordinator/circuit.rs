//! Part B at the coordinator: windows, the two rounds of products, the check, the openings and final signatures.
use super::*;

impl Coordinator {
    /// The windows of one round that go with a request: the present ones if points are asked for, else none.
    pub(super) fn windows_sent(&self, round: usize, with: bool) -> Vec<Window> {
        if with { self.circuit.windows[round].clone() } else { Vec::new() }
    }

    /// Windows of both rounds, in order.
    pub(super) fn all_windows(&self) -> Vec<Window> {
        let mut w = self.circuit.windows[0].clone();
        w.extend_from_slice(&self.circuit.windows[1]);
        w
    }

    /// Whether a party's points are still needed to open a round of products.
    pub(super) fn points_due(&self, round: usize, j: usize) -> bool {
        let c = &self.circuit;
        !c.stands[round] && member(&c.windows[round], j) && c.points[round][j].is_none()
    }

    /// Keeps the first points that a party sent for the present windows.
    pub(super) fn keep_points(&mut self, round: usize, j: usize, with: bool, points: Vec<Vec<u32>>) {
        if with && self.points_due(round, j) {
            self.circuit.points[round][j] = Some(points);
            self.moved = true;
        }
    }

    /// Signs the certificate, unless the coordinator holds one or Q commits. False if its signature fails a test.
    fn certify(&mut self) -> bool {
        if self.chosen.certificate.is_none() && !self.chosen.bound {
            let accepts = first_signatures(&self.chosen.accepts, QUORUM);
            match Certificate::make(&self.pi, &self.lambda, accepts, &self.key, &self.secret) {
                Ok(c) => self.chosen.certificate = Some(Box::new(c)),
                Err(_) => return false,
            }
        }
        true
    }

    /// Opens a round of products once all its points are in. Other squares than before void the cubes, and other
    /// values close the open requests. The first opening waits for the certificate, since a party with no mark does
    /// not commit without it, and a calm run does not ask Commit again.
    pub(super) fn open_round(&mut self, round: usize) {
        let mut ready = !self.circuit.stands[round] && !self.circuit.windows[round].is_empty();
        for j in 0..PARTIES {
            ready = ready && !self.points_due(round, j);
        }
        if !ready || (round == 1 && !self.circuit.stands[0]) {
            return;
        }
        if !self.certify() {
            return;
        }
        let opened = open_all(&self.circuit.windows[round], &self.circuit.points[round]);
        let other = opened != self.circuit.opened[round];
        if other && !self.circuit.opened[round].is_empty() {
            self.open = [[false; SLOTS]; 4];
        }
        if other && round == 0 {
            self.drop_round(1);
            self.circuit.opened[1] = Vec::new();
            self.cap_levels(ACCEPTED);
        }
        self.circuit.opened[round] = opened;
        self.circuit.stands[round] = true;
        self.chosen.shown = true;
    }

    /// The certificate that goes with a request of the commit: none once Q commits are in.
    pub(super) fn certificate_sent(&self) -> Option<Box<Certificate>> {
        if signers(&self.chosen.commits) >= COMMITS { None } else { self.chosen.certificate.clone() }
    }

    /// Drops the windows and points of a round, and the check that rests on them.
    pub(super) fn drop_round(&mut self, round: usize) {
        self.circuit.windows[round] = Vec::new();
        self.circuit.points[round] = [None, None, None, None];
        self.circuit.stands[round] = false;
        self.circuit.check = Check::default();
        self.cap_levels(COMMITTED);
    }

    /// Whether two parties have items for each other, so that each can hold the pair key. Windows of the squares go
    /// with the items; for windows of the cubes alone, both items were handed on before.
    pub(super) fn paired(&self, a: usize, b: usize, cubes: bool) -> bool {
        let handed = !self.dealt.unseen[a][b] && !self.dealt.unseen[b][a];
        !self.dealt.items[a][b].is_empty() && !self.dealt.items[b][a].is_empty() && (handed || !cubes)
    }

    /// Whether a party has left open a request of the products or their check that is still due: its next step, or
    /// a signature for which another party waits. A request on a view that was dropped does not count.
    pub(super) fn late(&self, j: usize) -> bool {
        let step = match self.next_step(j) {
            Some(ask) => self.open[j][slot(ask)],
            None => false,
        };
        step || (self.open[j][slot(Ask::Sign)] && self.signature_due(j))
    }

    /// Whether a party is asked for its marks, its hello or a first dealing, and so for no step of the products.
    pub(super) fn held_up(&self, j: usize) -> bool {
        self.marks_due[j] || self.dealt.hello_due[j] || self.dealt.headers[j].is_none()
    }

    /// Whether a party may enter windows: it is not named, late or held up. For the squares it is not known to lack
    /// bytes; for the cubes alone it accepted the list.
    pub(super) fn may_enter(&self, j: usize, cubes: bool) -> bool {
        self.has_bytes(j, cubes) && !self.named[j] && !self.late(j) && !self.held_up(j)
    }

    /// Whether a party accepted the list or, for the squares, is not known to lack bytes.
    fn has_bytes(&self, j: usize, cubes: bool) -> bool {
        self.level[j] >= ACCEPTED || (!cubes && !self.chosen.missing[j])
    }

    /// The misses of all parties but one, or of all four, if they may all enter windows and are paired.
    pub(super) fn misses_without(&self, left_out: usize, cubes: bool) -> Option<usize> {
        let mut ok = true;
        let mut sum = 0;
        for a in 0..PARTIES {
            if a != left_out {
                ok = ok && self.may_enter(a, cubes);
                sum += self.misses[a];
                for b in 0..a {
                    ok = ok && (b == left_out || self.paired(a, b, cubes));
                }
            }
        }
        if ok { Some(sum) } else { None }
    }

    /// The parties of new windows: all four if none has missed a request, else the three that missed least, so that
    /// a party that answers now and then is left out in the end.
    pub(super) fn choose(&self, cubes: bool) -> Option<[bool; 4]> {
        let mut parties = [true; 4];
        if self.misses_without(PARTIES, cubes) == Some(0) {
            return Some(parties);
        }
        let mut best = None;
        let mut least = usize::MAX;
        for x in 0..PARTIES {
            if let Some(sum) = self.misses_without(x, cubes)
                && sum <= least
            {
                least = sum;
                best = Some(x);
            }
        }
        match best {
            Some(x) => {
                parties[x] = false;
                Some(parties)
            }
            None => None,
        }
    }

    /// Whether the run waits in a round's windows for a party that is named, late, held up, shown its steps again or
    /// short of bytes: for its points, for its proof, or, after a round that brought nothing new, for its signature.
    pub(super) fn stuck(&self, round: usize, m: usize, idle: bool) -> bool {
        let c = &self.circuit;
        let behind = self.level[m] < self.best[m] || (self.level[m] == NEW && self.chosen.missing[m]);
        let out = self.named[m] || self.late(m) || self.held_up(m) || behind;
        if !out || !member(&c.windows[round], m) {
            return false;
        }
        let points = self.points_due(round, m) && (round == 0 || c.stands[0]);
        let proof = c.check.proofs[m].is_none() && (self.named[m] || (c.stands[0] && c.stands[1]));
        points || proof || (idle && self.signature_due(m))
    }

    /// Cuts the windows that are due: at the start of a round, or without a party for which the run waits.
    pub(super) fn mend_windows(&mut self, idle: bool) {
        let mut bad = [false; 2];
        for m in 0..PARTIES {
            bad[0] = bad[0] || self.stuck(0, m, idle);
            bad[1] = bad[1] || self.stuck(1, m, idle);
        }
        let whole = bad[0] || self.circuit.windows[0].is_empty() || (bad[1] && self.circuit.trusted);
        let cubes = self.circuit.stands[0] && (bad[1] || self.circuit.windows[1].is_empty());
        if !whole
            && cubes
            && let Some(parties) = self.choose(true)
        {
            self.drop_round(1);
            self.circuit.windows[1] = cut(&parties, 1);
            self.close_requests(&parties);
            self.counts.repeats += bad[1] as usize;
            return;
        }
        if (whole || cubes)
            && let Some(parties) = self.choose(false)
        {
            self.cut_anew(&parties);
            self.counts.repeats += (bad[0] || bad[1]) as usize;
        }
    }

    /// Cuts the windows of the squares over these parties. The cubes stay if their windows hold these parties alone.
    /// After a passed check both opened vectors are true, so both rounds are cut and no points are asked for.
    pub(super) fn cut_anew(&mut self, parties: &[bool; 4]) {
        let trusted = self.circuit.trusted;
        let mut outside = trusted;
        for j in 0..PARTIES {
            outside = outside || (!parties[j] && member(&self.circuit.windows[1], j));
        }
        self.drop_round(0);
        if outside {
            self.drop_round(1);
        }
        self.circuit.windows[0] = cut(parties, 0);
        self.close_requests(parties);
        if trusted {
            self.circuit.windows[1] = cut(parties, 1);
            self.circuit.stands = [true; 2];
            self.circuit.bare = true;
        }
    }

    /// Closes the open requests of parties that enter new windows. These requests belong to earlier windows, and
    /// would count against a party before it is asked again.
    pub(super) fn close_requests(&mut self, parties: &[bool; 4]) {
        for j in 0..PARTIES {
            if parties[j] {
                self.open[j] = [false; SLOTS];
            }
        }
    }

    /// Takes the points of the cubes if they fit the windows that were sent, with the commit if the party gave one.
    pub(super) fn take_commit(
        &mut self,
        j: usize,
        with: bool,
        sig: Option<Vec<u8>>,
        points: Vec<Vec<u32>>,
    ) -> bool {
        let valid = match &sig {
            Some(s) => signed(&self.ids, &self.pi, j, b"commit", &self.lambda, s),
            None => true,
        };
        if !valid || !shaped(&self.windows_sent(1, with), j, &points) {
            return false;
        }
        if sig.is_some() {
            self.chosen.commits[j] = sig;
        }
        self.keep_points(1, j, with, points);
        self.reach(j, COMMITTED);
        true
    }

    /// The view after the first count opened vectors: the squares, the cubes under masks, the cubes with v, and t.
    pub(super) fn view_after(&self, count: usize) -> View {
        let c = &self.circuit;
        let mut v = key::first_view(&seeds::first_digest(&self.pi, &self.lambda), 0);
        for k in 0..count {
            v = match k {
                0 | 1 => key::next_view(&v, &c.opened[k]),
                2 => key::next_view(&v, &c.o3),
                _ => key::next_view(&v, &c.tee),
            };
        }
        v
    }

    /// The check's context and gamma.
    pub(super) fn check_context(&self) -> (View, Fq16) {
        engine::gamma(&self.view_after(2), &self.all_windows())
    }

    /// The points that a party sent for each window of both rounds, empty where it is not in the window.
    pub(super) fn sent_by(&self, h: usize) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        for round in 0..2 {
            let mut seen = 0;
            for k in 0..self.circuit.windows[round].len() {
                match &self.circuit.points[round][h] {
                    Some(p) if self.circuit.windows[round][k].has(h) && seen < p.len() => {
                        out.push(p[seen].clone());
                        seen += 1;
                    }
                    _ => out.push(Vec::new()),
                }
            }
        }
        out
    }

    /// Whether a party is in some window, and so proves its claims.
    pub(super) fn prover(&self, h: usize) -> bool {
        member(&self.circuit.windows[0], h) || member(&self.circuit.windows[1], h)
    }

    /// The provers, in increasing order.
    pub(super) fn provers(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for h in 0..PARTIES {
            if self.prover(h) {
                out.push(h);
            }
        }
        out
    }

    /// Whether each prover's proof is in.
    pub(super) fn all_proofs(&self) -> bool {
        let mut all = self.circuit.stands[0] && self.circuit.stands[1];
        for h in 0..PARTIES {
            all = all && (!self.prover(h) || self.circuit.check.proofs[h].is_some());
        }
        all
    }

    /// Takes a prover's proof if it has the length that the windows fix and is the one that it gave before, if any.
    /// Names a prover whose sum differs from the points that it sent. A party outside the windows only takes the view.
    pub(super) fn take_proof(&mut self, j: usize, proof: Proof, tags: Tags) -> bool {
        if self.prover(j) {
            let windows = self.all_windows();
            let other = match &self.circuit.check.proofs[j] {
                Some((old, _)) => *old != proof,
                None => false,
            };
            if other || proof.rounds.len() != 2 * engine::levels(&windows, j) + 2 {
                return false;
            }
            let (_, gamma) = self.check_context();
            if !self.circuit.bare && engine::nu_of(j, &gamma, &windows, &self.sent_by(j)) != proof.nu {
                self.name(j);
                return true;
            }
            self.circuit.check.proofs[j] = Some((proof, tags));
        }
        self.reach(j, PROVED);
        true
    }

    /// A party's request of the ends: each prover's proof, its MAC for the party and its signature if any.
    pub(super) fn ends_request(&self, j: usize) -> Request {
        let mut proofs = Vec::new();
        for h in 0..PARTIES {
            if let Some((p, t)) = &self.circuit.check.proofs[h] {
                proofs.push((h, p.clone(), t[j], self.circuit.check.sigs[h].clone()));
            }
        }
        Request::Ends { proofs }
    }

    /// Notes that a party gave its ends (0), its cubes (1) or its t (2) with the MACs of all parts that it holds.
    pub(super) fn given_again(&mut self, j: usize, step: usize) {
        self.moved = self.moved || self.circuit.check.again[j][step];
        self.circuit.check.again[j][step] = false;
    }

    /// Takes a party's ends if they have the length that the provers fix.
    pub(super) fn take_ends(&mut self, j: usize, ends: Vec<u32>, tags: Tags) -> bool {
        if ends.len() != END_VALUES * self.provers().len() {
            return false;
        }
        self.circuit.check.ends[j] = Some((ends, tags));
        self.given_again(j, 0);
        self.reach(j, ENDED);
        true
    }

    /// Takes a complaint of MACs if it names other provers alone, none of whose signatures was shown.
    pub(super) fn take_complain(&mut self, j: usize, provers: &[usize]) -> bool {
        let mut ok = !provers.is_empty();
        for k in 0..provers.len() {
            let h = provers[k];
            ok = ok && h != j && self.prover(h) && self.circuit.check.sigs[h].is_none();
        }
        if !ok {
            return false;
        }
        for k in 0..provers.len() {
            self.circuit.check.waits[j][provers[k]] = true;
        }
        self.moved = true;
        true
    }

    /// Whether a party waits for the signature of a prover of whose MAC it complained.
    pub(super) fn waits(&self, j: usize) -> bool {
        let mut waits = false;
        for h in 0..PARTIES {
            waits = waits || (self.circuit.check.waits[j][h] && self.circuit.check.sigs[h].is_none());
        }
        waits
    }

    /// Whether some party that is not named waits for this prover's signature.
    pub(super) fn signature_due(&self, h: usize) -> bool {
        let mut due = false;
        for j in 0..PARTIES {
            due = due || (self.circuit.check.waits[j][h] && !self.named[j]);
        }
        due && self.circuit.check.sigs[h].is_none()
    }

    /// Takes a prover's signature on the proof that it gave.
    pub(super) fn take_signature(&mut self, h: usize, sig: Vec<u8>) -> bool {
        let mut bytes = Vec::new();
        match &self.circuit.check.proofs[h] {
            Some((p, _)) => p.put(&mut bytes),
            None => return false,
        }
        let (ctx, _) = self.check_context();
        let body = Code::new().fixed(&ctx).string(&bytes).bytes;
        if !signed(&self.ids, &self.pi, h, b"proof", &body, &sig) {
            return false;
        }
        self.circuit.check.sigs[h] = Some(sig);
        self.moved = true;
        true
    }

    /// Names the parties whose vectors miss the line that three vectors fit, and gives the line's two parties.
    pub(super) fn name_off_line(
        &mut self,
        vectors: &[Option<Vec<u32>>; 4],
    ) -> Option<([usize; 2], [bool; 4])> {
        let found = engine::fit(vectors);
        if let Some((_, met)) = found {
            for j in 0..PARTIES {
                if vectors[j].is_some() && !met[j] {
                    self.name(j);
                }
            }
        }
        found
    }

    /// Weighs the ends once three fit a line: the check passes, or the provers whose proofs fail are named and
    /// their proofs dropped, so that the windows are cut without them.
    pub(super) fn weigh_check(&mut self) {
        let vectors = values_of(&self.circuit.check.ends);
        if self.name_off_line(&vectors).is_none() || self.circuit.check.passed {
            return;
        }
        match engine::failed(&self.provers(), &vectors) {
            Some(bad) if bad.is_empty() => {
                self.circuit.check.passed = true;
                self.circuit.trusted = true;
            }
            Some(bad) => {
                for k in 0..bad.len() {
                    self.name(bad[k]);
                }
                self.circuit.check = Check::default();
                self.cap_levels(COMMITTED);
            }
            None => {}
        }
    }

    /// A party's request of the cubes: Q commits, and the other parties' ends with their MACs for it.
    pub(super) fn cubes_request(&self, j: usize) -> Request {
        let mut ends = Vec::new();
        for i in 0..PARTIES {
            if let Some((e, t)) = &self.circuit.check.ends[i]
                && i != j
            {
                ends.push((i, e.clone(), t[j]));
            }
        }
        Request::Cubes { commits: first_signatures(&self.chosen.commits, COMMITS), ends }
    }

    /// Takes a party's vector of the cubes and v (0) or of t (1) if it has the length of its step. A vector on a line
    /// of three is true, so a party that gives other values after it is named, and its first vector stays.
    pub(super) fn take_vector(&mut self, j: usize, step: usize, values: Vec<u32>, tags: Tags) -> bool {
        let length = if step == 0 { VALUES + RHO_VALUES } else { COMMIT_LEN };
        if values.len() != length {
            return false;
        }
        let kept = if step == 0 { &self.circuit.cubes[j] } else { &self.circuit.tees[j] };
        let other = match kept {
            Some((old, _)) => *old != values,
            None => false,
        };
        if other && self.circuit.on_line[step][j] {
            self.name(j);
            return true;
        }
        self.given_again(j, 1 + step);
        if step == 0 {
            self.circuit.cubes[j] = Some((values, tags));
            self.reach(j, CUBED);
        } else {
            self.circuit.tees[j] = Some((values, tags));
            self.reach(j, KEYED);
        }
        true
    }

    /// Decodes an opening: a line through two parties' vectors that meets at least three; names the others.
    pub(super) fn weigh_opening(&mut self, step: usize) {
        let vectors = if step == 0 { values_of(&self.circuit.cubes) } else { values_of(&self.circuit.tees) };
        let (pair, met) = match self.name_off_line(&vectors) {
            Some(found) => found,
            None => return,
        };
        self.circuit.on_line[step] = met;
        if let (Some(x), Some(y)) = (&vectors[pair[0]], &vectors[pair[1]]) {
            let value = engine::interpolate(&pair, &[&x[..], &y[..]], 0);
            if step == 0 { self.circuit.o3 = value } else { self.circuit.tee = value }
        }
    }

    /// A party's request after an opening: another party's vector on the line, and all MACs for the party.
    pub(super) fn opening_request(&self, j: usize, step: usize) -> Option<Request> {
        let vectors = if step == 0 { &self.circuit.cubes } else { &self.circuit.tees };
        let mut tags = [[0u8; 32]; 4];
        let mut other = None;
        for i in 0..PARTIES {
            if let Some((v, t)) = &vectors[i] {
                tags[i] = t[j];
                if i != j && other.is_none() && self.circuit.on_line[step][i] {
                    other = Some((i, v.clone()));
                }
            }
        }
        match other {
            Some(vector) if step == 0 => Some(Request::Key { vector, tags }),
            Some(vector) => Some(Request::Final { vector, tags }),
            None => None,
        }
    }

    /// The four opened vectors.
    pub(super) fn replies(&self) -> Vec<Vec<u32>> {
        let c = &self.circuit;
        vec![c.opened[0].clone(), c.opened[1].clone(), c.o3.clone(), c.tee.clone()]
    }

    /// Whether a party's final signature holds on the key that the list and the four opened vectors give.
    pub(super) fn final_holds(&self, j: usize, sig: &[u8]) -> bool {
        match crate::keygen::ending(&self.pi, &self.lambda, &self.replies()) {
            Some((_, body)) => signed(&self.ids, &self.pi, j, b"final", &body, sig),
            None => false,
        }
    }

    /// Takes a final signature, and the key tags given with it. A party that was repaired stored all parts
    /// that it was handed.
    pub(super) fn take_final(&mut self, j: usize, sig: Vec<u8>, given: Vec<Given>, repaired: bool) -> bool {
        if !self.final_holds(j, &sig) {
            return false;
        }
        self.circuit.finals[j] = Some(sig);
        if repaired {
            self.chosen.holders[j] = true;
            self.dealt.unseen[j] = [false; 4];
        }
        self.keep_all_given(j, &given);
        self.reach(j, SIGNED);
        true
    }
}
