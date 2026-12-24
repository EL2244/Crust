//! Key generation with no trusted party for the stateless signer of four parties (proofs/stateless-keygen.md,
//! section 2; specification, section 14), through an untrusted coordinator, with one party of four corrupt.
//!
//! Part A gives each set of three parties a seed and each pair a pair key ([seeds]): hellos with ML-KEM keys,
//! dealings of contributions under signed tables, a list of f + 1 dealers named by the coordinator, accepts,
//! complaints that anyone can judge, and forwards among holders. Part B makes the key on the arithmetic engine under
//! kd_0 ([key], [crate::engine]): two rounds of masked products, one check, the opening of the cubes gated by the
//! check and by Q commits of the list, and the opening of t. Each party then signs kd with the hash of rho and t,
//! computes its three pieces of s from its seeds and the public replies, and gives key tags to the parties whose
//! pieces it holds. The party ends with stored keys in the long form of [crate::keys].
//!
//! A party is a value with calls from bytes to bytes ([Party::answer]). Its randomness is its purpose seed. It keeps
//! in memory one view of part B, which any request may drop, and on its disk ([Disk], which the caller writes after
//! each call and before the reply leaves) all that must outlast a restart. [Party::restore] reads the disk back and
//! tests it. If a write fails, the caller sends nothing and restores the party from the last write.
//!
//! Rounds in calm: 1 hello; 2 deal; 3 list, accept and the squares; 4 certificate, commit and the cubes; 5 and 6 the
//! check; 7 the opening of the cubes and v; 8 the opening of t; 9 the final signature and the key tags; then a last
//! delivery of the final signatures and the key tags.
#[cfg(feature = "cheat")]
mod cheat;
pub mod coordinator;
pub mod disk;
pub mod key;
pub mod published;
pub mod seeds;
pub mod wire;

use crate::Abort;
use crate::bytes::Code;
use crate::code::same;
use crate::engine::{self, Product, Proof, Window};
use crate::ext;
use crate::extension::Fq16;
use crate::keys::Keys;
use crate::oracle::{Key, View, mac};
use crate::params::{COMMIT_LEN, PARTIES};
use crate::tags::Tag;
#[cfg(feature = "cheat")]
pub use cheat::{Lie, Step};
pub use disk::Disk;
use disk::{Committed, Last, Marked};
use key::{Factors, Opening, VALUES};
use mldsa::ring::add;
use mldsa::{PublicKey, Set};
pub use published::Published;
use seeds::{
    Bytes, COMMITS, Certificate, DRAWS, Dealing, FAULTS, Gathered, Held, Hello, Listed, Own, Part, Purpose,
    QUORUM, enough, sign, signed,
};
use wire::{Delivery, Given, Reply, Request, Signatures, Tags};
use zeroize::{Zeroize, Zeroizing};

/// Bytes of the stack that a call clears when it ends. Deeper frames are those of mldsa, which clear themselves or
/// hold public values.
const STACK: usize = 1 << 18;

/// What a party derives from one list.
struct Run {
    list: Listed,
    lambda: View,
    held: Box<Held>,
    kd0: View,
    seeds: [Key; 4],
    pair: [Option<Key>; 4],
    v0: View,
    products: Vec<Product>,
    o1: Vec<u32>,
    v1: View,
    o2: Vec<u32>,
    v2: View,
    windows: Vec<Window>,
    ctx: View,
    gamma: Fq16,
    proof: Option<Proof>,
    provers: Vec<usize>,
    proofs: Vec<Proof>,
    ends: Vec<u32>,
    vector: Vec<u32>,
    o3: Vec<u32>,
    v3: View,
    factors: Option<Factors>,
    rho: [u8; 32],
    t_vector: Vec<u32>,
    #[cfg(feature = "cheat")]
    shifted: [bool; 3],
}

/// Zeroes the places of pair keys, the empty ones too, since these can hold stale bytes.
fn wipe_pair(pair: &mut [Option<Key>; 4]) {
    pair.zeroize();
}

impl Drop for Run {
    fn drop(&mut self) {
        self.seeds.zeroize();
        wipe_pair(&mut self.pair);
        for k in 0..self.products.len() {
            self.products[k].x.zeroize();
            self.products[k].y.zeroize();
            self.products[k].mask.zeroize();
            self.products[k].zero.zeroize();
        }
    }
}

/// What a party derives from its final state.
struct Done {
    kd: View,
    kd0: View,
    /// What final signatures cover.
    body: Vec<u8>,
    pk: Vec<u8>,
    t0: Vec<i32>,
    pieces: [Vec<u32>; 4],
    seeds: [Key; 4],
    pair: [Option<Key>; 4],
    names: [View; 4],
    cookie: Key,
}

impl Drop for Done {
    fn drop(&mut self) {
        for j in 0..PARTIES {
            self.pieces[j].zeroize();
        }
        self.seeds.zeroize();
        wipe_pair(&mut self.pair);
        self.cookie.zeroize();
    }
}

/// A party of key generation.
pub struct Party {
    me: usize,
    ids: [Vec<u8>; 4],
    purpose: View,
    sk: Vec<u8>,
    disk: Box<Disk>,
    served: [Vec<View>; 4],
    run: Option<Box<Run>>,
    done: Option<Box<Done>>,
    #[cfg(feature = "cheat")]
    lies: cheat::Lies,
}

impl Drop for Party {
    fn drop(&mut self) {
        self.sk.zeroize();
    }
}

/// The parties in some window, in increasing order: the provers of the check.
fn provers_of(windows: &[Window]) -> Vec<usize> {
    let mut seen = [false; 4];
    for k in 0..windows.len() {
        for e in 0..3 {
            seen[windows[k].parties[e]] = true;
        }
    }
    let mut out = Vec::new();
    for i in 0..PARTIES {
        if seen[i] {
            out.push(i);
        }
    }
    out
}

/// The bytes of a proof, which MACs and signatures cover.
fn proof_bytes(p: &Proof) -> Vec<u8> {
    let mut out = Vec::new();
    p.put(&mut out);
    out
}

/// Points of a party for the windows of one segment that hold it, in order; Abort::Malformed for a window of another
/// segment or out of range.
fn window_points(p: &Product, me: usize, windows: &[Window], segment: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let mut out = Vec::new();
    for k in 0..windows.len() {
        let w = windows[k];
        let distinct =
            w.parties[0] != w.parties[1] && w.parties[0] != w.parties[2] && w.parties[1] != w.parties[2];
        let fits = w.segment == segment && w.lo < w.hi && w.hi <= VALUES && distinct;
        if !fits || w.parties[0] >= PARTIES || w.parties[1] >= PARTIES || w.parties[2] >= PARTIES {
            return Err(Abort::Malformed);
        }
        if w.parties[0] == me || w.parties[1] == me || w.parties[2] == me {
            out.push(engine::points(p, me, w.lo, w.hi));
        }
    }
    Ok(out)
}

/// Whether a reply inside a whole request lets the party take the next step.
fn goes_on(reply: &Reply) -> bool {
    matches!(
        reply,
        Reply::Accept { .. }
            | Reply::Commit { .. }
            | Reply::Proof { .. }
            | Reply::Ends { .. }
            | Reply::Vector { .. }
    )
}

impl Party {
    /// Party me on a disk. Abort::Key unless this code serves the purpose, the secret is party me's, and the disk is
    /// of this version, purpose and party.
    fn on(me: usize, purpose: &Purpose, identity_sk: &[u8], disk: Box<Disk>) -> Result<Party, Abort> {
        if me >= PARTIES || !purpose.well_formed() {
            return Err(Abort::Key);
        }
        match ext::secret_hash(identity_sk) {
            Some(tr) if tr == ext::identity_hash(&purpose.identities[me]) => {}
            _ => return Err(Abort::Key),
        }
        let pi = purpose.digest();
        if disk.rules != purpose.rules || disk.purpose != pi || disk.me != me {
            return Err(Abort::Key);
        }
        Ok(Party {
            me,
            ids: purpose.identities.clone(),
            purpose: pi,
            sk: identity_sk.to_vec(),
            disk,
            served: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            run: None,
            done: None,
            #[cfg(feature = "cheat")]
            lies: cheat::Lies::default(),
        })
    }

    /// Party me with the purpose seed of a draw number, from fresh bytes.
    fn drawn(
        me: usize,
        purpose: &Purpose,
        identity_sk: &[u8],
        draw: u8,
        fresh: &[u8; 32],
    ) -> Result<Party, Abort> {
        let pi = purpose.digest();
        let mut sigma = seeds::purpose_seed(identity_sk, &pi, draw, fresh);
        let disk = Disk::start(purpose.rules, &pi, me, draw, draw > 0, &sigma);
        sigma.zeroize();
        Party::on(me, purpose, identity_sk, Box::new(disk))
    }

    /// Party me of a purpose at its first draw, with its identity secret and 32 fresh bytes. The caller calls this
    /// only while no reply has left under the purpose. Before the first request it erases each disk of an earlier such
    /// call and writes this one. Abort::Key if the purpose names another version of the rules or is not well formed,
    /// or the secret is not party me's.
    pub fn new(me: usize, purpose: &Purpose, identity_sk: &[u8], fresh: &[u8; 32]) -> Result<Party, Abort> {
        ct::wiped!(STACK, { Party::drawn(me, purpose, identity_sk, 0, fresh) })
    }

    /// Party me after the loss of its purpose seed, with a new one under a draw number from 1 to D - 1, which the
    /// caller takes above all earlier ones. It signs no accept or commit until a repair gives it a final state, and
    /// then takes the steps of that state's list alone.
    pub fn redraw(
        me: usize,
        purpose: &Purpose,
        identity_sk: &[u8],
        draw: u8,
        fresh: &[u8; 32],
    ) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if draw == 0 || draw >= DRAWS {
                return Err(Abort::Key);
            }
            Party::drawn(me, purpose, identity_sk, draw, fresh)
        })
    }

    /// Party me after the loss of its other writes, from the head of its disk alone: for a disk that
    /// [Party::restore] refuses, or that may be older than the last write. It notes the loss, which bans it as after
    /// [Party::redraw], and the caller writes its disk at once.
    pub fn after_loss(me: usize, purpose: &Purpose, identity_sk: &[u8], disk: &[u8]) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            let mut head = Disk::head(disk)?;
            head.lost = true;
            Party::on(me, purpose, identity_sk, head)
        })
    }

    /// Party me after a restart, from the bytes of its last write. Abort::Key unless they are whole, are of this
    /// version, purpose and party, and hold only values that pass their tests again: so a party forwards, signs and
    /// stores nothing on a value that changed at rest. What it held in memory is gone, so it opens nothing until its
    /// check passes anew.
    pub fn restore(me: usize, purpose: &Purpose, identity_sk: &[u8], disk: &[u8]) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            let mut p = Party::on(me, purpose, identity_sk, Disk::decode(disk)?)?;
            if !p.disk.sound(&p.ids) {
                return Err(Abort::Key);
            }
            if let (Some(c), Some(last)) = (&p.disk.committed, &p.disk.last) {
                let done = match rebuild(&p.disk, &c.list, &c.bytes, &last.replies) {
                    Ok(done) if last.sound(&p.ids, &p.purpose, me, &done.kd, &done.body) => done,
                    _ => return Err(Abort::Key),
                };
                p.done = Some(Box::new(done));
            }
            Ok(p)
        })
    }

    /// Names a coordinator by its identity public key, as the callers approve it. Only a named coordinator's
    /// certificate makes a mark, and a name stays for good. Abort::Key on a key of another length, or past
    /// [disk::NAMED] names.
    pub fn name_coordinator(&mut self, key: &[u8]) -> Result<(), Abort> {
        let name = ext::identity_hash(key);
        if key.len() != ext::ID_PK_LEN {
            return Err(Abort::Key);
        }
        if !self.disk.named.contains(&name) {
            if self.disk.named.len() >= disk::NAMED {
                return Err(Abort::Key);
            }
            self.disk.named.push(name);
        }
        Ok(())
    }

    /// Whether the party is bound to another list than this one.
    fn elsewhere(&self, lambda: &View) -> bool {
        match self.disk.bound() {
            Some(b) => b != *lambda,
            None => false,
        }
    }

    /// The party's stored keys once a last delivery has ended, with each pair key and set of key tags that came
    /// later. The caller asks after each call, and if the keys changed, builds a new signer on them.
    pub fn stored(&self) -> Option<Zeroizing<Vec<u8>>> {
        ct::wiped!(STACK, {
            let done = self.done.as_ref()?;
            let last = self.disk.last.as_ref()?;
            if !last.finished {
                return None;
            }
            match keys_of(&self.disk, done, &last.tags) {
                Ok(k) => Some(k.encode()),
                Err(_) => None,
            }
        })
    }

    /// The key with the final signatures that the party holds, for a reader outside the committee.
    pub fn published(&self) -> Option<Published> {
        let done = self.done.as_ref()?;
        let last = self.disk.last.as_ref()?;
        Some(Published::of(&done.kd, &last.replies, &last.finals))
    }

    /// What the party keeps on disk; [Disk::encode] gives the bytes to write.
    pub fn disk(&self) -> &Disk {
        &self.disk
    }

    /// Answers one request with its reply, as bytes that name the digest of the request with its stamp, so that the
    /// coordinator can tell a late or an old answer from the answer to its own request. Anyone may send the request.
    pub fn answer(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let req = Request::decode(request)?;
            #[cfg(feature = "cheat")]
            if self.lies.mute(&req) {
                return Err(Abort::Order);
            }
            let reply = match req {
                Request::At { at, request } => {
                    self.on_view(&request, &at)?;
                    self.step(*request)?
                }
                Request::Whole(steps) => self.whole(steps)?,
                other => self.step(other)?,
            };
            Ok(reply.named(&wire::answers(&self.purpose, self.me, request)))
        })
    }

    /// The steps of a whole request in order, as if each had come alone. The reply is that of the last step, or of
    /// the first step that complains, lacks bytes or shows commits on another list.
    fn whole(&mut self, steps: Vec<Request>) -> Result<Reply, Abort> {
        let mut reply = Err(Abort::Malformed);
        for step in steps {
            let r = self.step(step)?;
            if !goes_on(&r) {
                return Ok(r);
            }
            reply = Ok(r);
        }
        reply
    }

    /// The reply to a single step.
    fn step(&mut self, req: Request) -> Result<Reply, Abort> {
        match req {
            Request::Start => {
                let d = &self.disk;
                Ok(Reply::Hello(Hello::make(self.me, d.draw, &d.sigma, &self.sk, &self.ids, &self.purpose)?))
            }
            Request::Hellos(h) => Ok(Reply::Deal(self.deal(&h)?)),
            Request::List { list, deals, forwards, windows } => {
                self.accept(list, &deals, &forwards, &windows)
            }
            Request::Forward { list, hello } => self.forward(&list, &hello),
            Request::Commit { certificate, opened, windows } => self.commit(certificate, opened, &windows),
            Request::Prove { opened, windows } => self.prove(opened, windows),
            Request::Ends { proofs } => self.ends(&proofs),
            Request::SignProof => self.sign_proof(),
            Request::Cubes { commits, ends } => self.cubes(commits, &ends),
            Request::Key { vector, tags } => self.open_key(&vector, &tags),
            Request::Final { vector, tags } => self.finals(&vector, &tags),
            Request::Tags { to, about } => self.tags_in_full(to, about),
            Request::Repair { list, deals, forwards, replies, finals, commits } => {
                self.repair(list, &deals, &forwards, replies, &finals, commits)
            }
            Request::PairWith { header, item } => self.pair_with(&header, &item),
            Request::Marks => Ok(self.marks()),
            Request::At { .. } | Request::Whole(_) => Err(Abort::Malformed),
        }
    }

    /// Step 2: a dealing to the valid hellos shown, each peer's hello once, and at most D of a peer since it started.
    fn deal(&mut self, hellos: &[Hello]) -> Result<Dealing, Abort> {
        let mut seen = [false; 4];
        for k in 0..hellos.len() {
            if seen[hellos[k].from] {
                return Err(Abort::Order);
            }
            seen[hellos[k].from] = true;
        }
        let mut chosen = Vec::new();
        for k in 0..hellos.len() {
            let h = &hellos[k];
            if h.from != self.me && h.valid(&self.ids, &self.purpose) && self.serve(h) {
                chosen.push(h.clone());
            }
        }
        #[cfg(feature = "cheat")]
        let chosen = self.lies.hellos(chosen);
        let d = Dealing::make(
            self.me,
            self.disk.draw,
            &self.disk.sigma,
            &self.sk,
            &self.ids,
            &self.purpose,
            &chosen,
        )?;
        #[cfg(feature = "cheat")]
        let d = self.lies.deal(d, &self.sk, &self.ids, &self.purpose)?;
        Ok(d)
    }

    /// Whether the party may serve a hello: it has served it before, or fewer than D hellos of that peer.
    fn serve(&mut self, h: &Hello) -> bool {
        let d = h.digest();
        let list = &mut self.served[h.from];
        let mut known = false;
        for k in 0..list.len() {
            known = known || list[k] == d;
        }
        if known {
            return true;
        }
        if list.len() >= DRAWS as usize {
            return false;
        }
        list.push(d);
        true
    }

    /// Steps 3 and 4 with the squares: accepts the list if it holds all its contributions, and sends its points. A
    /// party that is bound to another list shows its commits.
    fn accept(
        &mut self,
        list: Listed,
        deals: &[(seeds::Header, seeds::Item)],
        fwds: &[seeds::Forward],
        windows: &[Window],
    ) -> Result<Reply, Abort> {
        if !seeds::list_valid(&self.ids, &self.purpose, &list) {
            return Err(Abort::Order);
        }
        if !windows_fit(windows, 0) {
            return Err(Abort::Malformed);
        }
        if self.elsewhere(&seeds::list_digest(&self.purpose, &list)) {
            return Ok(self.marks());
        }
        let found = self.gather(&list, deals, fwds, self.prior_bytes());
        if found.ready() && self.banned() {
            return Err(Abort::Order);
        }
        let held = match self.keep(found) {
            Ok(h) => h,
            Err(reply) => return Ok(*reply),
        };
        #[cfg(feature = "cheat")]
        if let Some(c) = self.lies.complaint(&self.disk, &list, deals) {
            return Ok(Reply::Complaint(Box::new(c)));
        }
        self.take_list(list, held);
        let me = self.me;
        #[cfg(feature = "cheat")]
        {
            let lies = self.lies.clone();
            let run = self.run_mut()?;
            lies.share(1, me, windows, &mut run.products[0], &mut run.shifted[1]);
        }
        let run = self.run_ref()?;
        let points = window_points(&run.products[0], me, windows, 0)?;
        #[cfg(feature = "cheat")]
        let points = self.lies.points(1, points);
        let sig = sign(&self.sk, &self.ids, &self.purpose, me, b"accept", &run.lambda)?;
        Ok(Reply::Accept { sig, points })
    }

    /// Step 4 at this party: what its items, its forwards, its own seed and earlier bytes give under a list, each byte
    /// tested against its listed table. Nothing is kept yet.
    fn gather(
        &self,
        list: &Listed,
        deals: &[(seeds::Header, seeds::Item)],
        fwds: &[seeds::Forward],
        prior: Vec<Bytes>,
    ) -> Gathered {
        let own = Own {
            me: self.me,
            draw: self.disk.draw,
            sigma: &self.disk.sigma,
            purpose: &self.purpose,
            ids: &self.ids,
        };
        seeds::gather(&own, list, deals, fwds, &prior)
    }

    /// Keeps the parts that a request gave. What the party holds of the list if it holds all its bytes; else its
    /// complaint on the first false item, or what it lacks, as the reply.
    fn keep(&mut self, found: Gathered) -> Result<Box<Held>, Box<Reply>> {
        self.take_parts(&found.held.parts);
        if let Some(c) = found.complaint {
            return Err(Box::new(Reply::Complaint(c)));
        }
        if !found.missing.is_empty() {
            return Err(Box::new(Reply::Missing(found.missing)));
        }
        Ok(found.held)
    }

    /// Writes the parts of peers that it is shown, the first of each peer's highest draw. The pair keys of the view
    /// and of the final state, with their names, move in the same step, so no key in use rests on a part that is not
    /// on disk, and a restart loses none.
    fn take_parts(&mut self, shown: &[Option<Part>; 4]) {
        let mut any = false;
        for i in 0..PARTIES {
            if let Some(p) = &shown[i]
                && i != self.me
            {
                any = seeds::keep_part(&mut self.disk.parts, i, p) || any;
            }
        }
        if !any {
            return;
        }
        if let Some(run) = self.run.as_mut() {
            wipe_pair(&mut run.pair);
            run.pair = seeds::pair_keys(&run.kd0, self.me, &self.disk.sigma, &self.disk.parts);
        }
        if let Some(done) = self.done.as_mut() {
            wipe_pair(&mut done.pair);
            done.pair = signing_pairs(&self.disk, &done.kd0, &done.kd);
            done.names = pair_names(&done.kd0, self.me, &self.disk.sigma, &self.disk.parts);
        }
    }

    /// The contributions in the mark and in the commits, which gather tests against the tables of the list that it is
    /// shown. An accept rests on these and on the items of the request alone.
    fn prior_bytes(&self) -> Vec<Bytes> {
        let mut out = Vec::with_capacity(3);
        if let Some(m) = &self.disk.marked {
            out.push(m.bytes.clone());
        }
        if let Some(c) = &self.disk.committed {
            out.push(c.bytes.clone());
        }
        out
    }

    /// Starts a view on a list whose bytes the party holds, unless its view is on this list.
    fn take_list(&mut self, list: Listed, held: Box<Held>) {
        if let Some(run) = self.run.as_ref()
            && run.lambda == held.list
        {
            return;
        }
        let kd0 = seeds::first_digest(&self.purpose, &held.list);
        let pair = seeds::pair_keys(&kd0, self.me, &self.disk.sigma, &self.disk.parts);
        let seeds = seeds::set_seeds(&kd0, &list, self.me, &held.bytes);
        let v0 = key::first_view(&kd0, 0);
        let first = key::squares(&seeds, self.me, &v0);
        self.run = Some(Box::new(Run {
            list,
            lambda: held.list,
            held,
            kd0,
            seeds,
            pair,
            v0,
            products: vec![first],
            o1: Vec::new(),
            v1: [0; 64],
            o2: Vec::new(),
            v2: [0; 64],
            windows: Vec::new(),
            ctx: [0; 64],
            gamma: Fq16::ZERO,
            proof: None,
            provers: Vec::new(),
            proofs: Vec::new(),
            ends: Vec::new(),
            vector: Vec::new(),
            o3: Vec::new(),
            v3: [0; 64],
            factors: None,
            rho: [0; 32],
            t_vector: Vec::new(),
            #[cfg(feature = "cheat")]
            shifted: [false; 3],
        }));
    }

    /// The run, or Abort::Order if the party has accepted no list, or its list is not the one to which it is bound.
    fn run_mut(&mut self) -> Result<&mut Run, Abort> {
        let bound = self.disk.bound();
        match self.run.as_mut() {
            Some(r) if bound.is_none() || bound == Some(r.lambda) => Ok(r),
            _ => Err(Abort::Order),
        }
    }

    /// The run, read only. A run on a list other than the one to which the party is bound takes no step.
    fn run_ref(&self) -> Result<&Run, Abort> {
        let bound = self.disk.bound();
        match self.run.as_ref() {
            Some(r) if bound.is_none() || bound == Some(r.lambda) => Ok(r),
            _ => Err(Abort::Order),
        }
    }

    /// Whether the party lost writes or drew anew, and holds no final state yet: until then it signs no accept or
    /// commit, and counts among the f. Once repaired it takes the steps of its own list.
    fn banned(&self) -> bool {
        (self.disk.lost || self.disk.draw > 0) && self.disk.last.is_none()
    }

    /// Step 5: forwards its contributions of the list to the sender of a hello. They come from its disk or its view,
    /// and each is tested against its table in this call, so the party signs no false item.
    fn forward(&mut self, list: &Listed, hello: &Hello) -> Result<Reply, Abort> {
        if !seeds::list_valid(&self.ids, &self.purpose, list) || !hello.valid(&self.ids, &self.purpose) {
            return Err(Abort::Order);
        }
        if self.elsewhere(&seeds::list_digest(&self.purpose, list)) {
            return Ok(self.marks());
        }
        let mut prior = self.prior_bytes();
        if let Some(run) = &self.run {
            prior.push(run.held.bytes.clone());
        }
        let found = self.gather(list, &[], &[], prior);
        if !found.ready() || hello.from == self.me || !self.serve(hello) {
            return Err(Abort::Order);
        }
        let (sigma, bytes) = (&self.disk.sigma, &found.held.bytes);
        match seeds::make_forward(self.me, sigma, &self.sk, &self.ids, &self.purpose, list, bytes, hello)? {
            Some(f) => {
                #[cfg(feature = "cheat")]
                let f = self.lies.forward(f, &self.sk, &self.ids, &self.purpose)?;
                Ok(Reply::Forward(f))
            }
            None => Err(Abort::Order),
        }
    }

    /// Step 8 with the cubes: on a certificate, writes the mark unless it holds one, and sends its points of the
    /// cubes, with its commit only if its mark is on this list. All that it held of the check and the openings on
    /// another o1 goes, so no check passed on one o1 opens the cubes of another.
    fn commit(
        &mut self,
        certificate: Option<Box<Certificate>>,
        opened: Vec<u32>,
        windows: &[Window],
    ) -> Result<Reply, Abort> {
        let run = self.run_ref()?;
        let lambda = run.lambda;
        let holds = match &certificate {
            Some(c) => c.valid(&self.ids, &self.purpose, &self.disk.named, &lambda),
            None => true,
        };
        if self.banned() || !holds {
            return Err(Abort::Order);
        }
        if opened.len() != VALUES || !windows_fit(windows, 1) {
            return Err(Abort::Malformed);
        }
        let moved = run.products.len() < 2 || run.o1 != opened;
        if let Some(c) = certificate
            && self.disk.marked.is_none()
        {
            let mark = Marked { list: run.list.clone(), bytes: run.held.bytes.clone(), certificate: *c };
            self.disk.marked = Some(Box::new(mark));
        }
        let me = self.me;
        #[cfg(feature = "cheat")]
        let lies = self.lies.clone();
        let Ok(run) = self.run_mut() else { return Err(Abort::Order) };
        if moved {
            run.v1 = key::next_view(&run.v0, &opened);
            let cubes = key::cubes(&run.seeds, me, &run.v1, &run.products[0], &opened);
            run.products.truncate(1);
            run.products.push(cubes);
            run.o1 = opened;
            forget_check(run);
            #[cfg(feature = "cheat")]
            {
                run.shifted[2] = false;
            }
        }
        #[cfg(feature = "cheat")]
        lies.share(2, me, windows, &mut run.products[1], &mut run.shifted[2]);
        let points = window_points(&run.products[1], me, windows, 1)?;
        #[cfg(feature = "cheat")]
        let points = lies.points(2, points);
        let signs = self.disk.mark() == Some(lambda);
        let sig = if signs {
            Some(sign(&self.sk, &self.ids, &self.purpose, me, b"commit", &lambda)?)
        } else {
            None
        };
        Ok(Reply::Commit { sig, points })
    }

    /// The first round of the check: the party's proof of its claims, with a MAC for each other party. All that it held
    /// of the check and the openings on another o2 goes with it; new windows on the same o2 need a new proof and new
    /// ends, and leave the opened values standing.
    fn prove(&mut self, opened: Vec<u32>, windows: Vec<Window>) -> Result<Reply, Abort> {
        if opened.len() != VALUES || !engine::covers(&windows, &[VALUES, VALUES]) {
            return Err(Abort::Order);
        }
        let me = self.me;
        #[cfg(feature = "cheat")]
        let lies = self.lies.clone();
        let Ok(run) = self.run_mut() else { return Err(Abort::Order) };
        if run.products.len() < 2 {
            return Err(Abort::Order);
        }
        if run.o2 != opened {
            forget_check(run);
        }
        run.v2 = key::next_view(&run.v1, &opened);
        let (ctx, gamma) = engine::gamma(&run.v2, &windows);
        let proof = engine::prove(&run.seeds, me, &ctx, &gamma, &windows, &run.products);
        #[cfg(feature = "cheat")]
        let proof = lies.proof(proof);
        let mut tags = [[0u8; 32]; 4];
        let bytes = proof_bytes(&proof);
        for j in 0..PARTIES {
            if let Some(k) = &run.pair[j]
                && j != me
            {
                tags[j] = proof_tag(k, &ctx, me, j, &bytes);
            }
        }
        #[cfg(feature = "cheat")]
        let tags = lies.tags(Lie::FalseProofTags, tags);
        run.proofs = Vec::new();
        run.ends = Vec::new();
        run.o2 = opened;
        run.windows = windows;
        run.ctx = ctx;
        run.gamma = gamma;
        run.proof = Some(proof.clone());
        run.provers = provers_of(&run.windows);
        Ok(Reply::Proof { proof, tags })
    }

    /// The second round of the check: with each prover's proof under a valid MAC or signature, the party's points
    /// of the ends of all proofs, with a MAC for each other party; otherwise a complaint that names the provers.
    fn ends(&mut self, proofs: &[wire::Shown]) -> Result<Reply, Abort> {
        let me = self.me;
        #[cfg(feature = "cheat")]
        let lies = self.lies.clone();
        let (list, bad) = self.shown_proofs(proofs)?;
        if !bad.is_empty() {
            return Ok(Reply::Complain(bad));
        }
        let Ok(run) = self.run_mut() else { return Err(Abort::Order) };
        let mut ends = Vec::with_capacity(48 * list.len());
        for k in 0..list.len() {
            let e = engine::ends(
                &run.seeds,
                me,
                run.provers[k],
                &run.ctx,
                &run.gamma,
                &run.windows,
                &run.products,
                &list[k],
            )?;
            for x in 0..3 {
                e[x].to_values(&mut ends);
            }
        }
        #[cfg(feature = "cheat")]
        let ends = lies.values(Lie::FalseEnds, ends);
        let d = engine::digest(&run.ctx, &run.provers, &list);
        let mut tags = [[0u8; 32]; 4];
        for j in 0..PARTIES {
            if let Some(k) = &run.pair[j]
                && j != me
            {
                tags[j] = ends_tag(k, &run.ctx, &d, me, j, &ends);
            }
        }
        #[cfg(feature = "cheat")]
        let tags = lies.tags(Lie::FalseEndsTags, tags);
        run.proofs = list;
        run.ends = ends.clone();
        Ok(Reply::Ends { ends, tags })
    }

    /// The proofs shown for the ends, in the order of the provers, and the provers whose MAC and signature both fail; a
    /// MAC from a prover with which it holds no pair key fails. Abort::Order if the provers are not those of the
    /// windows, or another proof stands under the party's own name.
    fn shown_proofs(&self, proofs: &[wire::Shown]) -> Result<(Vec<Proof>, Vec<usize>), Abort> {
        let me = self.me;
        let run = self.run_ref()?;
        let own = match run.proof.as_ref() {
            Some(p) => p,
            None => return Err(Abort::Order),
        };
        if proofs.len() != run.provers.len() || !in_place(proofs, &run.provers, me, own) {
            return Err(Abort::Order);
        }
        let (mut list, mut bad) = (Vec::with_capacity(proofs.len()), Vec::new());
        for k in 0..proofs.len() {
            if unproved(&self.ids, &self.purpose, me, run, &proofs[k]) {
                bad.push(proofs[k].0);
            }
            list.push(proofs[k].1.clone());
        }
        Ok((list, bad))
    }

    /// Signs the party's proof with its identity key, after a complaint on its MACs.
    fn sign_proof(&mut self) -> Result<Reply, Abort> {
        let run = self.run_ref()?;
        let proof = match run.proof.as_ref() {
            Some(p) => p,
            None => return Err(Abort::Order),
        };
        let body = Code::new().fixed(&run.ctx).string(&proof_bytes(proof)).bytes;
        Ok(Reply::ProofSig(sign(&self.sk, &self.ids, &self.purpose, self.me, b"proof", &body)?))
    }

    /// Step 9: after a passed check and Q commits of the list, whatever its mark, writes the commits with the list
    /// and its bytes, binds itself to the list, and opens its points of the cubes and v. Ends count only under a MAC
    /// of a pair key that the party holds.
    fn cubes(&mut self, commits: Signatures, ends: &[(usize, Vec<u32>, [u8; 32])]) -> Result<Reply, Abort> {
        let me = self.me;
        #[cfg(feature = "cheat")]
        let lies = self.lies.clone();
        let lambda = self.run_ref()?.lambda;
        if !enough(&self.ids, &self.purpose, &commits, b"commit", &lambda, COMMITS) {
            return Err(Abort::Order);
        }
        let Ok(run) = self.run_mut() else { return Err(Abort::Order) };
        if run.ends.is_empty() {
            return Err(Abort::Order);
        }
        let d = engine::digest(&run.ctx, &run.provers, &run.proofs);
        let mut all: [Option<Vec<u32>>; 4] = [None, None, None, None];
        all[me] = Some(run.ends.clone());
        for k in 0..ends.len() {
            let (i, v, t) = (ends[k].0, &ends[k].1, &ends[k].2);
            if let Some(key) = &run.pair[i]
                && i != me
                && same(&ends_tag(key, &run.ctx, &d, i, me, v), t)
            {
                all[i] = Some(v.clone());
            }
        }
        let opened = [run.o1.clone(), run.o2.clone()];
        engine::check(me, &run.provers, &run.proofs, &all, &run.gamma, &run.windows, &opened)?;
        let vector = key::cube_vector(&run.seeds, me, &run.v0, &run.products[1], &run.o2);
        #[cfg(feature = "cheat")]
        let vector = lies.values(Lie::FalseOpening(key::STEP_CUBES), vector);
        // The party sends these points, so they and the cubes and rho that they open are public.
        ct::open_slice(&vector);
        let tags = key::open_tags(&run.pair, me, &run.kd0, key::STEP_CUBES, &run.v2, &vector);
        run.vector = vector.clone();
        let committed = Committed { list: run.list.clone(), bytes: run.held.bytes.clone(), commits };
        if self.disk.committed.is_none() {
            self.disk.committed = Some(Box::new(committed));
        }
        Ok(Reply::Vector { values: vector, tags })
    }

    /// Step 10: takes the opened cubes and v, and opens its point of t = A s1 + s2.
    fn open_key(&mut self, other: &(usize, Vec<u32>), tags: &Tags) -> Result<Reply, Abort> {
        let me = self.me;
        #[cfg(feature = "cheat")]
        let lies = self.lies.clone();
        let Ok(run) = self.run_mut() else { return Err(Abort::Order) };
        if run.vector.is_empty() {
            return Err(Abort::Order);
        }
        let o = Opening { me, pair: &run.pair, kd0: &run.kd0, step: key::STEP_CUBES, view: &run.v2 };
        let opened = key::accept_opening(&o, &run.vector, other, tags)?;
        let f = key::factors(&opened[..VALUES])?;
        let rho = key::rho_of(&opened[VALUES..]);
        let mut square = vec![0u32; VALUES];
        for i in 0..VALUES {
            square[i] = add(run.products[0].mask[i], run.o1[i]);
        }
        let mut s = key::key_from(&f, &run.products[0].x, &square);
        let t = key::t_of(&rho, &s);
        s.zeroize();
        square.zeroize();
        let t = t?;
        #[cfg(feature = "cheat")]
        let t = lies.values(Lie::FalseOpening(key::STEP_KEY), t);
        // The party sends this point, so it and the t and kd that it opens are public.
        ct::open_slice(&t);
        run.v3 = key::next_view(&run.v2, &opened);
        let tags = key::open_tags(&run.pair, me, &run.kd0, key::STEP_KEY, &run.v3, &t);
        run.o3 = opened;
        run.factors = Some(f);
        run.rho = rho;
        run.t_vector = t.clone();
        Ok(Reply::Vector { values: t, tags })
    }

    /// The end of step 10: takes t, and ends on the four replies of its view.
    fn finals(&mut self, other: &(usize, Vec<u32>), tags: &Tags) -> Result<Reply, Abort> {
        let me = self.me;
        let run = self.run_ref()?;
        if run.t_vector.is_empty() || run.factors.is_none() {
            return Err(Abort::Order);
        }
        let o = Opening { me, pair: &run.pair, kd0: &run.kd0, step: key::STEP_KEY, view: &run.v3 };
        let t = key::accept_opening(&o, &run.t_vector, other, tags)?;
        let replies = vec![run.o1.clone(), run.o2.clone(), run.o3.clone(), t];
        let done = rebuild(&self.disk, &run.list, &run.held.bytes, &replies)?;
        self.sign_final(done, replies, &Vec::new())
    }

    /// Keeps a share that the party rebuilt, writes its final state with its own final signature, and gives key tags,
    /// unless it holds a share of another kd: it signs no other kd for the purpose and never changes its share.
    fn sign_final(&mut self, done: Done, replies: Vec<Vec<u32>>, shown: &Signatures) -> Result<Reply, Abort> {
        if let Some(old) = &self.done
            && old.kd != done.kd
        {
            return Err(Abort::Order);
        }
        let sig = sign(&self.sk, &self.ids, &self.purpose, self.me, b"final", &done.body)?;
        // The signature is sent, so it is public; the disk holds it for the test of a restart.
        ct::open_slice(&sig);
        if self.disk.last.is_none() {
            self.disk.last = Some(Box::new(Last {
                replies,
                finals: vec![(self.me, sig.clone())],
                tags: crate::keys::no_key_tags(),
                sums: [[None; 4]; 4],
                finished: false,
            }));
        }
        if let Some(last) = self.disk.last.as_mut() {
            add_finals(&self.ids, &self.purpose, &done.body, &mut last.finals, shown);
        }
        let given = self.give(&done);
        self.done = Some(Box::new(done));
        Ok(Reply::Final { sig, given })
    }

    /// The key tags that this party gives: for each P other than itself and each W outside (itself, P), the tags in
    /// full if it is the giver that [key::full_giver] names, and their hash otherwise.
    fn give(&self, done: &Done) -> Vec<Given> {
        let me = self.me;
        let mut out = Vec::new();
        for p in 0..PARTIES {
            for w in 0..PARTIES {
                if let Some(k) = &done.pair[p]
                    && p != me
                    && w != me
                    && w != p
                {
                    let mut tags = self.key_tags(done, p, w);
                    let full = key::full_giver(p, w) == me;
                    out.push(key::give_one(k, &done.kd, me, p, w, full, &tags));
                    tags.zeroize();
                }
            }
        }
        out
    }

    /// The set of key tags for prover P about W.
    fn key_tags(&self, done: &Done, p: usize, w: usize) -> Vec<Tag> {
        let tags = key::make_key_tags(&done.seeds[p], &done.kd, w, &done.pieces[w]);
        #[cfg(feature = "cheat")]
        let tags = self.lies.key_tags(tags);
        tags
    }

    /// The key tags for W to P in full, for a prover that lacks this giver's set.
    fn tags_in_full(&mut self, to: usize, about: usize) -> Result<Reply, Abort> {
        let me = self.me;
        let done = match self.done.as_ref() {
            Some(d) => d,
            None => return Err(Abort::Order),
        };
        if to == me || about == me || to == about {
            return Err(Abort::Order);
        }
        let pair = match &done.pair[to] {
            Some(k) => k,
            None => return Err(Abort::Key),
        };
        let mut tags = self.key_tags(done, to, about);
        let given = key::give_one(pair, &done.kd, me, to, about, true, &tags);
        tags.zeroize();
        Ok(Reply::Given(given))
    }

    /// The last delivery: keeps the final signatures and key tags that hold, and notes the end, after which
    /// [Party::stored] gives keys, once it holds 2 f + 1 final signatures with its own, which show that each seed
    /// has an honest holder on disk (else Abort::Order). For each W and each giver it holds that giver's set, the
    /// other giver's set if this giver's hash matched it, or nothing; a set once held is never replaced. Abort::Tag
    /// while something is absent, unless the delivery is marked last, so that the coordinator asks each giver once
    /// and nothing absent holds up the end.
    pub fn finish(&mut self, delivery: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let d = Delivery::decode(delivery)?;
            let me = self.me;
            let (done, last) = match (self.done.as_ref(), self.disk.last.as_mut()) {
                (Some(done), Some(last)) => (done, last),
                _ => return Err(Abort::Order),
            };
            add_finals(&self.ids, &self.purpose, &done.body, &mut last.finals, &d.finals);
            take_tags(me, &done.kd, &done.pair, &d.given, &mut last.tags, &mut last.sums);
            if last.finals.len() < QUORUM {
                return Err(Abort::Order);
            }
            if !d.last && absent(me, &last.tags) {
                return Err(Abort::Tag);
            }
            last.finished = true;
            Ok(())
        })
    }

    /// Takes the last delivery as [Party::finish] does, and gives the digest that names it, which goes back with the
    /// outcome.
    pub fn finish_named(&mut self, delivery: &[u8]) -> (View, Result<(), Abort>) {
        (wire::answers(&self.purpose, self.me, delivery), self.finish(delivery))
    }

    /// Repair: with Q commits of the list and f + 1 final signatures on the key that the replies give, takes the
    /// party's contributions, writes the commits, and ends on these replies as in step 10.
    fn repair(
        &mut self,
        list: Listed,
        deals: &[(seeds::Header, seeds::Item)],
        fwds: &[seeds::Forward],
        replies: Vec<Vec<u32>>,
        finals: &Signatures,
        commits: Signatures,
    ) -> Result<Reply, Abort> {
        if !seeds::list_valid(&self.ids, &self.purpose, &list) {
            return Err(Abort::Order);
        }
        let lambda = seeds::list_digest(&self.purpose, &list);
        let body = match ending(&self.purpose, &lambda, &replies) {
            Some((_, body)) => body,
            None => return Err(Abort::Malformed),
        };
        if self.elsewhere(&lambda) {
            return Ok(self.marks());
        }
        if !enough(&self.ids, &self.purpose, &commits, b"commit", &lambda, COMMITS)
            || !enough(&self.ids, &self.purpose, finals, b"final", &body, FAULTS + 1)
        {
            return Err(Abort::Order);
        }
        let found = self.gather(&list, deals, fwds, self.prior_bytes());
        let held = match self.keep(found) {
            Ok(h) => h,
            Err(reply) => return Ok(*reply),
        };
        let done = rebuild(&self.disk, &list, &held.bytes, &replies)?;
        if self.disk.committed.is_none() {
            self.disk.committed = Some(Box::new(Committed { list, bytes: held.bytes.clone(), commits }));
        }
        self.sign_final(done, replies, finals)
    }

    /// After a repair of another party: takes its part from its item (the first of its highest draw stays), and gives
    /// it key tags in full for each W outside (this party, the repaired one). A repaired party serves this too.
    fn pair_with(&mut self, header: &seeds::Header, item: &seeds::Item) -> Result<Reply, Abort> {
        let (me, j) = (self.me, header.from);
        if self.done.is_none() {
            return Err(Abort::Order);
        }
        let d = &self.disk;
        let mut body = match seeds::open_body(me, d.draw, &d.sigma, &self.purpose, &self.ids, header, item) {
            seeds::Opened::Good(b) => b,
            _ => return Err(Abort::Order),
        };
        if body.len() != seeds::DEAL_BODY {
            body.zeroize();
            return Err(Abort::Order);
        }
        let mut shown: [Option<Part>; 4] = [None; 4];
        let mut part = Part { draw: header.draw, p: [0u8; 32] };
        part.p.copy_from_slice(&body[seeds::DEAL_BODY - 32..]);
        body.zeroize();
        shown[j] = Some(part);
        part.p.zeroize();
        self.take_parts(&shown);
        disk::wipe_parts(&mut shown);
        let done = match self.done.as_ref() {
            Some(d) => d,
            None => return Err(Abort::Order),
        };
        let mut given = Vec::new();
        if let Some(k) = &done.pair[j] {
            for w in 0..PARTIES {
                if w != me && w != j {
                    let mut tags = self.key_tags(done, j, w);
                    given.push(key::give_one(k, &done.kd, me, j, w, true, &tags));
                    tags.zeroize();
                }
            }
        }
        let sig = sign(&self.sk, &self.ids, &self.purpose, me, b"final", &done.body)?;
        Ok(Reply::Final { sig, given })
    }

    /// Refuses a request of part B that names another view than the party's own at that step, so that the party
    /// gives no values of another view, which would count against it.
    fn on_view(&self, request: &Request, at: &View) -> Result<(), Abort> {
        let run = self.run_ref()?;
        let own = match request {
            Request::Commit { .. } => run.v0,
            Request::Prove { .. } => run.v1,
            Request::Ends { .. } | Request::SignProof | Request::Cubes { .. } => run.ctx,
            Request::Key { .. } => run.v2,
            Request::Final { .. } => run.v3,
            _ => return Err(Abort::Malformed),
        };
        if own != *at {
            return Err(Abort::Order);
        }
        Ok(())
    }

    /// What the party's disk shows a coordinator: its mark with the certificate, its commits, and its final state's
    /// list, replies and final signatures, all public.
    fn marks(&self) -> Reply {
        let mark = match &self.disk.marked {
            Some(m) => Some((m.list.clone(), Box::new(m.certificate.clone()))),
            None => None,
        };
        let commits = match &self.disk.committed {
            Some(c) => Some((c.list.clone(), c.commits.clone())),
            None => None,
        };
        let last = match (&self.disk.committed, &self.disk.last) {
            (Some(c), Some(l)) => Some((c.list.clone(), l.replies.clone(), l.finals.clone())),
            _ => None,
        };
        Reply::Marks { mark, commits, last }
    }
}

/// Drops all that a run holds of the check and the openings, when its replies move: a view is one list, one index
/// and one pair of replies, and a party's share and kd never change with it.
fn forget_check(run: &mut Run) {
    run.proof = None;
    run.provers = Vec::new();
    run.proofs = Vec::new();
    run.ends = Vec::new();
    run.vector = Vec::new();
    run.o3 = Vec::new();
    run.factors = None;
    run.t_vector = Vec::new();
}

/// The public name of each pair key that a party holds, from kd_0 and both parts, lower party's first; zeros for a
/// key that it lacks. Signing's slots read the name, so a message under a pair key that a repair changed is
/// another message.
fn pair_names(kd0: &View, me: usize, sigma: &[u8; 64], parts: &[Option<Part>; 4]) -> [View; 4] {
    let mut out = [crate::link::UNNAMED; 4];
    for j in 0..PARTIES {
        if let Some(theirs) = &parts[j]
            && j != me
        {
            let mut mine = seeds::part(sigma, j);
            out[j] = if me < j {
                crate::keys::pair_name(kd0, &mine, &theirs.p)
            } else {
                crate::keys::pair_name(kd0, &theirs.p, &mine)
            };
            mine.zeroize();
        }
    }
    out
}

/// The pair keys of the signer, from the parts on disk.
fn signing_pairs(disk: &Disk, kd0: &View, kd: &View) -> [Option<Key>; 4] {
    let mut pair = seeds::pair_keys(kd0, disk.me, &disk.sigma, &disk.parts);
    let mut out = [None; 4];
    for j in 0..PARTIES {
        if let Some(k) = &pair[j] {
            out[j] = Some(key::signing_key(k, kd, b"signing-pair"));
        }
    }
    wipe_pair(&mut pair);
    out
}

/// kd of a list and its four public replies, with what final signatures on them cover; None if the replies do not
/// have the lengths of the squares, the cubes, the cubes with v, and t.
pub fn ending(purpose: &View, lambda: &View, replies: &[Vec<u32>]) -> Option<(View, Vec<u8>)> {
    if !replies_fit(replies) {
        return None;
    }
    let kd0 = seeds::first_digest(purpose, lambda);
    let mut v = key::first_view(&kd0, 0);
    for k in 0..replies.len() {
        v = key::next_view(&v, &replies[k]);
    }
    let kd = key::final_digest(&kd0, &v);
    Some((kd, key::final_body(&kd, &key::rho_of(&replies[2][VALUES..]), &replies[3])))
}

/// What a party derives from a list, its bytes of it, the four public replies and the seed and parts on its disk.
/// The end of the run, repair and a restart all take this one path, so they agree.
fn rebuild(disk: &Disk, list: &Listed, bytes: &Bytes, replies: &[Vec<u32>]) -> Result<Done, Abort> {
    let (me, purpose) = (disk.me, &disk.purpose);
    let lambda = seeds::list_digest(purpose, list);
    let (kd, body) = ending(purpose, &lambda, replies).ok_or(Abort::Malformed)?;
    let kd0 = seeds::first_digest(purpose, &lambda);
    let f = key::factors(&replies[2][..VALUES])?;
    let (pk, t0) = published::public_key(&key::rho_of(&replies[2][VALUES..]), &replies[3]);
    let mut seeds = seeds::set_seeds(&kd0, list, me, bytes);
    let mut done = Done {
        kd,
        kd0,
        body,
        pk,
        t0,
        pieces: key::pieces(&seeds, me, &key::first_view(&kd0, 0), &replies[0], &f),
        seeds: [[0; 32]; 4],
        pair: signing_pairs(disk, &kd0, &kd),
        names: pair_names(&kd0, me, &disk.sigma, &disk.parts),
        cookie: seeds::cookie_key(&disk.sigma, &kd),
    };
    for j in 0..PARTIES {
        if j != me {
            done.seeds[j] = key::signing_key(&seeds[j], &kd, b"signing-seed");
        }
    }
    seeds.zeroize();
    Ok(done)
}

/// Whether replies have the lengths of the squares, the cubes, the cubes with v, and t.
fn replies_fit(r: &[Vec<u32>]) -> bool {
    r.len() == 4
        && r[0].len() == VALUES
        && r[1].len() == VALUES
        && r[2].len() == VALUES + key::RHO_VALUES
        && r[3].len() == COMMIT_LEN
}

/// The stored keys of a party from what it holds and its key tags: at [w][g] the set of giver g about W, or none.
fn keys_of(disk: &Disk, done: &Done, tags: &[[Vec<Tag>; 4]; 4]) -> Result<Keys, Abort> {
    let me = disk.me;
    let public = match PublicKey::expand(Set::MlDsa65, &done.pk) {
        Some(p) => p,
        None => return Err(Abort::Key),
    };
    let mut keys = Keys {
        me,
        kd: done.kd,
        seeds: Box::new(done.seeds),
        pair: Box::new([[0; 32]; 4]),
        lacks: [false; 4],
        names: [crate::link::UNNAMED; 4],
        cookie: Box::new(done.cookie),
        pieces: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        pk: done.pk.clone(),
        public: Box::new(public),
        t0: done.t0.clone(),
        key_tags: crate::keys::no_key_tags(),
        rules: disk.rules,
    };
    for j in 0..PARTIES {
        if j != me {
            keys.pieces[j] = done.pieces[j].clone();
            if let Some(k) = &done.pair[j] {
                keys.pair[j] = *k;
            }
            keys.lacks[j] = done.pair[j].is_none();
            keys.names[j] = done.names[j];
            let g = key::givers(me, j);
            for e in 0..2 {
                keys.key_tags[j][g[e]] = tags[j][g[e]].clone();
            }
        }
    }
    Ok(keys)
}

/// Whether the windows of one segment fit: three distinct parties below 4 each, and ranges inside the values that do
/// not overlap, so that a reply holds each point once. A request with windows that do not fit is refused before it
/// changes the party's state.
fn windows_fit(windows: &[Window], segment: usize) -> bool {
    let mut ok = true;
    for k in 0..windows.len() {
        let w = windows[k];
        let p = w.parties;
        ok = ok
            && w.segment == segment
            && w.lo < w.hi
            && w.hi <= VALUES
            && (k == 0 || windows[k - 1].hi <= w.lo)
            && p[0] < PARTIES
            && p[1] < PARTIES
            && p[2] < PARTIES
            && p[0] != p[1]
            && p[0] != p[2]
            && p[1] != p[2];
    }
    ok
}

/// Whether each proof stands under the prover of its place, and the one under the party's name is its own.
fn in_place(proofs: &[wire::Shown], provers: &[usize], me: usize, own: &Proof) -> bool {
    let mut ok = true;
    for k in 0..proofs.len() {
        let (h, p) = (proofs[k].0, &proofs[k].1);
        if h != provers[k] || (h == me && p != own) {
            ok = false;
        }
    }
    ok
}

/// Whether a proof is another party's, and neither its MAC nor its signature holds.
fn unproved(ids: &[Vec<u8>; 4], purpose: &View, me: usize, run: &Run, shown: &wire::Shown) -> bool {
    let h = shown.0;
    let bytes = proof_bytes(&shown.1);
    let by_tag = match &run.pair[h] {
        Some(key) => same(&proof_tag(key, &run.ctx, h, me, &bytes), &shown.2),
        None => false,
    };
    let body = Code::new().fixed(&run.ctx).string(&bytes).bytes;
    let by_sig = match &shown.3 {
        Some(sig) => signed(ids, purpose, h, b"proof", &body, sig),
        None => false,
    };
    h != me && !by_tag && !by_sig
}

/// The MAC of a prover's proof for another party.
fn proof_tag(pair: &Key, ctx: &View, from: usize, to: usize, proof: &[u8]) -> [u8; 32] {
    mac(pair, b"proof", &Code::new().fixed(ctx).number(from as u32).number(to as u32).string(proof).bytes)
}

/// The MAC of a party's ends for another party.
fn ends_tag(pair: &Key, ctx: &View, proofs: &View, from: usize, to: usize, ends: &[u32]) -> [u8; 32] {
    let code = Code::new().fixed(ctx).fixed(proofs).number(from as u32).number(to as u32);
    mac(pair, b"ends", &code.fixed(&key::values_digest(ends)).bytes)
}

/// Takes the key tags given about each W from each of its two givers: a set in full whose MAC holds under a pair key
/// that the party holds and whose values lie below q, or, for a giver that sent a hash, the other giver's set if the
/// hash matches it. A set once held is never replaced, and a hash that differs or is absent confirms nothing.
fn take_tags(
    me: usize,
    kd: &View,
    pair: &[Option<Key>; 4],
    given: &[Given],
    tags: &mut [[Vec<Tag>; 4]; 4],
    sums: &mut [[Option<View>; 4]; 4],
) {
    for w in 0..PARTIES {
        if w != me {
            let g = key::givers(me, w);
            for k in 0..given.len() {
                for e in 0..2 {
                    take_set(me, w, g[e], kd, &pair[g[e]], &given[k], tags, sums);
                }
            }
            for k in 0..given.len() {
                for e in 0..2 {
                    take_hash(me, w, [g[e], g[1 - e]], kd, &pair[g[e]], &given[k], tags, sums);
                }
            }
        }
    }
}

/// Takes one set in full from a giver about W, if the party holds none from it.
fn take_set(
    me: usize,
    w: usize,
    giver: usize,
    kd: &View,
    pair: &Option<Key>,
    x: &Given,
    tags: &mut [[Vec<Tag>; 4]; 4],
    sums: &mut [[Option<View>; 4]; 4],
) {
    if let Some(p) = pair
        && x.from == giver
        && x.about == w
        && x.full
        && tags[w][giver].is_empty()
        && let Some(mut body) = key::open_given(p, kd, me, x)
    {
        if let Some(set) = key::read_key_tags(&body) {
            sums[w][giver] = Some(key::tags_digest(kd, me, w, &body));
            tags[w][giver] = set;
        }
        body.zeroize();
    }
}

/// Takes the hash of one giver (givers[0]) about W as its set, if it matches the set of the other (givers[1]).
fn take_hash(
    me: usize,
    w: usize,
    givers: [usize; 2],
    kd: &View,
    pair: &Option<Key>,
    x: &Given,
    tags: &mut [[Vec<Tag>; 4]; 4],
    sums: &mut [[Option<View>; 4]; 4],
) {
    let (giver, other) = (givers[0], givers[1]);
    let sum = sums[w][other];
    if let Some(p) = pair
        && let Some(s) = sum
        && x.from == giver
        && x.about == w
        && !x.full
        && tags[w][giver].is_empty()
        && let Some(mut body) = key::open_given(p, kd, me, x)
    {
        if same(&body, &s) {
            let set = tags[w][other].clone();
            tags[w][giver] = set;
            sums[w][giver] = Some(s);
        }
        body.zeroize();
    }
}

/// Adds to the final signatures held those of other signers that verify on the body, as they come.
fn add_finals(ids: &[Vec<u8>; 4], purpose: &View, body: &[u8], held: &mut Signatures, shown: &Signatures) {
    for k in 0..shown.len() {
        let (j, sig) = (shown[k].0, &shown[k].1);
        let mut known = false;
        for x in 0..held.len() {
            known = known || held[x].0 == j;
        }
        if !known && signed(ids, purpose, j, b"final", body, sig) {
            held.push((j, sig.clone()));
        }
    }
}

/// Whether the party lacks the key tags of some giver about some W.
fn absent(me: usize, tags: &[[Vec<Tag>; 4]; 4]) -> bool {
    let mut out = false;
    for w in 0..PARTIES {
        if w != me {
            let g = key::givers(me, w);
            out = out || tags[w][g[0]].is_empty() || tags[w][g[1]].is_empty();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_secret_that_changes_in_memory_after_a_start_signs_nothing() {
        let identities = [1, 2, 3, 4].map(|i| ext::identity(&[i; 32]).0);
        let purpose = Purpose { task: Vec::new(), identities, rules: crate::oracle::RULES };
        let mut p = Party::new(2, &purpose, &[3; 32], &[9; 32]).unwrap();
        assert!(matches!(p.step(Request::Start), Ok(Reply::Hello(_))), "the control");
        p.sk[1..].fill(0);
        assert!(matches!(p.step(Request::Start), Err(Abort::Key)));
    }

    #[test]
    fn the_mac_on_ends_reads_each_byte_of_the_context_and_of_the_digest_of_the_proofs() {
        let (k, ctx, d, ends) = ([1u8; 32], [2u8; 64], [3u8; 64], [4u32; 48]);
        let tag = ends_tag(&k, &ctx, &d, 0, 1, &ends);
        assert_eq!(ends_tag(&k, &ctx, &d, 0, 1, &ends), tag);
        for at in 0..64 {
            let (mut c, mut e) = (ctx, d);
            c[at] ^= 1;
            e[at] ^= 1;
            assert_ne!(ends_tag(&k, &c, &d, 0, 1, &ends), tag, "context, byte {at}");
            assert_ne!(ends_tag(&k, &ctx, &e, 0, 1, &ends), tag, "digest, byte {at}");
        }
        assert_ne!(ends_tag(&k, &ctx, &d, 1, 0, &ends), tag);
        assert_ne!(ends_tag(&k, &ctx, &d, 0, 2, &ends), tag);
        assert_ne!(ends_tag(&k, &ctx, &d, 2, 1, &ends), tag);
        assert_ne!(ends_tag(&k, &ctx, &d, 0, 1, &ends[..47]), tag);
        assert_ne!(ends_tag(&[9; 32], &ctx, &d, 0, 1, &ends), tag);
    }

    #[test]
    fn points_are_given_for_windows_of_the_segment_in_range_over_three_distinct_parties() {
        let values = || vec![0; VALUES];
        let p = Product { x: values(), y: values(), mask: values(), zero: values() };
        let ask = |segment, lo, hi, parties| window_points(&p, 0, &[Window { segment, lo, hi, parties }], 1);
        assert_eq!(ask(1, 0, VALUES, [1, 2, 3]), Ok(Vec::new()));
        assert_eq!(ask(1, 3, 5, [2, 0, 3]), Ok(vec![vec![0; 2]]));
        for (segment, lo, hi) in [(0, 0, 1), (1, 1, 1), (1, 2, 1), (1, 0, VALUES + 1)] {
            assert_eq!(ask(segment, lo, hi, [1, 2, 3]), Err(Abort::Malformed), "{segment} {lo} {hi}");
        }
        for parties in [[1, 1, 2], [1, 2, 1], [2, 1, 1], [4, 1, 2], [1, 4, 2], [1, 2, 4]] {
            assert_eq!(ask(1, 0, 1, parties), Err(Abort::Malformed), "{parties:?}");
        }
    }
}
