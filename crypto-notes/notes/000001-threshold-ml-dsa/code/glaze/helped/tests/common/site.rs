//! Hosts in folders of their own, with a relay, a coordinator and an operator that follow the rules. A hook sees the site
//! before each delivery.
use super::host::{self, Digest, Host, Limits, No, Source, Step};
use glaze_helped::Layout;
use glaze_helped::coordinator::{After, Coordinator};
use glaze_helped::key::{Group, Outside};
use glaze_helped::keygen::{self, Relay};
use glaze_helped::rows::Plan;
use glaze_helped::session::Approval;
use harness::seed::Seeds;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// The link of the coordinator.
pub const LINK: u64 = 7;
pub const LIMITS: Limits =
    Limits { link: LINK, build: [1; 32], runs: 12, pools: 2, most: Layout { blocks: 16, attempts: 16 } };

/// Called with the name of the step that comes next.
pub type Hook<'a> = &'a mut dyn FnMut(&'static str, &mut Site);

pub struct Site {
    pub dir: PathBuf,
    pub plan: Plan,
    pub description: Vec<u8>,
    pub hosts: Vec<Option<Host>>,
    seeds: Seeds,
    /// Whether all machines read one source, which gives the same bytes at each call.
    stuck: Arc<AtomicBool>,
    /// A party whose reply to Reveal or Approve is changed on the way.
    pub spoiled: Option<usize>,
    drawn: Arc<AtomicU64>,
    /// The kid in the record of the applications.
    pub kid: Digest,
    /// The number of the last message on the link.
    pub sent: u64,
}

impl Drop for Site {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A ready pool: the coordinator, and the handle of each holder by party.
pub struct Ready {
    pub c: Coordinator,
    pub handles: Vec<u64>,
    pub next: usize,
    pub layout: Layout,
}

/// A certified key.
pub struct Certified {
    pub kid: Digest,
    pub certificate: Vec<u8>,
}

impl Site {
    /// Enrols all holders, forms the description and starts all hosts.
    pub fn new(plan: &Plan, seeds: Seeds) -> Site {
        let (dir, n, drawn) =
            (harness::seed::folder("glaze-helped"), plan.row().base.n, Arc::new(AtomicU64::new(0)));
        let hosts = (0..n).map(|_| None).collect();
        let mut s = Site {
            dir,
            plan: plan.clone(),
            description: Vec::new(),
            hosts,
            seeds,
            stuck: Arc::default(),
            spoiled: None,
            drawn,
            kid: [0; 64],
            sent: 0,
        };
        std::fs::DirBuilder::new().mode(0o700).create(&s.dir).expect("a new folder");
        let enrol = |i| host::enrol(&s.folder(i), s.source(i)).expect("keys");
        s.description =
            keygen::describe(plan, &(0..n).map(enrol).collect::<Vec<_>>()).expect("a description");
        (0..n).for_each(|i| s.restart(i));
        s
    }

    pub fn folder(&self, i: usize) -> PathBuf {
        self.dir.join(i.to_string())
    }

    pub fn source(&self, i: usize) -> Source {
        let (seeds, drawn, stuck) = (self.seeds, self.drawn.clone(), self.stuck.clone());
        Box::new(move || {
            let step = !stuck.load(Ordering::Relaxed) as u64;
            seeds.get("source", step as usize * i, step * drawn.fetch_add(1, Ordering::Relaxed))
        })
    }

    /// Makes the sources repeat from now on, or mends them.
    pub fn stick(&self, stuck: bool) {
        self.stuck.store(stuck, Ordering::Relaxed);
    }

    /// Ends the process of a party, and starts a new one.
    pub fn restart(&mut self, i: usize) {
        self.hosts[i] = None;
        let host = Host::start(&self.folder(i), i, &self.description, LIMITS, self.source(i));
        self.hosts[i] = Some(host.expect("a start"));
    }

    pub fn at(&mut self, i: usize) -> &mut Host {
        self.hosts[i].as_mut().expect("a host")
    }

    /// One run of key generation, up to the certificate in the hands of the relay.
    pub fn generate(&mut self, hook: Hook) -> Result<Certified, No> {
        let (n, mut relay) = (self.hosts.len(), Relay::new(&self.description)?);
        hook("deal", self);
        let dealt = (0..n).map(|i| self.at(i).deal()).collect::<Result<Vec<_>, No>>()?;
        let (handles, mut sent): (Vec<_>, Vec<_>) = dealt.into_iter().unzip();
        let before: Vec<_> = self.strings(0);
        for step in ["compare", "toss", "open", "certify"] {
            let replies = relay.round(&sent)?;
            hook(step, self);
            let all: Vec<_> = (0..n).map(|i| self.at(i).reply(LINK, handles[i], &replies[i])).collect();
            if all.iter().any(Result::is_err) {
                (0..n).for_each(|i| self.at(i).expire(handles[i], None));
            }
            sent = all.into_iter().collect::<Result<_, No>>()?;
        }
        let new = self.strings(0).into_iter().find(|k| !before.contains(k)).expect("a new string");
        Ok(Certified { kid: new, certificate: relay.round(&sent)?.swap_remove(0) })
    }

    /// The kids of the strings on the disk of a party.
    pub fn strings(&self, i: usize) -> Vec<Digest> {
        let names = std::fs::read_dir(self.folder(i)).expect("a folder").map(|e| e.unwrap().file_name());
        let kid = |name: &str| harness::unhex(name.strip_prefix("string-")?.get(..128)?).try_into().ok();
        names.filter_map(|name| kid(&name.to_string_lossy())).collect()
    }

    /// The first run that passes the key check.
    pub fn certified(&mut self) -> Certified {
        (0..6).find_map(|_| self.generate(&mut |_, _| {}).ok()).expect("a key")
    }

    /// The last delivery, the words of all parties and the naming of the kid. It gives the group as a verifier reads it.
    pub fn adopt(&mut self, key: &Certified, hook: Hook) -> Result<Arc<Group>, No> {
        let n = self.hosts.len();
        hook("certificate", self);
        let words =
            (0..n).map(|i| self.at(i).certify(&key.kid, &key.certificate)).collect::<Result<Vec<_>, No>>()?;
        let kid =
            host::all_loaded(&words, &key.kid, n).then_some(key.kid).ok_or(No::Duty("a word is missing"))?;
        hook("name", self);
        (0..n).try_for_each(|i| self.at(i).name(&kid))?;
        self.kid = kid;
        let (record, certificate) = self.at(0).hand_out(&kid)?;
        Ok(Arc::new(keygen::verify(&self.description, &kid, &record, &certificate)?))
    }

    /// A site with a named key.
    pub fn keyed(plan: &Plan, seeds: Seeds) -> (Site, Arc<Group>) {
        let mut s = Site::new(plan, seeds);
        let key = s.certified();
        let group = s.adopt(&key, &mut |_, _| {}).expect("a named key");
        (s, group)
    }

    /// One message to a party, under a new number.
    pub fn send(&mut self, r: &Ready, i: usize, step: Step, request: &[u8]) -> Result<Vec<u8>, No> {
        self.sent += 1;
        let from = (LINK, self.sent);
        self.at(i).step(from, r.handles[i], step, request)
    }

    /// The digest of the description, for whose parties the applications approve.
    pub fn did(&self) -> Digest {
        keygen::digest(&self.description)
    }

    /// The application of a party approves for a signer set.
    pub fn approve_for(&mut self, party: usize, set: &[usize], ctx: &[u8], msg: &[u8]) {
        let (did, kid, set) = (self.did(), self.kid, set.to_vec());
        let word = Approval { did, kid, set, party, ctx: ctx.into(), message: msg.into() };
        self.at(party).approve_for(word);
    }

    /// It approves from outside.
    pub fn approve_outside(&mut self, party: usize, msg: &[u8]) {
        let word = Outside { did: self.did(), kid: self.kid, party, ctx: CTX.into(), message: msg.into() };
        self.at(party).approve_outside(word);
    }

    /// One step at the listed parties, each with its request.
    fn round(&mut self, r: &Ready, who: &[usize], step: Step, each: &[&[u8]]) -> Result<Vec<Vec<u8>>, No> {
        let one = |(a, &i): (usize, &usize)| self.send(r, i, step, each[a % each.len()]);
        who.iter().enumerate().map(one).collect()
    }

    /// A pool on the engine, for sets that the hosts serve.
    pub fn pool(
        &mut self,
        g: &Arc<Group>,
        sets: (&[usize], &[usize]),
        layout: Layout,
        hook: Hook,
    ) -> Result<Ready, No> {
        let (c, request) = Coordinator::new(g.clone(), sets.0, sets.1, layout)?;
        let (order, mut sent) = (c.order().to_vec(), Vec::new());
        let mut r = Ready { c, handles: vec![0; self.hosts.len()], next: 0, layout };
        hook("name", self);
        for &i in &order {
            let (handle, reply) = self.at(i).open(LINK, &request)?;
            r.handles[i] = handle;
            sent.push(reply);
        }
        let out = self.prepare(&mut r, &order, &sent, hook);
        if out.is_err() {
            self.end(&r);
        }
        out.map(|()| r)
    }

    fn prepare(&mut self, r: &mut Ready, order: &[usize], fresh: &[Vec<u8>], hook: Hook) -> Result<(), No> {
        let list = r.c.named(fresh)?;
        hook("start", self);
        let mut sent = self.round(r, order, Step::Start, &[&list])?;
        let roots = loop {
            match r.c.coins(&sent)? {
                After::Coins(m) => {
                    hook("coins", self);
                    sent = self.round(r, order, Step::Coins, &[&m])?;
                }
                After::Roots(m) => {
                    hook("roots", self);
                    break self.round(r, order, Step::Coins, &slices(&m))?;
                }
            }
        };
        let lists = r.c.rooted(&roots)?;
        hook("toss", self);
        let points = self.round(r, order, Step::Toss, &slices(&lists))?;
        let toss = r.c.tossed(&points)?;
        hook("ready", self);
        self.round(r, order, Step::Ready, &[&toss]).map(drop)
    }

    /// Drops a pool at all its signers.
    pub fn end(&mut self, r: &Ready) {
        r.c.order().iter().for_each(|&i| self.at(i).close(LINK, r.handles[i], None).expect("the link"));
    }

    /// The next block. All signers close it, whatever the result.
    pub fn block(&mut self, r: &mut Ready, v: u64, msg: &[u8], hook: Hook) -> Result<Option<Vec<u8>>, No> {
        let b = r.next;
        r.next += 1;
        let out = self.steps(r, b, v, msg, hook);
        r.c.order().iter().for_each(|&i| self.at(i).close(LINK, r.handles[i], Some(b)).expect("the link"));
        out
    }

    fn steps(&mut self, r: &Ready, b: usize, v: u64, msg: &[u8], hook: Hook) -> Result<Option<Vec<u8>>, No> {
        let (c, order) = (&r.c, r.c.order());
        let active: Vec<usize> = c.actives(b).iter().map(|&p| order[p]).collect();
        hook("commit", self);
        let sent = self.round(r, &active, Step::Commit, &[&c.commit(b)])?;
        let (mut s, each) = c.reveal(c.committed(b, &sent)?, v, CTX, msg)?;
        hook("reveal", self);
        let mut replies = vec![Vec::new(); self.hosts.len()];
        for i in (0..self.hosts.len()).filter(|i| (v >> i) & 1 == 1 && !order.contains(i)) {
            replies[i] = self.at(i).keys_for(LINK, &c.keepers(b), CTX, msg)?;
        }
        for (&i, m) in order.iter().zip(&each) {
            replies[i] = self.send(r, i, Step::Reveal(CTX, msg), m)?;
        }
        if let Some(i) = self.spoiled {
            replies[i][0] ^= 1;
        }
        let request = c.revealed(&mut s, &replies)?;
        if !c.opened(&s) {
            return Ok(None);
        }
        hook("score", self);
        let sent = self.round(r, &active, Step::Score, &[&request])?;
        let Some((_, request)) = c.scored(&mut s, &sent)? else { return Ok(None) };
        hook("prove", self);
        let sent = self.round(r, &active, Step::Prove, &[&request])?;
        let each = c.proved(&mut s, &sent)?;
        hook("answer", self);
        let sent = self.round(r, order, Step::Answer, &slices(&each))?;
        Ok(c.answered(s, &sent)?)
    }

    /// Blocks until one signs. The stock verifiers check the signature.
    pub fn sign(&mut self, g: &Group, r: &mut Ready, v: u64, msg: &[u8], hook: Hook) -> Result<Vec<u8>, No> {
        while r.next < r.layout.blocks {
            if let Some(sig) = self.block(r, v, msg, hook)? {
                harness::stock::assert_verifies(&g.public.pk, CTX, msg, &sig);
                return Ok(sig);
            }
        }
        Err(No::Duty("the pool is used up"))
    }

    /// The operator serves these sets at all signers, and the applications of the approvers approve, each in the kind
    /// that its place asks.
    pub fn prepare_for(&mut self, sets: (&[usize], &[usize]), v: u64, msg: &[u8]) {
        for i in 0..self.hosts.len() {
            self.prepare_one(i, sets, v, msg);
        }
    }

    /// The same at one party.
    pub fn prepare_one(&mut self, i: usize, sets: (&[usize], &[usize]), v: u64, msg: &[u8]) {
        let (inside, approves) = (sets.0.contains(&i), (v >> i) & 1 == 1);
        if inside {
            self.at(i).serve(sets.0, sets.1).expect("a key for the set");
        }
        if inside && approves {
            self.approve_for(i, sets.0, CTX, msg);
        } else if approves {
            self.approve_outside(i, msg);
        }
    }
}

/// The context string of all messages.
pub const CTX: &[u8] = b"host";

fn slices(each: &[Vec<u8>]) -> Vec<&[u8]> {
    each.iter().map(|m| &m[..]).collect()
}
