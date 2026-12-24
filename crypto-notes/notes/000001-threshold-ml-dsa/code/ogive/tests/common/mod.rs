//! The runs that the demo, the tests and the benchmark share.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use ogive::{Abort, Coordinator, Form, Keeper, Name, Next, Parties, Plan};

pub mod keys;
pub mod pools;

/// The pools that a run keeps.
pub const KEPT: usize = 3;

fn text(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

/// The processes of all parties, and the coordinator of one set.
pub struct Run {
    pub c: Coordinator,
    pub ks: Vec<Keeper>,
    pub set: Parties,
    pub approvers: Parties,
    /// The names of all pools made, forgotten ones too, the newest last.
    pub pools: Vec<Name>,
    /// Whether a message waits for more stock. Pools, blocks and lists then count as online.
    pub waits: bool,
    /// The attempts that lists have spent.
    pub spent: usize,
    seeds: Seeds,
}

impl Run {
    /// The first T parties of the set approve, and the others help. The meter is that of the key generation.
    pub fn new(meter: &mut Meter, w: keys::World, set: Parties, seeds: Seeds) -> Result<Run, String> {
        let t = w.group.approvers();
        let approvers = (0..16).filter(|i| set >> i & 1 == 1).take(t).map(|i| 1 << i).sum();
        let c = meter.coordinator(|| Coordinator::new(w.group, set)).map_err(text)?;
        let mut signers: Vec<_> = w.signers.into_iter().map(Some).collect();
        let everyone: Vec<usize> = (0..signers.len()).collect();
        let ks = meter.local(&everyone, &mut signers, |_, s| Keeper::new(s.take().expect("a signer")));
        Ok(Run { c, ks, set, approvers, pools: Vec::new(), waits: false, spent: 0, seeds })
    }
    /// Begins a phase, unless a message waits.
    fn begin(&self, meter: &mut Meter, phase: Phase) {
        if !self.waits {
            meter.begin(phase);
        }
    }
    fn ids(&self) -> Vec<usize> {
        self.c.places().iter().map(|&i| usize::from(i) - 1).collect()
    }
    fn newest(&self) -> Name {
        *self.pools.last().expect("a pool")
    }
    /// The attempts and kits that the newest pool has left.
    pub fn left(&self) -> (usize, usize) {
        self.c.left(&self.newest()).expect("a kept pool")
    }
    /// Makes a pool, and keeps the two newest before it.
    pub fn pool(&mut self, meter: &mut Meter, attempts: u16, kits: u16) -> Result<(), String> {
        self.begin(meter, Phase::Offline);
        let signers: Vec<_> = self.ks.iter().map(Keeper::signer).collect();
        let count = self.pools.len() as u64;
        let kits = if self.c.group().form() == Form::Three { kits } else { 0 };
        let (pools, seen) =
            pools::pool(meter, self.c.group(), &signers, self.set, (attempts, kits), self.seeds, count)?;
        let (ids, old) = (self.ids(), self.pools.len().checked_sub(KEPT).map(|at| self.pools[at]));
        let mut parties: Vec<_> = self.ks.iter_mut().map(|k| (k, None)).collect();
        ids.iter().zip(pools).for_each(|(&i, p)| parties[i].1 = Some(p));
        let kept = meter.local(&ids, &mut parties, |_, (k, p)| {
            old.iter().for_each(|old| k.forget(old));
            k.keep(p.take().expect("a pool"))
        });
        kept.into_iter().collect::<Result<(), _>>().map_err(text)?;
        let name = meter.coordinator(|| {
            old.iter().for_each(|old| self.c.forget(old));
            self.c.keep(seen)
        });
        self.pools.push(name.map_err(text)?);
        Ok(())
    }
    /// One block of the newest pool.
    pub fn stock(&mut self, meter: &mut Meter, count: usize) -> Result<(), String> {
        let (ids, pool) = (self.ids(), self.newest());
        self.begin(meter, Phase::Offline);
        let (b, ask) = meter.coordinator(|| self.c.commit(&pool, count)).map_err(text)?;
        let r = all(meter.round(&ids, &mut self.ks, To::All(&ask), |_, k, x| k.commit(x))).map_err(text)?;
        let (b, asks) = meter.coordinator(|| b.committed(&self.c, &r)).map_err(text)?;
        let r = all(meter.round(&ids, &mut self.ks, To::Each(&asks), |_, k, x| k.open(x))).map_err(text)?;
        let take = meter.coordinator(|| b.opened(&mut self.c, &r)).map_err(text)?;
        all(meter.deliver(&ids, &mut self.ks, To::All(&take), |_, k, x| k.take(x))).map(drop).map_err(text)
    }
    /// One list, inside the online phase. It gives the signature, if there is one.
    pub fn list(
        &mut self,
        meter: &mut Meter,
        plan: Plan,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, String> {
        type Step = fn(&mut Keeper, &[u8]) -> Result<Vec<u8>, Abort>;
        let (ids, pool, set, approvers) = (self.ids(), self.newest(), self.set, self.approvers);
        let g = self.c.group();
        let (three, did, gid) = (g.form() == Form::Three, *g.description_id(), *g.gid());
        let (test, call): (Step, Step) =
            if three { (Keeper::score, Keeper::release) } else { (Keeper::flags, Keeper::call) };
        let (mut s, ask) =
            meter.coordinator(|| self.c.list(&pool, approvers, plan, ctx, msg)).map_err(text)?;
        let first = |i: usize, k: &mut Keeper, x: &[u8]| {
            if approvers >> i & 1 == 1 {
                k.list(x, &did, &gid, i as u16 + 1, set, ctx, msg)
            } else {
                k.help(x)
            }
        };
        let mut r = all(meter.round(&ids, &mut self.ks, To::All(&ask), first)).map_err(text)?;
        let before = self.c.free() + self.ks[ids[0]].free();
        let listed = ogive::read_list(&ask).map_err(text)?.places();
        loop {
            let (next, asks, step) = match meter.coordinator(|| s.step(&mut self.c, &r)).map_err(text)? {
                Next::Test(s, x) => (s, x, test),
                Next::Call(s, x) => (s, x, call),
                Next::Spent(name) => {
                    let close = |_, k: &mut Keeper, x: &[u8]| x.try_into().map(|name| k.close(name));
                    all(meter.deliver(&ids, &mut self.ks, To::All(&name), close)).map_err(text)?;
                    meter.attempts(listed as u64, 0);
                    self.spent += listed;
                    return Ok(None);
                }
                Next::Released(sig, x) => {
                    let free =
                        |_, k: &mut Keeper, x: &[u8]| if three { k.reclaim(x) } else { k.call(x).map(drop) };
                    if !x.is_empty() {
                        all(meter.deliver(&ids, &mut self.ks, To::Each(&x), free)).map_err(text)?;
                    }
                    let spent = listed + before / 2 - self.c.free();
                    meter.attempts(spent as u64, 1);
                    self.spent += spent;
                    return Ok(sig);
                }
            };
            r = all(meter.round(&ids, &mut self.ks, To::Each(&asks), |_, k, x| step(k, x))).map_err(text)?;
            s = next;
        }
    }
    /// Signs on the stock in hand, unless it runs out first. Stock verifiers check the signature.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        plan: Plan,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, String> {
        self.begin(meter, Phase::Online);
        let three = self.c.group().form() == Form::Three;
        while self.c.free() > 0 && (!three || self.left().1 > 0) {
            if let Some(sig) = self.list(meter, plan, ctx, msg)? {
                meter.signed_stock(self.c.group().public_key(), ctx, msg, &sig);
                return Ok(Some(sig));
            }
        }
        Ok(None)
    }
}

/// A key, a small pool, one block and one signature, for the smallest set of a form.
pub fn once(
    meter: &mut Meter,
    form: Form,
    row: u8,
    seeds: Seeds,
    keyed: bool,
) -> Result<Option<Vec<u8>>, String> {
    let (t, n, team, slots) = match form {
        Form::Three => (2, 3, 0, 0),
        Form::Pairs => (3, 4, 3, 0),
        Form::Slots => (3, 4, 5, 3),
    };
    let mut aside = Meter::new(n);
    let keying = if keyed { &mut *meter } else { &mut aside };
    let w = keys::keygen(keying, form, row, t, n, team, seeds)?;
    let mut run = Run::new(keying, w, (1 << n) - 1, seeds)?;
    run.pool(meter, 16, 32)?;
    run.stock(meter, 12)?;
    run.sign(meter, Plan { places: 12, first: 5, later: 4, slots }, b"ctx", b"a message")
}
