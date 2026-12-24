//! A pool and its blocks with helpers ahead, step by step, for tests that change a request or the order of steps.
use crate::common::{Source, ahead, deal_coins, keys};
use glaze_helped::Abort;
use glaze_helped::ahead::{After, Coordinator, Pool, Session, Shape};
use glaze_helped::key::{Key, Store};
use glaze_helped::rows::{Kind, Plan, find};
use harness::seed::Seeds;
use std::sync::{Arc, OnceLock};

pub const CTX: &[u8] = b"a context";
pub const MSG: &[u8] = b"a message";
pub const SET: [usize; 5] = [0, 1, 2, 3, 4];
pub const SIGNERS: [usize; 3] = [1, 3, 4];

/// The stores of the first dealt key whose rests pass for these signers.
pub fn dealt(plan: &Plan, signers: &[usize]) -> Vec<Store> {
    let passes = |s: &Vec<Store>| s.iter().all(|x| x.key(&SET, signers).is_ok());
    let deal = |i| keys::deal(plan, &Seeds::Fixed("rig").get("deal", 0, i)).ok().map(|d| d.0).filter(passes);
    (0..8).find_map(deal).expect("a key passes its check")
}

/// The stores of a ramp key for 3 of 5 with these forms.
pub fn stores(forms: u8) -> Vec<Store> {
    dealt(&Plan::ahead(&find(Kind::Ramp, false, 5, 3).unwrap(), forms, &[]).unwrap(), &SIGNERS)
}

/// Its keys by place for both forms, with signers that are not the first three parties.
pub fn small() -> &'static [Arc<Key>] {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    KEYS.get_or_init(|| keys::keys(&stores(3), &SET, &SIGNERS))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Start,
    Engines(usize),
    Roots,
    Toss,
    Echo,
    Ready,
    Commit,
    Reveal,
    Score,
    Prove,
    Coin,
    Second,
    Open,
    Answer,
    Done,
}

/// The step that comes next, with its request for each place that is asked.
pub struct Rig {
    pub keys: Vec<Arc<Key>>,
    pub shape: Shape,
    pub c: Coordinator,
    pub pools: Vec<Pool>,
    pub step: Step,
    pub asks: Vec<Vec<u8>>,
    pub sent: Vec<Vec<u8>>,
    pub b: usize,
    pub session: Option<Session>,
    pub signature: Option<Vec<u8>>,
    /// The masked coins, which lie off steps from the middle of the window.
    pub masked: Vec<u16>,
    pub off: i32,
    pub seeds: Seeds,
}

/// Two series of two blocks of two attempts.
pub fn shape(coin: bool) -> Shape {
    Shape { coin, series: 2, blocks: 2, attempts: 2 }
}

impl Rig {
    /// A pool that has passed Name.
    pub fn on(keys: &[Arc<Key>], shape: Shape, seeds: Seeds) -> Rig {
        let (group, most) = (keys[0].group().clone(), [shape.series, shape.blocks, shape.attempts]);
        let (mut c, request) = Coordinator::new(group, keys[0].set(), keys[0].active(), shape).unwrap();
        let name =
            |k: &Arc<Key>| Pool::name(k.clone(), &request, most, &seeds.get("name", k.party(), 0)).unwrap();
        let (pools, sent): (Vec<_>, Vec<_>) = keys.iter().map(name).unzip();
        let asks = vec![c.named(&sent).unwrap(); keys.len()];
        let (keys, step, masked) = (keys.to_vec(), Step::Start, Vec::new());
        Rig {
            keys,
            shape,
            c,
            pools,
            step,
            asks,
            sent,
            b: 0,
            session: None,
            signature: None,
            masked,
            off: 0,
            seeds,
        }
    }

    /// On the small key, before a step.
    pub fn at(coin: bool, step: Step) -> Rig {
        let mut rig = Rig::on(small(), shape(coin), Seeds::Fixed("rig"));
        rig.until(step).expect("an honest run");
        rig
    }

    /// One call at a place.
    pub fn call(&mut self, step: Step, place: usize, m: &[u8]) -> Result<Vec<u8>, Abort> {
        let (party, p) = (self.keys[place].party(), &mut self.pools[place]);
        let fresh = |what| self.seeds.get(what, party, self.b as u64);
        match step {
            Step::Start => p.start(m),
            Step::Engines(_) => p.engines(m),
            Step::Roots => p.roots(m, &fresh("roots")),
            Step::Toss => p.toss(m),
            Step::Echo => p.echo(m),
            Step::Ready => p.ready(m).map(|()| Vec::new()),
            Step::Commit => p.commit(m, &fresh("commit")),
            Step::Reveal => p.approve(m, &ahead::approval(&self.keys[place], party, CTX, MSG)),
            Step::Score => p.score(m, &fresh("score")),
            Step::Prove => p.prove(m),
            Step::Coin => p.coin(m),
            Step::Second => p.second(m),
            Step::Open => p.open(m),
            Step::Answer => p.answer(m),
            Step::Done => Err(Abort::Refused),
        }
    }

    /// The honest request of the next step at a place.
    pub fn ask(&mut self, place: usize) -> Result<Vec<u8>, Abort> {
        let m = self.asks[place].clone();
        self.call(self.step, place, &m)
    }

    /// Turns to a block of the ready pool.
    pub fn block(&mut self, b: usize) {
        (self.b, self.step, self.signature) = (b, Step::Commit, None);
        self.asks = vec![self.c.commit(b); self.keys[0].active().len()];
    }

    /// Runs the next step at each place that is asked, and then at the coordinator. It gives the first refusal.
    pub fn next(&mut self) -> Result<(), (Step, usize, Abort)> {
        self.gather().map(|()| self.relay())
    }

    /// The same with a change of the replies on their way.
    pub fn changed(&mut self, change: impl Fn(&mut [Vec<u8>])) {
        self.gather().expect("replies");
        change(&mut self.sent);
        self.relay();
    }

    fn gather(&mut self) -> Result<(), (Step, usize, Abort)> {
        let step = self.step;
        if step == Step::Roots {
            self.pools.iter_mut().for_each(|p| p.deal(self.masked.clone()));
        }
        let asked = 0..self.asks.len();
        self.sent = asked.map(|p| self.ask(p).map_err(|e| (step, p, e))).collect::<Result<_, _>>()?;
        Ok(())
    }

    /// The coordinator's move on the replies in sent.
    pub fn relay(&mut self) {
        let (t, a, coin) = (self.keys.len(), self.keys[0].active().len(), self.shape.coin);
        let (c, sent, s) = (&mut self.c, &self.sent, &mut self.session);
        (self.step, self.asks) = match self.step {
            Step::Start | Step::Engines(_) => {
                let round = if let Step::Engines(r) = self.step { r + 1 } else { 1 };
                if round == 1 {
                    let (pid, source) = (self.pools[0].pid().unwrap(), Source::Middle(self.off));
                    self.masked = deal_coins(&self.keys, &pid, self.shape.layout(), source, &[0; 32]);
                }
                match c.engines(sent).unwrap() {
                    After::Engines(m) => (Step::Engines(round), m),
                    After::Roots(m) => {
                        c.deal(self.masked.clone());
                        (Step::Roots, m)
                    }
                }
            }
            Step::Roots => (Step::Toss, c.rooted(&sent[..a]).unwrap()),
            Step::Toss => (Step::Echo, vec![c.tossed(sent).unwrap(); t]),
            Step::Echo => (Step::Ready, c.echoed(sent).unwrap()),
            Step::Ready => (Step::Commit, vec![c.commit(self.b); a]),
            Step::Commit => {
                let (session, m) = c.reveal(c.committed(self.b, sent).unwrap(), CTX, MSG).unwrap();
                *s = Some(session);
                (Step::Reveal, vec![m; a])
            }
            Step::Reveal => (Step::Score, vec![c.revealed(s.as_mut().unwrap(), sent).unwrap(); a]),
            Step::Score => match c.scored(s.as_mut().unwrap(), sent, 0).unwrap() {
                Some((_, m)) => (Step::Prove, vec![m; a]),
                None => (Step::Done, Vec::new()),
            },
            Step::Prove => {
                (if coin { Step::Coin } else { Step::Open }, c.proved(s.as_mut().unwrap(), sent).unwrap())
            }
            Step::Coin => (Step::Second, vec![c.coined(s.as_mut().unwrap(), sent).unwrap(); a]),
            Step::Second => (Step::Open, c.folded(s.as_mut().unwrap(), sent).unwrap()),
            Step::Open => (Step::Answer, vec![c.opened(s.as_mut().unwrap(), sent).unwrap(); a]),
            Step::Answer => {
                self.signature = c.answered(s.take().unwrap(), sent).unwrap();
                if let Some(sig) = &self.signature {
                    harness::stock::assert_verifies(&self.keys[0].group().public.pk, CTX, MSG, sig);
                }
                (Step::Done, Vec::new())
            }
            Step::Done => (Step::Done, Vec::new()),
        };
    }

    /// Runs up to a step, or to the end of the block.
    pub fn until(&mut self, step: Step) -> Result<(), (Step, usize, Abort)> {
        while self.step != step && self.step != Step::Done {
            self.next()?;
        }
        Ok(())
    }

    /// Runs to the end of the block, and says whether it signed.
    pub fn signs(&mut self) -> Result<bool, (Step, usize, Abort)> {
        self.until(Step::Done).map(|()| self.signature.is_some())
    }
}
