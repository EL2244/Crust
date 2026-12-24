//! Sealed keys and programs.
use super::programs::{Adder, Exact, Spread, spare};
use super::{End, Play, dealt, parties, terms};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use seed_engine::hash::Digest;
use seed_engine::keys::{Keys, Terms};
use seed_engine::program::Plan;
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, Set, sealed};

pub const BUILD: Digest = [5; 64];

pub fn attached(t: &Terms, seeds: Seeds) -> Vec<Keys> {
    let seal = |k: Keys| {
        let lasting = seeds.get("lasting", k.me, 0);
        sealed::attach(k, &lasting, &mut seed_engine::sealed::Process::new(&BUILD)).unwrap()
    };
    dealt(t, seeds).into_iter().map(seal).collect()
}

/// The start of holder j, on these bytes.
pub fn start(t: &Terms, j: usize, seeds: Seeds, fresh: &[u8; 64]) -> Result<(Setup, Vec<u8>), Abort> {
    let kems: Vec<_> = (0..t.n).map(|l| setup::kem_key(&seeds.get("kem", l, 0))).collect();
    let t = Terms { holders: setup::holders(&kems).unwrap(), ..*t };
    Setup::sealed(
        &t,
        j,
        &kems,
        &seeds.get("kem", j, 0),
        (&seeds.get("lasting", j, 0), &mut seed_engine::sealed::Process::new(&BUILD)),
        fresh,
    )
}

/// Keys from a sealed set-up on bytes that all know. A holder's refusal or silence in a step counts as Test.
pub fn set_up(m: &mut Meter, t: &Terms, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    let ids: Vec<_> = (0..t.n).collect();
    m.begin(Phase::Keygen);
    let first = |j, (), _: &[u8]| start(t, j, seeds, &[0; 64]);
    let mut next = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(next).map_err(|_| Abort::Test)?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(t, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b));
            let read = |k: &Keys| sealed::load(&k.encode(), &mut sealed::Process::new(&BUILD));
            return all(ends).map_err(|_| Abort::Test)?.iter().map(read).collect();
        }
        next = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

type Check = Box<dyn Fn(&End) + Sync>;

/// A program of one of three kinds, under guards or plain.
pub struct Case {
    pub terms: Terms,
    pub plan: Plan,
    play: Box<dyn Play>,
    /// All outputs, and those that lie under the check.
    check: [Check; 2],
}

impl Case {
    /// Lists, a link and loose places beside an outsider; sums and a cut; slots.
    pub fn new(kind: usize, t: Option<Terms>, guards: Set, lean: bool) -> Case {
        let t = t.unwrap_or([terms(6, 2), terms(5, 2), spare(1)][kind]);
        let (play, check): (Box<dyn Play>, [Check; 2]) = match kind {
            0 => {
                let make = || Adder::new(&t, parties(2, 5, 6), 40).unwrap();
                let (a, b) = (make(), make());
                let checked = move |end: &End| assert_eq!(b.wrong(end), 0);
                (Box::new(make()), [Box::new(move |end| a.check(end)), Box::new(checked)])
            }
            1 => {
                let make = || Exact::new(&t, parties(2, 5, 5), 44).unwrap();
                let (a, b) = (make(), make());
                let checked = move |end: &End| assert_eq!((b.wrong(end), b.outside(end)), (0, 0));
                (Box::new(make()), [Box::new(move |end| a.check(end)), Box::new(checked)])
            }
            _ => {
                let all = |a: Spread| move |end: &End| assert_eq!(a.wrong(end), (0, 0));
                let [a, b, play] = [0; 3].map(|_| Spread::new(&t, 40));
                (Box::new(play), [Box::new(all(a)), Box::new(all(b))])
            }
        };
        let plan = play.plan().clone();
        let plan = if guards == 0 { plan } else { plan.guarded(guards, lean) };
        Case { terms: t, plan, play, check }
    }

    pub fn check(&self, end: &End) {
        (self.check[0])(end)
    }

    pub fn checked(&self, end: &End) {
        (self.check[1])(end)
    }
}

impl Play for Case {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        self.play.before(me, run)
    }
}
