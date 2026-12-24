//! Batches among all parties with no pool and no rules on items, and the values in the clear behind their points.
use harness::meter::{Meter, Phase, To};
use mldsa::ring;
use nunatak_cores::Abort;
use nunatak_cores::batch::{Batch, Watch};
use nunatak_cores::items::{Item, Made, Name, Order, Seen};
use nunatak_cores::key::Share;
use nunatak_cores::layout::Layout;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, members};
use seed_engine::run::Run;
use seed_engine::{Set, fq};

pub struct Rig {
    pub p: Profile,
    pub shares: Vec<Share>,
    pub keys: Vec<Keys>,
    pub signers: Set,
    pub preparers: Set,
    /// The items of each holder, by name.
    pub held: Vec<Vec<(Name, Item)>>,
    pub meter: Meter,
    pub runs: u64,
}

type Replies<'a> = &'a mut dyn FnMut(usize, &Layout, &Plan, &mut [Vec<u8>]);

/// What a test may change: rules of the engine, the values of each party's run, and the replies.
pub struct Moves<'a> {
    pub rules: u64,
    pub party: &'a (dyn Fn(usize, bool, &Layout, &mut Run) + Sync),
    pub replies: Replies<'a>,
}

/// The end of a batch: what each preparer holds, in rising order, and what the coordinator saw.
pub struct End {
    pub made: Vec<Result<Made, Abort>>,
    pub seen: Option<Seen>,
}

impl Rig {
    /// The last 2f + 1 holders prepare, and every other one of them signs.
    pub fn new(form: Form, f: usize, n: usize, stages: usize) -> Rig {
        Rig::of(Profile::row(form, f, n, stages).unwrap())
    }

    pub fn of(p: Profile) -> Rig {
        let (n, f, record) = (p.n, p.f, crate::record::Record::dealt(p.n));
        let (seed, fresh) = (harness::seed::fixed("rig/key", 0), harness::seed::fixed("rig/split", 0));
        let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.slots };
        let keys = record.deal(&terms, &harness::seed::fixed("rig/seeds", 0));
        let shares = crate::deal::deal(&p, (&keys, &record), &seed, &fresh).unwrap();
        let first = n - p.preparers();
        let (signers, preparers) =
            ((0..=f).map(|i| 1 << (first + 2 * i)).sum(), ((1 << p.preparers()) - 1) << first);
        let held = (0..n).map(|_| Vec::new()).collect();
        Rig { p, shares, keys, signers, preparers, held, meter: Meter::new(n), runs: 0 }
    }

    /// An order of new items only.
    pub fn fresh(&self, attempts: usize) -> Order {
        let approvers =
            members(self.preparers & !self.signers)[..self.p.approvers].iter().map(|a| 1 << a).sum();
        Order { signers: self.signers, approvers, attempts: vec![vec![None; 1 + self.p.stages]; attempts] }
    }

    pub fn item(&self, j: usize, name: &Name) -> &Item {
        &self.held[j].iter().find(|x| x.0 == *name).expect("a held item").1
    }

    pub fn run(&mut self, order: &Order) -> End {
        self.play(order, Moves { rules: 0, party: &|_, _, _, _| {}, replies: &mut |_, _, _, _| {} })
    }

    /// One batch. The items of those that pass join what they hold.
    pub fn play(&mut self, order: &Order, moves: Moves) -> End {
        self.runs += 1;
        let (ids, group, runs) = (members(self.preparers), self.shares[0].group().clone(), self.runs);
        let seed = |j: usize| harness::seed::fixed(&format!("rig/salt/{j}"), runs);
        let salts: Vec<Salt> = ids.iter().map(|&j| Salt::draw(&self.keys[j], &group.kid, &seed(j))).collect();
        let request = Request {
            kid: group.kid,
            setup: self.keys[0].name,
            preparers: self.preparers,
            outsiders: 0,
            body: order.encode(),
            salts: salts.iter().map(Salt::bytes).collect(),
        };
        let (p, held, rules) = (self.p, &self.held, moves.rules);
        let names: Vec<Name> = order.attempts.iter().flatten().flatten().copied().collect();
        let find = |j: usize, name| &held[j].iter().find(|x| x.0 == name).expect("a held item").1;
        let items = |j: usize| names.iter().map(|&name| find(j, name)).collect::<Vec<&Item>>();
        let one = items(ids[0]);
        let rid = |b| one[names.iter().position(|n| n.batch == b).unwrap()].rid;
        let rids: Vec<_> = order.batches().into_iter().map(rid).collect();
        let g: Vec<Vec<u8>> = one.iter().filter(|x| x.part == 0).map(|x| x.g.clone()).collect();
        let terms = self.keys[0].terms;
        let mut watch = Watch::new(&group, &terms, &request, order, &rids, &g).unwrap();
        let (layout, plan) = Layout::new(&self.p, &terms, self.preparers, order).unwrap();
        let mut meter = std::mem::replace(&mut self.meter, Meter::new(0));
        meter.begin(Phase::Offline);
        meter.round(&ids, &mut vec![(); self.p.n], To::All(&[]), |_, _, _| Ok::<_, ()>(vec![0; 64]));
        let (shares, keys) = (&self.shares, &self.keys);
        let mut sent = meter.round_by_value(&ids, salts, To::All(&request.encode()), |j, salt, bytes| {
            let (request, fresh) =
                (Request::decode(bytes)?, harness::seed::fixed("rig/fresh", runs * 32 + j as u64));
            let order = Order::decode(&p, &request.body)?;
            Batch::start_without(&shares[j], &keys[j], salt, &request, &order, &items(j), &fresh, rules)
        });
        let plain = |e| if let harness::Silence::Aborted(e) = e { e } else { Abort::Order };
        let (mut round, party) = (0, moves.party);
        let end = loop {
            let all = match harness::meter::all(sent) {
                Ok(all) => all,
                Err((_, why)) => {
                    break End { made: ids.iter().map(|_| Err(plain(why.clone()))).collect(), seen: None };
                }
            };
            let (batches, messages): (Vec<Batch>, Vec<Vec<u8>>) = all.into_iter().unzip();
            let mut replies =
                meter.coordinator(|| watch.round(&messages)).expect("messages of the right form");
            (moves.replies)(round, &layout, &plan, &mut replies);
            if let Some(seen) = meter.coordinator(|| watch.seen(&group)) {
                let made = meter
                    .deliver_by_value(&ids, batches, To::Each(&replies), |j, b, m| b.finish(&shares[j], m));
                break End { made: made.into_iter().map(|x| x.map_err(plain)).collect(), seen: Some(seen) };
            }
            sent = meter.round_by_value(&ids, batches, To::Each(&replies), |j, mut b, m| {
                let out = b.step_with(&shares[j], &keys[j], m, &mut |after, l, run| party(j, after, l, run));
                out.map(|out| (b, out))
            });
            round += 1;
        };
        self.meter = meter;
        let mut made = end.made;
        for (&j, x) in ids.iter().zip(&mut made).filter_map(|(j, x)| Some((j, x.as_mut().ok()?))) {
            let batch = x.digest;
            self.held[j].extend(x.items.drain(..).map(|(index, item)| (Name { batch, index }, item)));
        }
        End { made, seen: end.seen }
    }

    /// The values behind points of residues of the parties of a set, in rising order. All sets of f + 1 neighbours must
    /// give the same values.
    pub fn residues(&self, set: Set, points: &[&[u32]]) -> Vec<u32> {
        let open = |panel: &[usize], points: &[&[u32]]| {
            let weights: Vec<u32> = panel.iter().map(|&j| fq::lagrange(set_of(panel), j)).collect();
            let one =
                |l: usize| (0..panel.len()).fold(0, |s, i| ring::add(s, ring::mul(weights[i], points[i][l])));
            (0..points[0].len()).map(one).collect::<Vec<u32>>()
        };
        self.agreed(set, points, open)
    }

    /// The places of a core in each slot, rising.
    pub fn slots(p: &Profile) -> Vec<Vec<usize>> {
        let block =
            |s, at: usize| p.runs(p.block(), s).into_iter().flat_map(move |(l, len)| at + l..at + l + len);
        (0..p.slots).map(|s| (0..p.stages).flat_map(|i| block(s, i * p.block())).collect()).collect()
    }

    /// The same for bits of a core, one value for each place.
    pub fn bits(&self, set: Set, points: &[&[u64]]) -> Vec<u32> {
        let (e, mut slot) = (self.p.small(), [0; 1536]);
        Rig::slots(&self.p).iter().enumerate().for_each(|(s, all)| all.iter().for_each(|&l| slot[l] = s));
        let open = |panel: &[usize], points: &[&[u64]]| {
            let (words, mut out) = (points[0].len() / e.m, vec![0u32; points[0].len() / e.m * 64]);
            for (i, &j) in panel.iter().enumerate() {
                for c in 0..e.m {
                    let weight = |s| e.mul(e.lagrange_at(set_of(panel), j, self.p.slot(s)), 1 << c) as u32;
                    let column: Vec<u32> = (0..self.p.slots).map(weight).collect();
                    (0..out.len()).for_each(|l| {
                        out[l] ^= column[slot[l]] * (points[i][c * words + l / 64] >> (l % 64) & 1) as u32
                    });
                }
            }
            assert!(out.iter().all(|&x| x < 2), "a value is a bit");
            out
        };
        self.agreed(set, points, open)
    }

    fn agreed<T>(&self, set: Set, points: &[&[T]], open: impl Fn(&[usize], &[&[T]]) -> Vec<u32>) -> Vec<u32> {
        let (all, t) = (members(set), self.p.t());
        let first = open(&all[..t], &points[..t]);
        assert!(
            (1..=all.len() - t).all(|i| open(&all[i..i + t], &points[i..i + t]) == first),
            "points fit degree f"
        );
        first
    }
}

fn set_of(panel: &[usize]) -> Set {
    panel.iter().map(|j| 1 << j).sum()
}
