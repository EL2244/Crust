//! A dealt key on small groups on the simulated network, where the dealer stands in the place of the coordinator.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use rime_earned::groups::{self, Deal, Dealt, Receiver, Use};
use rime_earned::{Abort, Group, Row, Signer};

/// The lasting seeds of the parties and of the dealer, and the description that names them.
pub struct Committee {
    pub seeds: Vec<[u8; 64]>,
    pub dealer: [u8; 64],
    pub description: Vec<u8>,
}
/// The enrolments of these seeds.
pub fn enrolled(seeds: &[[u8; 64]]) -> Vec<Vec<u8>> {
    seeds.iter().map(|s| groups::enrol(s).expect("keys")).collect()
}
impl Committee {
    pub fn new(row: &Row, seeds: Seeds, serial: u64) -> Committee {
        let own: Vec<[u8; 64]> = (0..row.parties()).map(|i| seeds.get("seed", i, 0)).collect();
        let dealer = seeds.get("dealer", 0, 0);
        let purpose = Use::Deal(groups::dealer_key(&dealer).expect("a key"));
        Committee {
            description: groups::describe(row, &purpose, serial, &enrolled(&own)),
            seeds: own,
            dealer,
        }
    }
    /// The receiver of party i on bytes of one value, with its ask.
    pub fn receiver(&self, i: usize, fresh: u8) -> (Receiver, Vec<u8>) {
        Receiver::start(&self.seeds[i], &self.description, &[fresh; 64]).expect("a receiver")
    }
    /// The asks of these receivers.
    pub fn asks(&self, fresh: u8) -> Vec<Vec<u8>> {
        (0..self.seeds.len()).map(|i| self.receiver(i, fresh).1).collect()
    }
}
/// Steps 6 and 7, with the digests on the given number of threads.
pub fn hand_out(deal: Deal, n: usize, threads: u64) -> Result<Dealt, Abort> {
    let threads = threads.max(1) as usize;
    let mut drawn: Vec<_> = std::thread::scope(|scope| {
        let d = &deal;
        let part = |k| move || (k..n).step_by(threads).map(|i| (i, d.drawn(i))).collect::<Vec<_>>();
        if threads == 1 {
            return part(0)();
        }
        let jobs: Vec<_> = (0..threads).map(|k| scope.spawn(part(k))).collect();
        jobs.into_iter().flat_map(|job| job.join().expect("a part ends")).collect()
    });
    drawn.sort_by_key(|x| x.0);
    deal.finish(drawn.into_iter().map(|x| x.1).collect::<Result<_, _>>()?)
}

/// What a deal leaves.
#[derive(Clone)]
pub struct Keys {
    pub description: Vec<u8>,
    pub kid: [u8; 64],
    pub record: Vec<u8>,
    /// The key of each host for keyed tags, and its string.
    pub host_keys: Vec<[u8; 32]>,
    pub strings: Vec<Vec<u8>>,
}
impl Keys {
    /// A deal, with the dealer's digests on the given number of threads.
    pub fn make(meter: &mut Meter, row: &Row, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let (c, n) = (Committee::new(row, seeds, 1), row.parties());
        let mut parties: Vec<_> =
            (0..n).map(|i| (c.seeds[i], seeds.get::<32>("guard", i, 0), None)).collect();
        let everyone: Vec<usize> = (0..n).collect();
        meter.begin(Phase::Keygen);
        let asks = meter.round(&everyone, &mut parties, To::All(&[]), |i, p, _| {
            let (receiver, ask) = Receiver::start(&p.0, &c.description, &seeds.get("link", i, 0))?;
            p.2 = Some(receiver);
            Ok::<_, Abort>(ask)
        });
        let asks = all(asks).map_err(super::silent)?;
        let dealt = meter.coordinator(|| {
            hand_out(Deal::new(&c.dealer, &c.description, &asks, &seeds.get("deal", 0, 0))?, n, threads)
        });
        let dealt = dealt.map_err(|e| format!("{e:?}"))?;
        let taken = meter.deliver(&everyone, &mut parties, To::Each(&dealt.parcels), |_, p, parcel| {
            let taken = p.2.take().ok_or(Abort::Refused)?.take(parcel, &p.1).map_err(|e| e.why())?;
            Ok::<_, Abort>((*taken.kid(), taken.string().to_vec()))
        });
        let taken = all(taken).map_err(super::silent)?;
        assert!(taken.iter().all(|x| x.0 == dealt.kid));
        Ok(Keys {
            description: c.description,
            kid: dealt.kid,
            record: dealt.record,
            host_keys: parties.iter().map(|p| p.1).collect(),
            strings: taken.into_iter().map(|x| x.1).collect(),
        })
    }
    pub fn group(&self) -> Box<Group> {
        groups::group(&self.description, &self.kid, &self.record).expect("a group")
    }
    pub fn signer(&self, i: usize) -> Signer {
        groups::load(&self.description, &self.kid, i as u16, &self.strings[i], &self.host_keys[i])
            .expect("a key")
    }
    /// The bytes that a party stores: description, the host's key, string and kid.
    pub fn stored(&self) -> usize {
        self.description.len() + 32 + self.strings[0].len() + 64
    }
}
