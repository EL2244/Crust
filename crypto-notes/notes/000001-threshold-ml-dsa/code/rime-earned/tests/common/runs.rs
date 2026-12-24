//! Keys on small groups from the five rounds.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use rime_earned::groups::run::{self, KeyGen, Next, Relay};
use rime_earned::groups::{self, Use};
use rime_earned::{Abort, Group, Row, Signer};

/// What a run leaves: the public strings, and the string and the host's key of each party.
#[derive(Clone)]
pub struct Keys {
    pub description: Vec<u8>,
    pub kid: [u8; 64],
    pub record: Vec<u8>,
    pub certificate: Vec<u8>,
    pub strings: Vec<Vec<u8>>,
    pub host_keys: Vec<[u8; 32]>,
}

/// The lasting seeds and the description for runs.
pub fn enrolled(row: &Row, seeds: Seeds) -> (Vec<[u8; 64]>, Vec<u8>) {
    let own: Vec<[u8; 64]> = (0..row.parties()).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(|s| groups::enrol(s).expect("keys")).collect();
    (own, groups::describe(row, &Use::Runs, 0, &keys))
}

impl Keys {
    /// One run through the meter, and the Load of each party.
    pub fn make(meter: &mut Meter, row: &Row, seeds: Seeds, _threads: u64) -> Result<Keys, String> {
        let (own, description) = enrolled(row, seeds);
        let (text, everyone) = (|e| format!("{e:?}"), (0..own.len()).collect::<Vec<_>>());
        let host_keys: Vec<[u8; 32]> = everyone.iter().map(|&i| seeds.get("guard", i, 0)).collect();
        meter.begin(Phase::Keygen);
        let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(text)?;
        let moves = meter.round_by_value(&everyone, vec![(); own.len()], To::All(&[]), |i, (), _| {
            KeyGen::start(&own[i], &description, 1, &seeds.get("run", i, 0))
        });
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = all(moves).map_err(super::silent)?.into_iter().unzip();
        for _ in 0..3 {
            let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
            let moves =
                meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
                    Next::Round(k, out) => Ok((k, out)),
                    Next::Certified(_) => Err(Abort::Refused),
                });
            (runs, sent) = all(moves).map_err(super::silent)?.into_iter().unzip();
        }
        let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
        let moves =
            meter.round_by_value(&everyone, runs, To::Each(&replies), |i, k, m| match k.reply(m)? {
                Next::Certified(done) => {
                    let disk = (*done.kid(), done.string(&host_keys[i])?.bytes().to_vec());
                    Ok((disk, done.release()))
                }
                Next::Round(..) => Err(Abort::Refused),
            });
        let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(super::silent)?.into_iter().unzip();
        let mut replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
        let (record, kid) = meter.coordinator(|| relay.record()).map_err(text)?;
        let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (kid, string), m| {
            let gid = *run::load(&description, &kid, i as u16, &string, &host_keys[i], m)?.group().gid();
            Ok((gid, string))
        });
        let (gids, strings): (Vec<_>, Vec<_>) = all(done).map_err(super::silent)?.into_iter().unzip();
        let certificate = replies.swap_remove(0);
        run::group(&description, &kid, &record, &certificate).map_err(text)?;
        assert!(gids.iter().all(|gid| *gid == kid), "all certified one key");
        Ok(Keys { description, kid, record, certificate, strings, host_keys })
    }
    pub fn group(&self) -> Box<Group> {
        run::group(&self.description, &self.kid, &self.record, &self.certificate).expect("a group")
    }
    /// The key of party i, as a new process loads it.
    pub fn signer(&self, i: usize) -> Signer {
        let (d, c) = (&self.description, &self.certificate);
        run::load(d, &self.kid, i as u16, &self.strings[i], &self.host_keys[i], c).expect("a key")
    }
    /// The bytes that a party stores: description, certificate, string, the host's key and kid.
    pub fn stored(&self) -> usize {
        self.description.len() + self.certificate.len() + self.strings[0].len() + 32 + 64
    }
}
