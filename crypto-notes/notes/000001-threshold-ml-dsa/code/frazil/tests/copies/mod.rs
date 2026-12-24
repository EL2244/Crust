//! The keys on which the plays by copies run.
use crate::common::{World, keys};
use frazil::key::Share;
use frazil::profile::Profile;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use std::sync::{Arc, Mutex, OnceLock};

/// New processes on the stored forms of a key from key generation, on a set-up with ML-KEM keys. One key serves all
/// plays on a profile.
pub fn generated(p: &Profile) -> World {
    type Made = Arc<OnceLock<World>>;
    static ALL: Mutex<Vec<(Profile, Made)>> = Mutex::new(Vec::new());
    let seeds = Seeds::Fixed("copies");
    let made = {
        let mut all = ALL.lock().unwrap();
        if all.iter().all(|x| x.0 != *p) {
            all.push((*p, Made::default()));
        }
        all.iter().find(|x| x.0 == *p).unwrap().1.clone()
    };
    let made = made.get_or_init(|| World::with_no_dealer(&mut Meter::new(p.n), p, Long::Aes, seeds));
    let stored = made.parties.iter().map(|x| x.secrets());
    let (shares, keys) = stored.map(|x| (Share::decode(&x.0.encode()).unwrap(), keys::again(x.1))).unzip();
    World::of(shares, keys, seeds, (0, 0))
}
