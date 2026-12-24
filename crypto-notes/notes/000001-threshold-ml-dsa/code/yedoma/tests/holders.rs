//! Key generation and import take keys of the holders in the caller's record alone, and the meter counts the coordinator's part.
mod common;

use common::keys::Record;
use common::{OWNER, World, keys};
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use seed_engine::firm::claims;
use seed_engine::hash;
use seed_engine::keys::{Keys, Long, Origin, Terms};
use seed_engine::setup::Setup;
use yedoma::Abort;
use yedoma::import::{keep, split, take};
use yedoma::key::GROUP_BYTES;
use yedoma::keygen::Keygen;
use yedoma::profile::Profile;

const SEEDS: Seeds = Seeds::Fixed("holders");
const REFUSED: Option<Abort> = Some(Abort::Order);

/// Holder 1 takes a string for its set-up that names this digest of the holders.
fn taken(p: &Profile, keys: &Keys, named: &[u8; 64]) -> Option<Abort> {
    let ((pk, sk), record) = (common::stock_key(&[1; 32]), Record::run(p.n, SEEDS));
    let names = (&record.kems[..], OWNER, &keys.name);
    let mut b = split(p, &record.named(&keys.terms), names, &keep(&sk), &[2; 64]).unwrap()[1].to_vec();
    b.truncate(b.len() - 64);
    b[8..72].copy_from_slice(named);
    b[72..136].fill(0);
    let name = &b[GROUP_BYTES + 1..GROUP_BYTES + 65];
    let kid = hash::digest(
        "yedoma/import",
        &[&Origin::of(OWNER).encode()[1..], &keys.name, name, &b[..GROUP_BYTES]],
    );
    b[72..136].copy_from_slice(&kid);
    hash::end("yedoma/string", &mut b);
    take(p, (OWNER, &[]), record.with(keys), &pk, &b).err()
}

#[test]
fn firm_keys_and_keys_among_strangers_are_refused() {
    let p = Profile::packed(1);
    let (terms, record) = (common::terms(&p, Long::Aes), Record::run(p.n, SEEDS));
    let holders = record.named(&terms).holders;
    let firm = |t: &Terms, j: usize, kems: &[Vec<u8>], own: &[u8; 64], fresh: &[u8; 64]| {
        let t = Terms { holders: claims::holders(&t.holders, &[3; 64]), ..*t };
        Setup::firm(&t, j, (kems, &[3; 64]), own, fresh)
    };
    let sets = [
        keys::set_up(&mut Meter::new(p.n), &terms, SEEDS),
        keys::set_up_by(&mut Meter::new(p.n), &terms, SEEDS, &firm).map(|x| x.0),
        keys::set_up(&mut Meter::new(p.n), &terms, Seeds::Fixed("strangers")),
    ];
    for (i, set) in sets.map(Result::unwrap).iter().enumerate() {
        let (own, want) = (&set[1], if i == 0 { None } else { REFUSED });
        assert_eq!(Keygen::new(&p, record.with(own), &[4; 64]).err(), want);
        assert_eq!([taken(&p, own, &own.terms.holders), taken(&p, own, &holders)], [want; 2]);
        assert_eq!(taken(&p, own, &[8; 64]), REFUSED);
        let (sk, names) = (common::stock_key(&[1; 32]).1, (&record.kems[..], OWNER, &own.name));
        assert_eq!(split(&p, &own.terms, names, &keep(&sk), &[2; 64]).err(), want);
    }
}

/// Lists in another order, of another length or with a key of another length, and the digest in place of the list.
#[test]
fn other_lists_of_keys_are_refused() {
    let (p, (pk, sk)) = (Profile::least(1), common::stock_key(&[1; 32]));
    let own = keys::set_up(&mut Meter::new(3), &common::terms(&p, Long::Aes), SEEDS).unwrap().remove(1);
    let all = Record::run(4, SEEDS).kems;
    let dealt = split(&p, &own.terms, (&all[..3], OWNER, &own.name), &keep(&sk), &[2; 64]).unwrap();
    let joined = vec![all[..2].concat(), all[2].clone(), vec![]];
    let turned = vec![all[1].clone(), all[0].clone(), all[2].clone()];
    let copied = vec![own.terms.holders.to_vec()];
    for (i, kems) in [&all[..3], &all[..2], &all, &joined, &turned, &copied, &[]].into_iter().enumerate() {
        let want = if i == 0 { None } else { REFUSED };
        assert_eq!(Keygen::new(&p, (&own, None, kems), &[4; 64]).err(), want);
        assert_eq!(take(&p, (OWNER, &[]), (&own, None, kems), &pk, &dealt[1]).err(), want);
        assert_eq!(split(&p, &own.terms, (kems, OWNER, &own.name), &keep(&sk), &[2; 64]).err(), want);
    }
    // A dealer may write the digest of four keys into terms for three holders.
    let wide = Record::dealt(4, SEEDS);
    let dealt = wide.deal(&own.terms, &[1; 64]).remove(1);
    assert_eq!(Keygen::new(&p, wide.with(&dealt), &[4; 64]).err(), REFUSED);
}

#[cfg(feature = "sealed")]
#[test]
fn sealed_keys_among_strangers_are_refused() {
    let p = Profile::least(1).under(yedoma::sealed::Seals::All);
    for (seeds, want) in [(SEEDS, None), (Seeds::Fixed("strangers"), REFUSED)] {
        let mut set =
            keys::set_up_sealed(&mut Meter::new(p.n), &common::terms(&p, Long::Aes), seeds).unwrap();
        assert_eq!(taken(&p, &set[1], &set[1].terms.holders), want);
        let kems = Record::run(p.n, SEEDS).kems;
        assert_eq!(Keygen::sealed(&p, (&mut set[1], None, &kems), &[4; 64]).err(), want);
    }
}

/// The meter counts the plan of the coordinator, which it makes before a holder refuses to start, and its start.
#[test]
fn the_meter_counts_the_plan_and_the_start_of_the_coordinator() {
    let (p, mut m) = (Profile::least(1), Meter::new(3));
    let set = keys::set_up(&mut Meter::new(3), &common::terms(&p, Long::Aes), SEEDS).unwrap();
    let record = Record::run(3, SEEDS);
    m.begin(Phase::Keygen);
    let all = [p, p, Profile::least(2)];
    assert!(keys::generate_with(&mut m, &all, (&set, &record), SEEDS, 0, 0, &mut |_, _, _| {}).is_err());
    assert!(m.of(Phase::Keygen).coordinator_cpu > 0.0);
    #[cfg(feature = "sealed")]
    let set = {
        let (p, mut m, mut set) = (p.under(yedoma::sealed::Seals::All), Meter::new(3), set);
        m.begin(Phase::Keygen);
        assert!(keys::generate_sealed(&mut m, &p, (&mut set, &record), SEEDS).is_err());
        assert!(m.of(Phase::Keygen).coordinator_cpu > 0.0);
        set
    };
    m.begin(Phase::Reshare);
    World::on(&mut m, common::deal(&p, (&set, &record), &[1; 32], &[2; 64]).unwrap(), set, SEEDS);
    assert!(m.of(Phase::Reshare).coordinator_cpu > 0.0);
}
