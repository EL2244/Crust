//! The run for ct.sh: keys, batches with new and carried items, and all steps of signing, in the form with joint
//! masks too, and the calls of an import on stored keys, strings that come again and digests beside reports.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::{Meter, seed::Seeds};
use mldsa::Set::MlDsa65;
use nunatak_cores::import;
use nunatak_cores::key::Share;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

fn main() {
    // On these seeds each run is short.
    let seeds = Seeds::Run(12);
    for (form, long) in [(Form::Exact, Long::Aes), (Form::Coarse, Long::Keccak)] {
        let (p, mut m) = (Profile::row(form, 1, 3, 3).unwrap(), Meter::new(3));
        let (keys, record) = common::keys::set_up(&mut m, &common::terms(&p, long), seeds).unwrap();
        let shares = common::keys::generate(&mut m, &p, (&keys, &record), seeds, 0).unwrap();
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        World::of(stored, keys, seeds).sign(&mut m, b"", b"m", 2).unwrap();
    }
    // Slots, packed squares, m_0 with a release modulo q, and approvals.
    let p = Profile::packed(Form::Exact, 3, 3).unwrap().approved_by(1).unwrap();
    let mut m = Meter::new(p.n);
    let mut world = World::generated(&mut m, &p, Long::Aes, seeds).unwrap();
    world.take_turn(0);
    world.sign(&mut m, b"", b"m", 2).unwrap();
    // Chains of several lines, on slots in the coarse form, and on one slot with the squares of m'_0. The last four
    // rows take points in GF(256).
    for (p, run) in [
        (Profile::packed(Form::Coarse, 2, 3), 1),
        (Profile::row(Form::Exact, 6, 13, 3), 4),
        (Profile::row(Form::Exact, 1, 16, 3), 4),
        (Profile::row(Form::Coarse, 1, 16, 3), 9),
        (Profile::packed(Form::Exact, 4, 3), 6),
        (Profile::packed(Form::Coarse, 4, 3), 6),
    ] {
        let p = p.unwrap();
        let (mut world, mut m) = (World::dealt(&p, Long::Aes, Seeds::Run(run)), Meter::new(p.n));
        world.sign(&mut m, b"", b"m", 1).unwrap();
    }
    // The stored forms of the owner's keys, and the test of its copy.
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], zeroize::Zeroizing::new(vec![0; MlDsa65.sk_len()]));
    assert!(mldsa::keygen(MlDsa65, &seeds.get("key", 0, 0), &mut pk, &mut sk));
    let (kept, link): (_, [u8; 32]) = (import::keep(&sk), seeds.get("link", 0, 0));
    assert!(import::read_link(&import::keep_link(&link)).is_ok());
    import::test_copy(&p, &kept, &ct::open(mldsa::hash::tr(&pk))).unwrap();
    // A holder's test of its string and of one with another last element, and the digest beside its report.
    let (p, fresh) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), seeds.get("split", 0, 0));
    let (terms, record) = (common::terms(&p, Long::Aes), common::record::Record::dealt(3));
    let k = record.deal(&terms, &seeds.get("set-up", 0, 0)).remove(0);
    let b = import::split(&p, &terms, (&record.kems, &[9; 64], &k.name), &kept, &fresh).unwrap().remove(0);
    ct::open_slice(&pk);
    let own = record.with(&k);
    let share = import::take(&p, (&[9; 64], &[]), own, &pk, &b, &seeds.get("own", 0, 0)).unwrap();
    let mut other = b.clone();
    other.truncate(b.len() - 64);
    other[b.len() - 96] ^= 1;
    seed_engine::hash::end("nunatak-cores/string", &mut other);
    assert!(import::holds(&share, &k, &b) && !import::holds(&share, &k, &other));
    let digest = import::handed(&share);
    assert!(import::matched(&b, 0, &digest[..]) && !import::matched(&other, 0, &digest[..]));
}
