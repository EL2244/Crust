//! A whole run on fixed seeds, with the values that the vector files pin.
use crate::common;
use glaze_keygen::Alone;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;

pub fn run(v: &mut Vectors, name: &str, rows: &[u8], sets: &[u32], set: u32) {
    let (list, set, plain) = (common::list(rows, sets), common::members(set), rows[rows.len() - 1]);
    let mut meter = Meter::new(glaze::list::row(plain).unwrap().n).with_transcript();
    let made =
        common::generate(&mut meter, &list, Seeds::Fixed("vectors"), 0, &Alone).expect("the key passes");
    let head = 3 + rows.len() + 4 + 4 * sets.len();
    v.bytes(&format!("{name} class"), &made.description[head..head + 64]);
    v.digest(&format!("{name} description"), &made.description);
    v.bytes(&format!("{name} messages"), &meter.transcript());
    v.bytes(&format!("{name} names"), &made.strings[0][..288]);
    v.bytes(&format!("{name} kid"), made.record.kid());
    v.digest(&format!("{name} public key"), &made.record.public().pk);
    v.digest(&format!("{name} string of party 1"), &made.disk);
    let keys = made.keys(plain, &set, &Alone).unwrap();
    let bytes = |x: &[[i64; 256]]| x.iter().flatten().flat_map(|y| y.to_le_bytes()).collect::<Vec<_>>();
    v.digest(&format!("{name} share"), &bytes(&keys[1][0].share));
    v.digest(&format!("{name} rest"), &bytes(&keys[1][0].tested.rest.x));
    v.digest(&format!("{name} kappa"), &bytes(&[keys[1][0].tested.kappa]));
    v.digest(&format!("{name} pair keys"), keys[1][0].pairs.as_flattened());
    let mut group = std::sync::Arc::into_inner(made.record.group(plain, None).unwrap()).unwrap();
    *group.parts().per_block = 2;
    let sig = common::sign_quickly(&group.into(), keys, 6, Seeds::Fixed("vectors")).expect("signed");
    v.digest(&format!("{name} signature"), &sig);
}
