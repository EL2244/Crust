//! Test vectors, pinned in vectors/glaze-groups.txt. WRITE_VECTORS=1 writes the file anew.
#[allow(dead_code)]
mod common;

use glaze_groups::copies::{Seeds, Source};
use glaze_groups::deal::Deal;
use glaze_groups::rests::Table;
use glaze_groups::sets;
use glaze_joined::rows;
use harness::vectors::Vectors;

fn wide(x: &[[i64; 256]]) -> Vec<u8> {
    x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()
}

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-groups.txt");
    let mut v = Vectors::open(path, "glaze-groups: rows, classes, draws on fixed seeds, and two deals.");
    for row in rows::GROUPED {
        let (n, x, class) =
            (row.core.number, rows::follows(&row).numbers, common::class(&[row.core.number], &[]));
        v.text(&format!("row {n}"), &format!("m0 {} b {} n1 {} constant {}", x.m0, x.b, x.n1, x.constant));
        v.digest(&format!("record {n}"), &rows::record(&row));
        v.text(
            &format!("steps {n}"),
            &format!("{:?}", (1..=class.m()).map(|z| class.steps(z)).collect::<Vec<_>>()),
        );
        v.text(
            &format!("weights {n}"),
            &format!("{:?}", &class.weights(row.core.signers).unwrap()[..class.m()]),
        );
        v.bytes(&format!("class {n}"), &class.digest());
        // Party 1, whose own seed has 32 bytes of value 255 and whose seed x has 32 bytes of value x mod 251.
        let shared = (0..class.seeds()).map(|x| [(x % 251) as u8; 32]).collect();
        let (seeds, source) =
            (Seeds { own: Box::new([255; 32]), shared }, Source::new(&class, &[1; 64], &[2; 64]));
        let (mut root, mut drawn) = ([0; 64], [0; 64]);
        source.root(1, &seeds, 0b110, &mut root);
        Table::new(&source, 1, &seeds).unwrap().drawn(&mut drawn).unwrap();
        v.bytes(&format!("root of 1 and 2 at {n}"), &root);
        v.bytes(&format!("drawn at {n}"), &drawn);
        v.digest(&format!("part at {n}"), &wide(&source.part(1, &seeds, &[3; 64]).unwrap()));
        let set = sets::all(class.n()) ^ sets::all(class.n() + 1 - row.core.signers + 1) | 0b11;
        v.digest(
            &format!("rest at {n}"),
            &wide(&Table::new(&source, 1, &seeds).unwrap().rest(set).unwrap().x),
        );
        // The same seeds at party N / 2, with the lowest and the highest parties idle.
        let (i, idle) = (class.n() / 2, class.n() - row.core.signers);
        let set = sets::all(class.n() - idle / 2) ^ sets::all(idle - idle / 2);
        v.digest(
            &format!("middle rest at {n}"),
            &wide(&Table::new(&source, i, &seeds).unwrap().rest(set).unwrap().x),
        );
    }
    for (list, sets) in [(&[148u8][..], &[][..]), (&[142, 145], &[(1 << 17) - 1, (1 << 25) - 1])] {
        let class = common::class(list, sets);
        let stores = common::unchecked(Deal::new(&class, &[4; 64], &[5; 64]).unwrap());
        let read = glaze_groups::store::Store::read(stores[1].record(), 1, &stores[1].write()).unwrap();
        let key = read.drawn().unwrap().key(list[0], &(0..class.t()).collect::<Vec<_>>()).unwrap();
        v.bytes(&format!("kid of a deal at {}", list[0]), &stores[1].record().kid());
        v.digest(&format!("store of party 1 at {}", list[0]), &stores[1].write());
        v.bytes(&format!("own key of party 1 at {}", list[0]), &key.pairs[1]);
        v.digest(&format!("share of party 1 at {}", list[0]), &wide(&key.share));
        v.digest(&format!("kappa of party 1 at {}", list[0]), &key.kappa().map(i32::to_le_bytes).concat());
    }
    let tossed = common::class_in(glaze_joined::form::Form::TOSSED, &[142, 145], &[]);
    v.bytes("class of 142 and 145 in the tossed form", &tossed.digest());
    v.finish();
}
