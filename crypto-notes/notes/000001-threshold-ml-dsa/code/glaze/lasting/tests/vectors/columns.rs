//! Vectors of trees, rows, columns and the store.
use glaze_lasting::params::Form;
use glaze_lasting::store::Loaded;
use glaze_lasting::trees::{self, Names, Node};
use glaze_lasting::zq::{self, Zq};
use glaze_lasting::{code, columns, deal};
use harness::vectors::Vectors;

fn packed(x: &[Zq]) -> Vec<u8> {
    let mut out = Vec::new();
    zq::pack(x, &mut out);
    out
}

#[test]
fn vectors() {
    let head = "glaze-lasting, sections 3 and 4. sid = 64 bytes 01, store = 64 bytes 02, grower 3, holder 5, use 0. Root c \
                = 32 bytes c, string k of side e = 32 bytes 2 k + e modulo 256, choice k = 1 if 3 divides k. Residue i = \
                7^(100 + i). Lists of residues are packed.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/columns.txt"), head);
    let names = Names::new(&[1; 64], 3, 5, 0);
    for (depth, count) in [(2, 2), (8, 27), (11, 31)] {
        let roots: Vec<Node> = (0..count).map(|c| [c as u8; 32]).collect();
        let strings: Vec<[Node; 2]> =
            (0..depth * count).map(|k| [[(2 * k) as u8; 32], [(2 * k + 1) as u8; 32]]).collect();
        let choices: Vec<u8> = (0..depth * count).map(|k| (k % 3 == 0) as u8).collect();
        let chosen: Vec<Node> = strings.iter().zip(&choices).map(|(s, &e)| s[e as usize]).collect();
        let message = trees::grow(&names, depth, &roots, &strings);
        let (held, off) = trees::puncture(&names, depth, &message, &choices, &chosen);
        assert_eq!(off, 0);
        let name = |x: &str| format!("{x}, {count} trees of depth {depth}");
        if depth == 2 {
            v.bytes(&name("message in full"), &message);
            v.bytes(&name("leaves of tree 1"), &trees::leaves(&names, depth, 1, &roots[1]));
        }
        v.digest(&name("message"), &message);
        v.text(&name("digits"), &format!("{:?}", &held.digits[..]));
        v.digest(&name("paths"), &held.paths);
        let labels = [columns::session_label(&[2; 64], &[1; 64], 3, 5), columns::setup_label(&[1; 64], 3, 5)];
        for (label, which) in labels.iter().zip(["session", "set-up"]) {
            let [u, tags] = trees::grower_sums(&names, label, depth, &roots, 11);
            let keys = trees::holder_sums(&names, label, depth, &held, 11);
            for (x, list) in [("u", &u), ("tags", &tags), ("keys", &keys)] {
                v.bytes(
                    &name(&format!("{which}: {x} at places 0 and 10 of tree 1")),
                    &packed(&[list[11], list[21]]),
                );
                v.digest(&name(&format!("{which}: {x} at 11 places")), &packed(list));
            }
        }
    }
    let power = |i: i64| Zq::from_u64(7).pow(moulin_mpc::ring::I192::from_i64(100 + i));
    let values: Vec<Zq> = (0..23).map(power).collect();
    let rows = code::encode(&values);
    v.bytes("row of residues 0 to 11 at the columns", &packed(&rows.row(0)));
    v.digest("row of residues 12 to 22 and a zero", &packed(&rows.row(1)));
    v.bytes("residues 0 to 22 extended, columns 23 to 30", &packed(&code::extend(&values)[23..]));
    v.bytes("their sum over the points", &packed(&[code::total(&values)]));
    v.bytes(
        "residues 0 to 21 with the sum 5, columns 22 to 30",
        &packed(&code::complete(&values, Zq::from_u64(5))[22..]),
    );
    v.bytes("hash of both rows, context abc", &columns::hash(b"abc", 3, 5, &[rows.row(0), rows.row(1)]));
    let members = deal::members(3, 4, &[1; 32]);
    let (store, marks) = deal::stores(Form::small(1, 2), &members, &[2; 32]).0.remove(1).write();
    v.digest("a dealt store of a small form, party 1 of 4", &store);
    v.bytes("its head", &store[..198]);
    v.bytes("its empty list of marks", &marks);
    let mut loaded = Loaded::settled(&members[1], &store, &marks).expect("a store");
    v.bytes("the list with party 3 marked", loaded.tested(&[3], &[1]).bytes());
    v.finish();
}
