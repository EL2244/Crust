//! The variant's circuits, their shapes and the children that they accept.

use crate::gadgets::{Room, N, S, W};
use crate::names::{Hd, DL, STAMP};
use crate::steps::{four, Program, Step, STEPS};
use prime_rows::circuit::Shape;
use prime_rows::circuits::{cfg, large_shape, small_shape};
use prime_rows::gadgets::hi;
use prime_rows::registry::{lay, Registry};
use prime_rows::step::{id_app, mk, App, Cfg, Spec};

/// Lists of the two-child small circuit: nine chunks on each side.
const NARROW: Room = Room { group: 0, groups: 9, depth: 3 };

const fn groups(groups: usize) -> Room {
    Room { group: 3, groups, depth: DL }
}

/// Steps that only other circuits than p have.
const NOT_SMALL: S = "StampsHalve StampsFlatten Store JoinStore ReadOpen ReadExtend SyncOpen SyncExtend";

/// Whether the builders' circuits have a shape of their own. With INDEX=large they take the design's large shape.
pub fn own_shape() -> bool {
    std::env::var("INDEX").map_or(true, |x| x != "large")
}

/// The shape of the builders' circuits. Their own has 30,720 wide blocks, which have no adders, and 132 bits a round at the cube-root radius.
fn index_shape() -> Shape {
    let own = || Shape::from_words(&[15, 106, 1, 0, 0, 1, 6 << 32 | 480, 3, 7, 12, 118, 16, 4, 10, 80, 16, 3, 9, 60, 14]);
    if own_shape() {
        own().on_plain_calls()
    } else {
        large_shape()
    }
}

/// The circuits that are made of steps from the table.
pub const PROGRAMS: [S; 8] = ["p", "rd", "ga", "ss", "sr", "sp", "st", "tr"];

/// One of these circuits, by name.
pub fn program(name: &str) -> Program {
    let of = |id, steps: S, kids, left, right| Program {
        id,
        steps: steps.split(' ').collect(),
        kids,
        adders: id < 10 || !own_shape(),
        bags: false,
        left,
        right,
        moves: 0,
        reads: [0; 3],
    };
    match name {
        "p" => Program {
            steps: STEPS.iter().map(|s| s.0).filter(|n| !NOT_SMALL.split(' ').any(|x| x == *n)).collect(),
            bags: true,
            moves: 170,
            ..of(2, "", 2, NARROW, NARROW)
        },
        "rd" => Program { bags: true, reads: [43, 11, 2], ..of(4, "ReadOpen ReadExtend SyncOpen SyncExtend", 1, NARROW, NARROW) },
        "ga" => of(8, "ActSum FeeJoin AuthJoin Gather Gather1 Halve JoinHalve Flatten JoinFlatten", 2, groups(85), groups(86)),
        "ss" => of(9, "Store", 1, groups(86), NARROW),
        "sr" => of(10, "StampsHalve StampsFlatten", 0, groups(128), groups(128)),
        "sp" if own_shape() => of(11, "Halve JoinHalve Flatten JoinFlatten", 2, groups(128), groups(128)),
        "sp" => of(11, "Halve JoinHalve Flatten JoinFlatten", 2, groups(60), groups(61)),
        "st" if own_shape() => of(12, "Store JoinStore", 2, groups(128), NARROW),
        "st" => of(12, "Store", 1, groups(61), NARROW),
        "tr" => of(13, "BankPair PairJoin TreeJoin Raise", 2, NARROW, NARROW),
        _ => panic!("no program {name}"),
    }
}

fn app(name: S) -> App {
    let p = program(name);
    mk(move |c, k, w: &Step| p.lay(c, k, w).0)
}

/// Passes on the root of a Stamp, and of no other type.
fn wrap() -> App {
    mk(|c, k, header: &Hd| {
        let ty = [c.ck(STAMP)];
        let root = hi(c, "hd", &[W(&ty), N(&header[1..])]).1;
        c.eqd(&root, &k[0]);
        root
    })
}

/// The circuits with their ids, shapes and slots.
pub fn specs() -> Vec<Spec> {
    let small = vec!["null", "p", "sg", "rd", "wk", "im", "ix"];
    let index = if own_shape() { vec!["sr", "sp", "st", "tr", "t4"] } else { vec!["sr", "sp", "st", "tr"] };
    let (pool, large, own, rows) = (&small_shape(), &large_shape(), &index_shape(), cfg());
    let spec = |name, id, shape: &Shape, slots, app| Spec { name, id, shape: shape.clone(), slots, par: None, app };
    let mut all = vec![
        spec("null", 1, pool, vec![], rows.get("null").app.clone()),
        spec("p", 2, pool, vec![small.clone(); 2], app("p")),
        spec("sg", 3, pool, vec![small.clone()], rows.get("sg").app.clone()),
        spec("rd", 4, pool, vec![small.clone()], app("rd")),
        spec("wk", 5, pool, vec![small.clone()], rows.get("wk").app.clone()),
        spec("im", 6, pool, vec![vec!["ga", "ss"]], id_app()),
        spec("ix", 7, pool, vec![index.clone()], id_app()),
        spec("ga", 8, large, vec![small.clone(); 2], app("ga")),
        spec("ss", 9, large, vec![small.clone()], app("ss")),
        spec("sr", 10, own, vec![], app("sr")),
        spec("sp", 11, own, vec![index.clone(); 2], app("sp")),
        spec("st", 12, own, vec![index.clone(); program("st").kids], app("st")),
        spec("tr", 13, own, vec![index.clone(); 2], app("tr")),
        spec("wrap", 33, &rows.get("wrap").shape, vec![vec!["p"]], wrap()),
    ];
    if own_shape() {
        all.push(spec("t4", 14, own, vec![index; 4], mk(|c, k, w: &[Hd; 4]| four(c, k, w))));
    }
    all
}

/// The circuits under one proof key.
pub fn registry() -> Registry {
    let g = Cfg { specs: specs() };
    let circuits = lay(&g).into_iter().map(|x| x.0).collect();
    Registry::new(g, circuits)
}
