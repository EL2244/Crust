//! The seven circuits of the capped construction (the seal lies above the ids that the accumulator covers): shapes, bands and admitted children.
use crate::*;
/// small, large and final shape
pub const SMALL: &str = "12,52,1,1,8,1,496,6,13,48,21,5,13,16,16/102,862,4@1";
pub const LARGE: &str = "13,52,1,1,8,1,1024,6,14,49,19,5,13,18,16/180,1690,5@2";
pub const FINAL: &str = "12,52,1,0,0,1,288,6,14,37,21,5,14,13,21/75,547,4@3";
/// dir holds the application constraints p.ID, as Lean exports them; td names the network
pub fn capped(dir: &str, td: Dg) -> Cfg {
    let (a, b) = (["pay", "sign", "join", "finish"], ["gather", "walk"]);
    let spec = |name, id, shape: &str, ch: &[&[&'static str]], rank| Spec {
        name,
        id,
        shape: shape.into(),
        ch: ch.iter().map(|x| x.to_vec()).collect(),
        ib: 3,
        rank,
        par: None,
        app: Arc::new(program::parse(&words(&std::fs::read(format!("{dir}/p.{id}")).expect("p.ID")))),
    };
    Cfg {
        td,
        specs: vec![
            spec("pay", 1, SMALL, &[], (0, 0)),
            spec("sign", 2, SMALL, &[], (0, 0)),
            Spec { par: Some((328, 2)), ..spec("join", 3, SMALL, &[&a, &a], (1, 12)) },
            spec("finish", 4, SMALL, &[&a], (1, 13)),
            spec("gather", 5, LARGE, &[&["finish"][..]; 4], (6, 18)),
            spec("walk", 6, LARGE, &[&b, &b], (7, 19)),
            spec("seal", 8, FINAL, &[&["walk"]], (20, 20)),
        ],
    }
}
