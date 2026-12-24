//! What each circuit and each step costs, and what room its shape leaves.

use crate::circuits::{program, specs, PROGRAMS};
use crate::gadgets::Room;
use crate::steps::{Program, Step};
use prime_rows::gadgets::{Cx, S_DC, Z};
use prime_rows::registry::lay;
use prime_rows::step::{mk, Cfg, Spec};

pub fn main() {
    let mut g = Cfg { specs: specs() };
    // Store with room for one full list and no more
    let full = Program { left: Room { groups: 65, ..program("ss").left }, ..program("ss") };
    g.specs.push(Spec { name: "full", id: 15, app: mk(move |c, k, w: &Step| full.lay(c, k, w).0), ..g.get("ss").clone() });
    println!("circuit [blocks of its children's shapes]: the relation's calls, rows and adders; calls of the frame; all calls, of the room");
    for (s, (circuit, wiring)) in g.specs.iter().zip(lay(&g)) {
        let mut c = Cx::native();
        let zeros = vec![c.cd(&Z); s.slots.len()];
        (s.app)(&mut c, &zeros, &());
        let [linear, products, dots] = [(3, 0), (0, 1), (S_DC, 2)].map(|(m, i)| circuit.top[m].ptr.len() - wiring.frame[1][i]);
        let kids: Vec<String> = s.slots.iter().map(|a| g.get(a[0]).shape.cap().to_string()).collect();
        let (own, room) = (wiring.calls.len(), s.shape.cap() - s.shape.zb() - 1);
        println!(
            "{:<4} [{}]: {own} calls, {products} products, {dots} dot rows, {linear} linear rows, {} adders; frame {}; {} of {room}",
            s.name, kids.join(" "), c.n.alu, wiring.blocks - own, wiring.blocks
        );
    }
    for name in PROGRAMS {
        let p = program(name);
        let uses = p.lay(&mut Cx::native(), &[], &Default::default()).1;
        let list: Vec<String> = p.steps.iter().zip(uses).map(|(s, n)| format!("{s} {n}")).collect();
        println!("calls of each step in {name}, headers included: {}", list.join(", "));
    }
}
