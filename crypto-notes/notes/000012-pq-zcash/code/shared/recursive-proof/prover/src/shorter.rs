//! The registries with shorter proofs: the sixteen circuits on other shapes, and the eighteen of the split merge.
use crate::node::{sixteen_at, Spec};
use crate::shape::{Shape, Variant};

/// A registry, with the padded lengths of the mergeable proof and the block proof.
pub struct System {
    pub name: &'static str,
    /// the original variant, whose relations and inner proofs it keeps
    pub base: Variant,
    pub specs: Vec<Spec>,
    pub caps: [usize; 2],
}
/// Name, base, and the shapes Pool, Seal, Big, Mid and M as the files shapes.txt write them. An empty one is the base's.
pub const SHAPES: [(&str, Variant, [&str; 5]); 6] = [
    (
        "compact-81",
        Variant::Seeded,
        [
            "79500=12,51,1,1,8,1,496,6,13,48,21,5,13,16,18/87,1281,4~48,16!2,2^256",
            "57400=11,51,1,0,0,1,496,6,15,35,21,4,13,14,20/109,838,4~20,22^256",
            "",
            "",
            "",
        ],
    ),
    (
        "hl-81",
        Variant::Seeded,
        [
            "70000=12,51,1,1,8,1,280,6,14,49,18,6,14,14,19/37,488,3,1~28,8!2,2^256%15872,9",
            "48800=11,26,1,0,0,1,264,5,16,37,19,6,13,13,19/40,357,3,1~18,18^256%14848,9",
            "17,106,1,0,0,1,3904,7,11,236,20,6,13,37,17%245760,10,5",
            "14,106,1,0,0,1,672,7,12,64,17,5,10,40,16%20480,8,4",
            "",
        ],
    ),
    (
        "hh-81",
        Variant::Seeded,
        [
            "77950=12,51,1,1,8,1,544,6,14,49,17,5,13,27,17~28,27!2,0^256%16384,8,4",
            "57100=11,26,1,0,0,1,544,5,16,38,20,5,13,26,20~16,30^256%16384,8,4",
            "17,106,1,0,0,1,3904,7,11,236,20,6,13,37,17%245760,10,5",
            "14,106,1,0,0,1,672,7,12,64,17,5,10,40,16%20480,8,4",
            "",
        ],
    ),
    (
        "compact-128",
        Variant::CubeRoot,
        [
            "122950=3:13,50,1,1,8,1,199,6,14,63,20,4,14,40,21,3,13,36,18~63,32,18!0,2,1^256",
            "100750=3:12,50,1,0,0,1,790,6,15,55,19,4,14,39,19~28,20^256",
            "",
            "",
            "",
        ],
    ),
    (
        "hh-128",
        Variant::CubeRoot,
        [
            "94050=3:13,50,1,1,8,1,656,6,15,57,19,5,15,35,22~38,14!1,1^256%19968,8,4",
            "74900=3:12,25,1,0,0,1,688,5,16,54,21,5,14,36,20~22,28^256%19968,9,4",
            "3:17,106,1,0,0,1,2624,7,11,225,21,6,12,54,17%163840,10,6",
            "3:14,106,1,0,0,1,704,7,11,103,17,5,10,55,17%20480,9,5",
            "",
        ],
    ),
    (
        "split-128",
        Variant::CubeRoot,
        [
            "114450=3:13,50,1,1,8,1,158,6,15,60,20,4,15,36,21,3,14,32,18~30,24,16!1,2,2^256",
            "99100=3:12,50,1,0,0,1,756,6,15,54,20,4,14,39,19~28,20^256",
            "",
            "3:14,106,1,0,0,1,640,7,11,103,17,5,10,55,15",
            "3:13,50,1,0,0,1,762,6,12,90,15,5,7,91,14^256",
        ],
    ),
];
/// The ids of mg and up, and in the split merge the ids of the inner and the outer circuit for each.
pub const SPLIT: [(u64, u64, u64); 2] = [(6, 12, 13), (2, 6, 2)];

pub fn system(name: &str) -> System {
    let (name, base, text) = *SHAPES.iter().find(|s| s.0 == name).expect("the name of a system");
    let parsed = |i: usize| Shape::parse(text[i], [1, 3, 2, 4, 5][i], i == 4);
    let mut specs = sixteen_at(base);
    for s in &mut specs {
        let i = [1, 3, 2, 4].iter().position(|&t| t == s.shape.tag).unwrap();
        if !text[i].is_empty() {
            s.shape = parsed(i).0;
        }
    }
    if !text[4].is_empty() {
        let old = specs.clone();
        specs.retain(|s| s.id != 6 && s.id != 2);
        for ((id, inner, outer), name) in SPLIT.into_iter().zip(["m2", "u2"]) {
            let s = old.iter().find(|s| s.id == id).unwrap();
            let copies = s.copies.map(|c| (c.0 - s.shape.zb(), c.1));
            specs.push(Spec { id: inner, name, shape: parsed(4).0, trap: false, copies, ..s.clone() });
            specs.push(Spec { id: outer, slots: vec![vec![inner]], passes: true, copies: None, ..s.clone() });
        }
        let slots = specs.iter_mut().filter(|s| s.id != 2).flat_map(|s| s.slots.iter_mut().flatten());
        slots.filter(|i| **i == 6).for_each(|i| *i = 13);
    }
    System { name, base, specs, caps: [0, 1].map(|i| parsed(i).1.unwrap()) }
}
