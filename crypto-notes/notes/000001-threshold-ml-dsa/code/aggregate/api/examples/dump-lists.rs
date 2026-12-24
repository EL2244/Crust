//! Writes the term list and the placement of each pinned circuit, under the names that lean/run/aggregate-lists.sh reads.
//! The argument names the folder. A fast system shares both files with the small system two bytes below it.
use aggregate_prove::forms as module;
use aggregate_prove_ring::forms as others;
use aggregate_prove_ring::outer::plain_lists::placement;
use aggregate_verify::prover;

fn main() {
    let folder = std::path::PathBuf::from(std::env::args().nth(1).expect("a folder"));
    std::fs::create_dir_all(&folder).unwrap();
    let put = |name: String, bytes: Vec<u8>| std::fs::write(folder.join(name), bytes).unwrap();
    let pins = [
        prover::pins_module(),
        prover::pins_ring(),
        prover::pins_tree(),
        prover::pins(),
        prover::any::pins(),
    ];
    let outer = |byte: u8, place: Vec<u8>| {
        let pin = pins.into_iter().flatten().find(|p| p.class == byte).unwrap();
        put(format!("{byte}.trw"), prover::plain_terms(&pin.pin).unwrap());
        put(format!("{byte}.place"), place)
    };
    for (lc, ln) in [(8, 8), (10, 10), (14, 12)] {
        for q in module::pinned::pinned_two_layer(module::two_layer::Class { lc, ln }).unwrap() {
            outer(q.form.byte(), aggregate_prove::outer::plain_lists::placement(&q.sys.circs()[0]))
        }
        for q in others::pinned::pinned_two_layer(others::two_layer::Class { lc, ln }).unwrap() {
            outer(q.form.byte(), placement(&q.sys.circs()[0]))
        }
    }
    for (ln, byte) in [(8, 61), (10, 93)] {
        let form = others::level3::Form { ln, param_set: others::common::ParamSet::Small };
        outer(byte, placement(&others::pinned::pinned_level3(form).unwrap().sys.circs()[0]))
    }
    for q in others::pinned::pinned_any().unwrap() {
        outer(q.form.byte(), placement(&q.sys.circs()[0]))
    }
    for class in others::tree::CLASSES {
        let (middle, tops) = others::pinned::pinned_tree(class).unwrap();
        let pin = prover::pins_middle().iter().find(|p| p.label == class.label()).unwrap();
        put(format!("middle{}.trw", class.lc), prover::plain_terms(pin).unwrap());
        put(format!("join{}.place", class.lc), placement(&middle.sys.circs()[others::tree::JOIN_CODE]));
        put(format!("wrap{}.place", class.lc), placement(&middle.sys.circs()[others::tree::WRAP_CODE]));
        for q in tops {
            outer(q.form.byte(), placement(&q.sys.circs()[0]))
        }
    }
}
