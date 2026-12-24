//! Prints the shift that the coordinator picks for each of 16 uniform commitments. The script
//! code/calc/variants/freshet_steering.py holds its copy of the rule against the report in runs/shifts.txt.
use freshet::steer::Steer;
use mldsa::sample::expand_a_entry;
use nilas::list::Basis;

fn main() {
    let basis = Basis::under(b"freshet/rho", b"shifts");
    let steer = Steer::new(&basis.a);
    println!("rho {}", basis.rho.map(|x| format!("{x:02x}")).concat());
    for k in 0..16 {
        let w = std::array::from_fn(|i| expand_a_entry(&[k; 32], i, 0));
        println!("seed {k} shift {}", steer.entry(0, &w, 16).shift);
    }
}
