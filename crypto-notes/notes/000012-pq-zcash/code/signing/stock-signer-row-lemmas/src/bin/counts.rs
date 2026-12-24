// The sizes of ml in both forms.
use ml_circuit::*;
use prover::circuit::{Cx, Mode};

fn main() {
    for form in [Form::Y, Form::X] {
        let sh = shape(form);
        let ml = Ml::new(form, &sh);
        let (r, mut c) = (&ml.region, Cx::new(Mode::Setup, &sh));
        let mut w = vec![0; r.io.len()];
        w[0] = !0;
        ml.build(&mut c, &w, &[0; 4], &[0; 4]);
        let x = r.x.as_ref().unwrap();
        println!("form {form:?}");
        for (name, words, rows) in &ml.parts {
            println!("  {name:16} {words:7} words {rows:7} bit constraints");
        }
        println!("  words in the region             {}", r.io.len());
        println!("  bit constraints                 {}", r.rows.len());
        println!("  groups of product constraints   {}", x.rows.len() - 1);
        println!("  blocks for the region           {}", r.nblk);
        println!("  blocks for hash calls           {}", c.n.hash);
        println!("  blocks in all                   {}", r.nblk + c.n.hash);
        println!("  index bits of the region table  {}", 22 + r.s + (8 + r.s).max(2 + x.e()));
    }
}
