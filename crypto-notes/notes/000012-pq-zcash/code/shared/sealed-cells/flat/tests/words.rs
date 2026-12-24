use base::Rng;
use sc_flat::{ap::Ap, sample::*, *};
#[path = "../../authority/tests/search/mod.rs"]
mod search;

#[test]
fn no_loose_word() {
    let g = &mut Rng::new(1);
    // Same root: the bit x under class 2. Another root: the classes that nobody signs, and the bit two and the word all.
    let two = Form { two: true, ..Form::flat(4) };
    for (f, n) in [(Form::flat(4), [(1, 0), (0, 4)]), (Form::standard(3), [(0, 0), (0, 8)]), (two, [(1, 0), (1, 5)])] {
        let [a, b] = [(2, 3), (1, 1)].map(|(t, n)| Account::new(f.suite, &Ap, g, t, n));
        let mut p = Payment::new(f.suite, g, &(0..32).map(|i| if i < 16 { [&a, &b] } else { [&b; 2] }).collect::<Vec<_>>());
        let masks = if f.masks == Masks::One { [p.all(); 2] } else { [0xffff, 0xffff << 16] };
        let split = if f.two { p.split(f.suite, g, p.all()) } else { Split::default() };
        let mut given = vec![a.sign(&Ap, 0, &p.m, 1, masks[0]), a.sign(&Ap, 2, &p.m, 1, masks[0]), b.sign(&Ap, 0, &p.m, 1, masks[0])];
        given.extend((f.r == 4).then(|| b.sign(&Ap, 0, &p.m, 2, masks[1])));
        let w = Witness { split, ..p.assemble(&f, &Ap, &given).unwrap() };
        assert_eq!(search::application(shape("A4m"), &[], &|c, _| authority(c, &f, &Ap, &w)), n);
    }
}
