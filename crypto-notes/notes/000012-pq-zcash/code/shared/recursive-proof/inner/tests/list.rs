use inner::{prove, relation::satisfied, toy::deep_table, verify, Format};

#[test]
fn lists_of_any_length() {
    for f in [Format::service([1, 2, 3, 4]), Format::list([1, 2, 3, 4])] {
        for n in [1, 40, 103, 300, 513, 1023] {
            let t = deep_table(&f, 4, n, 5);
            assert!(satisfied(&f, &t), "{n} values");
            assert!(verify(&f, &t.statement, &prove(&f, &t).unwrap()), "{n} values");
        }
    }
}
