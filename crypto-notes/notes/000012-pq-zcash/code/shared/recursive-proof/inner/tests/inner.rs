use inner::toy::deep_table;
use inner::{columns, prove_salted, relation::satisfied, verify, Format};

#[test]
fn sizes_and_verdicts() {
    let pk = [1, 2, 3, 4];
    let all = [
        (Format::history(pk), 168_008, 2797),
        (Format::service(pk), 132_792, 2264),
        (Format::history_cube(pk), 226_832, 3721),
        (Format::service_cube(pk), 172_952, 2904),
        (Format::history_unique(pk), 354_256, 5785),
        (Format::service_unique(pk), 296_704, 4850),
    ];
    for (f, bytes, calls) in &all {
        let mut t = deep_table(f, 3, 20, 13);
        let p = prove_salted(f, &mut t, &[9; 4]).unwrap();
        assert!(satisfied(f, &t) && verify(f, &t.statement, &p));
        assert_eq!((8 * p.len(), columns(f, &t.statement, &p).calls.len()), (*bytes, *calls));
        t.line(7)[100] ^= 1;
        assert!(!satisfied(f, &t) && prove_salted(f, &mut t, &[9; 4]).is_none());
    }
}
