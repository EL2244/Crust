use inner::{toy::forgeries, verify, Format};

#[test]
fn each_check_refuses_its_forgery() {
    let pk = [1, 2, 3, 4];
    let all = [
        Format::history,
        Format::service,
        Format::list,
        Format::history_cube,
        Format::service_cube,
        Format::history_unique,
        Format::service_unique,
    ];
    for f in all.map(|f| f(pk)) {
        let cases = forgeries(&f);
        for (what, statement, proof) in &cases {
            assert_eq!(verify(&f, statement, proof), what == "honest", "{:x}: {what}", f.tag);
        }
        let (_, statement, proof) = &cases[0];
        assert!(!verify(&f, statement, &[proof, &[0][..]].concat()));
    }
}
