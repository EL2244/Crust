//! Forged inner proofs, put to the text of the verifier that the circuits are compiled from.
use circuits::{host::setting, program::*, variant};
use inner::Format;
use prover::field::kmul;
use std::process::Command;

fn refuses(f: &Format, file: &str) {
    let parts = parse(&words(&std::fs::read(file).unwrap()));
    let part = |k: Kind| parts.iter().find(|p| p.kind == k).unwrap();
    for (what, statement, proof) in inner::toy::forgeries(f) {
        let c = inner::columns(f, &statement, &proof);
        let get = |x: u32| c.get(x as usize);
        let form = |x: &Form| x.iter().fold(0, |s, (c, a)| s ^ kmul(get(*c), *a));
        let row = |r: &RawRow| r.0.iter().fold(form(&r.1), |s, (a, b)| s ^ kmul(form(a), form(b))) == 0;
        let laid = part(Kind::Calls).rows.iter().all(row) && part(Kind::Pure).check(&get).0.is_empty();
        let whole = part(Kind::Whole).check(&get).0.is_empty();
        assert_eq!((laid, whole), (what == "honest", what == "honest"), "{file}: {what}");
    }
}

#[test]
fn circuits_refuse_forged_inner_proofs() {
    let (dir, here) = (format!("{}/parts", env!("CARGO_TARGET_TMPDIR")), env!("CARGO_MANIFEST_DIR"));
    let line = format!(
        "mkdir -p {dir}/seeded {dir}/join && xz -dc {here}/../parts.tar.xz | tar -x -C {dir} && cp {dir}/p.* {dir}/seeded && \
         xz -dc {here}/../../../sets/absence-proof-merging/parts.tar.xz | tar -x -C {dir}/join"
    );
    assert!(Command::new("sh").args(["-c", &line]).status().unwrap().success());
    let chain = setting(&dir).0.chid;
    for name in ["seeded", "cube-root", "unique"] {
        let [history, service] = variant::formats(variant::named(name), chain);
        for (f, id) in [(&history, 1), (&history, 5), (&service, 3)] {
            refuses(f, &format!("{dir}/{name}/p.{id}"));
        }
    }
    refuses(&Format::list(chain), &format!("{dir}/join/p.3"));
}
