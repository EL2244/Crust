//! The member equals that of glaze-lasting, but for comments and the changes named here. The other copies differ from
//! their sources in the pinned places alone.
#[path = "../../lasting/tests/support/copies.rs"]
mod copies;

use copies::faults;

/// The code of a file: no comment line, no white space, and no comma before a closing bracket.
fn code(text: &str) -> String {
    let lines = text.lines().filter(|line| !line.trim_start().starts_with("//"));
    let tight = String::from_iter(lines.flat_map(str::chars).filter(|c| !c.is_whitespace()));
    tight.replace(",)", ")").replace(",]", "]").replace(",}", "}")
}

/// The code of the source with each old text, which occurs once, replaced.
fn changed(source: &str, changes: &[(&str, &str)]) -> String {
    let mut out = code(source);
    for (old, new) in changes {
        assert_eq!(out.matches(&code(old)).count(), 1, "{old}");
        out = out.replace(&code(old), &code(new));
    }
    out
}

#[test]
fn the_copies_differ_in_the_named_places_alone() {
    // A member takes keys of the plain form alone.
    let plain = [
        ("use glaze_joined::keys", "use glaze_joined::form::Form; use glaze_joined::keys"),
        ("form.bare() && group.row.form.level == 192", "form == Form::PLAIN"),
    ];
    assert!(
        code(include_str!("../src/member.rs"))
            == changed(include_str!("../../lasting/src/member.rs"), &plain)
    );
}

#[test]
fn the_copies_differ_in_the_pinned_places_alone() {
    let found = [
        // The form names ranks and depths of trees, and a pair has 20 columns.
        faults(
            "params",
            &[include_str!("../../lasting/src/params.rs")],
            &[include_str!("../src/params.rs")],
            &[("LATE", "SAMPLES")],
            "*=5e10a670 COLUMNS=4a20b945 Form=2107ce4e Form::SAMPLES=44c0c4c0 Form::bytes=002674f4
             Form::digit=eeb1231b Form::read=d9e5c1a8 Form::small=f74ae2dc",
        ),
        // The store holds the own secret, long tags and keys, and digits in place of trees, under labels of
        // its own.
        faults(
            "store",
            &[include_str!("../../lasting/src/store.rs")],
            &[include_str!("../src/store.rs")],
            &[
                ("glaze-lasting/", "glaze-samples/"),
                ("store.own,", "store.own_key,"),
                ("Prover", "Toward"),
                ("Verifier", "On"),
            ],
            "*=cd173e15 HEAD=f6313481 Loaded=cdb0a3e6 Loaded::load=03d92d1b Loaded::written=0f9d32b4
             Store=24e046b5 Store::read=b2900adc Store::size=6f552070 Store::write=7eb8a5cf use=bf9217f4",
        ),
        // The dealer gives own secrets, digits and long tags in place of trees.
        faults(
            "deal",
            &[include_str!("../../lasting/src/deal.rs")],
            &[include_str!("../src/deal.rs")],
            &[("own: Box::new", "own_key: Box::new")],
            "*=8ed141f3 stores=8938adfc use=6638f6c6",
        ),
        // Steps 6 to 10 commit by one sample and tie on MACs, and round 12 lists the samples.
        faults(
            "setup",
            &[include_str!("../../lasting/src/setup.rs")],
            &[include_str!("../src/setup.rs")],
            &[
                ("glaze-lasting/", "glaze-samples/"),
                ("glaze/ls", "glaze/ss"),
                ("Option<Prover>", "Option<Side>"),
                ("Option<Verifier>", "Option<Held>"),
                ("Prover", "Toward"),
                ("Verifier", "On"),
                ("rows::", "tie::"),
                ("own: self.own_key", "own_key: self.own_key"),
            ],
            "*=dd598e09 Bend=99af4669 Party::start=5e482f9f Request::task=c70920c3 Run=f621adeb
             Run::answer=5f8ff88d Run::claim=19ea5c64 Run::claimed=7da7a3b1 Run::deal=f79ca82f
             Run::linked=2570427c Run::store=aa3500b6 Run::take=83528eb6 Run::tie=bcba39f7
             Run::tied=b8b97d3e Run::toward=6c748632 Spot=294de077 macro_rules!-bend=37ababf3
             mod-links=abe0c16f mod-program=e2f3a76b mod-share=96f6fe76 mod-transfers=a5dc82be use=24299eb4
             view=54d58171",
        ),
        // Messages on links carry counters of their own length, and round 12 lists the samples.
        faults(
            "setup/coordinator",
            &[include_str!("../../lasting/src/setup/coordinator.rs")],
            &[include_str!("../src/setup/coordinator.rs")],
            &[],
            "Coordinator::close=f3c931a6 Coordinator::starts=bfb89657 Coordinator::take=d4ff33e2
             use=37a8e40b",
        ),
        // Places, trees and fields follow the commitment by one sample.
        faults(
            "setup/shape",
            &[include_str!("../../lasting/src/setup/shape.rs")],
            &[include_str!("../src/setup/shape.rs")],
            &[("HASHED", "TAGGED")],
            "*=257fc6d7 Shape::fields=c571a996 Shape::linked=82c0ce89 Shape::places=513002d7
             Shape::trees=6ea073aa listed=09804185 use=4618067a",
        ),
        // Commitment, claims and tie run on samples and MACs in place of rows at columns.
        faults(
            "setup/tie",
            &[include_str!("../../lasting/src/setup/rows.rs")],
            &[include_str!("../src/setup/tie.rs"), include_str!("../src/setup/keys.rs")],
            &[("glaze-lasting/toss", "glaze-samples/toss"), ("HASHED", "TAGGED"), ("columns::", "samples::")],
            "*=53920828 First=04a6d584 First::new=5d8dd07b HALF=00254bbb Own=14a1dda4 Own::commit=978399f9
             Own::new=3fb90c34 Second=b6a51233 Second::new=7515466d Second::sum=d114eb44
             Second::ties=fa327f52 hashes=fe945253 hold=766bf54c test=ab29d3c0 use=85407d92",
        ),
        // The proof is another one, and keeps statement, witness and shell in part.
        faults(
            "relation",
            &[include_str!("../../lasting/src/relation.rs")],
            &[include_str!("../src/relation.rs"), include_str!("../src/relation/values.rs")],
            &[],
            "*=1cffb646 FRONT=f392b0f2 Numbers=2ea19dbf Pre=b6776b87 Statement=8745f7b3 at::A=91efe441
             at::BITS=a523b602 at::E=60a5a691 at::KAPPA=82c6003d at::MU=a7da3867 at::RADIUS=51ad42a6
             at::TOP=97e54986 at::Y=630464f7 draws=14f25864 leaf_digest=4e68d9b7 leaves=16080de7
             opening=7a3ce63e prove=478bd39e read=cd338ce0 shell=02a40213 sums=0e8a0e04 trials=04e25dfc
             use=d25e9177 well_formed=4de922e0 whole=258d2111 witness=ff265f50",
        ),
        // The hash of a message also reads the message.
        faults(
            "samples",
            &[include_str!("../../lasting/src/columns.rs")],
            &[include_str!("../src/samples.rs")],
            &[("glaze-lasting/sums", "glaze-samples/sums"), ("core::hint::black_box", "black_box")],
            "*=0ae729b7 hash=004547d5 use=2076a557",
        ),
        // The test has a secret sign, so its matrix and its chance to keep differ.
        faults(
            "relation/signed",
            &[include_str!("../../joined/src/short.rs")],
            &[include_str!("../src/relation/signed.rs")],
            &[
                ("t: &Test, ", ""),
                ("t.bound", "TEST.bound"),
                ("t.sigma", "TEST.sigma"),
                ("t.per_square", "TEST.per_square"),
                ("core::hint::black_box", "black_box"),
            ],
            "*=beaa31db bounded=7312e05a coin=354abe26 exponent=1030e908 keep=72a2b239 matrix=11b5fc65
             power=8eabf1c9 use=33aac371 words=066ede1b",
        ),
    ]
    .concat();
    assert!(found.is_empty(), "{}", found.join("\n"));
}
