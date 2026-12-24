//! The changed copies differ from their sources in glaze-joined in the pinned places alone.
#[path = "support/copies.rs"]
mod copies;

use copies::faults;

/// The pins under which a copy has no fault.
fn pins(source: &str, copy: &str) -> String {
    let found = faults("", &[source], &[copy], &[], "");
    Vec::from_iter(found.iter().map(|x| &x.lines().next().expect("a line")[2..])).join(" ")
}

const SOURCE: &str = r#"use p::{Q, R};
use s::{T, U};
const A: &str = "a b";
const B: (bool, char, &str) = (A & &C, ' ', "{} {}");
const D: (u8,) = (1,);
const E: [i8; 1] = [{ 1 } - 2];
impl X {
    fn f(x: u8) {
        a(x);
        b(x);
        if x {
            if c(x) {
                d(x);
            }
            k(x);
        }
        m(x);
        e(x);
    }
}
fn g() {
    h();
}
"#;

#[test]
fn a_change_of_the_source_alone_is_a_fault() {
    let copy = SOURCE.replace("e(x)", "e(0)").replace("k(x);", "").replace("fn g", "fn own");
    let pins = pins(SOURCE, &copy);
    let count = |source: &str, copy: &str| faults("", &[source], &[copy], &[], &pins).len();
    assert_eq!((pins.split(' ').count(), count(SOURCE, &copy)), (2, 0));
    let away = [
        ("R};\nuse s::{T", "T};\nuse s::{R"),
        ("a b", "ab"),
        ("{} {}", "{}, {}"),
        ("' '", "'\u{a0}'"),
        ("& &", "&&"),
        ("(1,)", "(1)"),
        ("} -", "}, -"),
        ("a b", "a\n b"),
        ("const A: &str = \"a b\";\n", ""),
        ("impl X", "#[cfg(feature = \"lab\")]\nimpl X"),
        ("    fn f", "    #[inline(never)]\n    fn f"),
        ("        b(x);\n", ""),
        ("a(x);", "a(x);\n        wipe(x);"),
        ("a(x);\n        b(x)", "b(x);\n        a(x)"),
        ("}\nfn", "}\nimpl Drop for X {}\nfn"),
    ];
    let near = [
        ("    k(x);\n        }", "}\n        k(x);"),
        ("e(x)", "e(1)"),
        ("e(x)", "e(0)"),
        ("d(x)", "d(1)"),
        ("h()", "i()"),
    ];
    for (old, new) in away.into_iter().chain(near) {
        assert!(count(&SOURCE.replace(old, new), &copy) > 0, "{old}");
        // The same change of both sides passes away from a difference.
        let both = count(&SOURCE.replace(old, new), &copy.replace(old, new));
        assert_eq!(both == 0, away.contains(&(old, new)), "{old}");
    }
    assert_eq!((count(SOURCE, &copy.replace("e(0)", "e(2)")), count(&copy, &copy)), (1, 2));
    let same = SOURCE.replace("a(x);", "// Words.\n        a(\n            x,\n        );");
    let same = same.replace("use p::{Q, R};\nuse s::{T, U};", "use s::{T, U};\nuse p::{\n    Q, R,\n};");
    assert_eq!(
        count(&format!("// Words.\n{same}#[cfg(test)]\nmod tests {{\n    fn t() {{}}\n}}\n"), &copy),
        0
    );
    let noted = "fn f() {\n    a(); // Words.\n    b();\n}\n";
    assert_eq!(faults("", &[&noted.replace(".\n   ", ".")], &[noted], &[], "").len(), 1);
    let strange = faults("", &[SOURCE], &["fn other() {}\n"], &[], "");
    assert!(strange.iter().any(|x| x.ends_with("no item in common")));
}

#[test]
fn a_move_between_equal_statements_is_a_fault() {
    let body = |x: &str| format!("fn f() {{\n    {}\n}}\n", x.replace(' ', "();\n    "));
    let (copy, pins) = (body("a b a c"), pins(&body("a wipe b a c"), &body("a b a c")));
    let count = |source: &str| faults("", &[&body(source)], &[&copy], &[], &pins).len();
    assert_eq!([count("a wipe b a c"), count("a b a wipe c")], [0, 1]);
}

#[test]
fn a_new_name_in_the_source_alone_is_a_fault() {
    let body = |x: &str| format!("fn f() {{\n    {}\n}}\n", x.replace(' ', "();\n    "));
    let found = |source: &str, pins: &str| {
        faults("", &[&body(source)], &[&body("new a new new end")], &[("old", "new"), ("was", "new")], pins)
    };
    let first = found("old a was new end", "");
    let pin = first.first().map_or("", |x| &x[2..12]);
    let count = |source: &str| found(source, pin).len();
    let sources = ["old a was new end", "was a old new end", "old a new was end", "old a was old end"];
    assert_eq!(sources.map(count), [0, 1, 1, 1]);
    // The same in statements of one letter, in statements that the copy lacks and in items that it lacks.
    let pins = |source: &str, copy: &str| {
        Vec::from_iter(
            faults("", &[source], &[copy], &[("old", "n")], "").iter().map(|x| x[..12].to_string()),
        )
    };
    let short = "fn f() {\n    a(10, n, 11);\n    a(20, n, 21);\n}\n";
    assert_ne!(pins(&short.replace("n, 1", "old, 1"), short), pins(&short.replace("n, 2", "old, 2"), short));
    for source in ["fn f() {\n    old(X);\n}\n", "fn f() {\n    a();\n}\nfn g() {\n    old(X);\n}\n"] {
        let copy = "fn f() {\n    a();\n}\n";
        assert_ne!(pins(&source.replace('X', "old"), copy), pins(&source.replace('X', "n"), copy));
    }
}

#[test]
#[should_panic = "fn gone"]
fn a_rename_of_a_lost_name_is_a_fault() {
    faults("", &[SOURCE], &[SOURCE], &[("fn gone", "fn g")], "");
}

#[test]
fn the_copies_differ_in_the_pinned_places_alone() {
    let found = [
        // The signer runs its own session, takes the loaded store, has no late or bound form, and adds Weigh
        // and Check between Prove and the response.
        faults(
            "sign",
            &[include_str!("../../joined/src/sign.rs")],
            &[include_str!("../src/sign.rs"), include_str!("../src/sign/steps.rs")],
            &[
                ("fn answer(&mut self, g: &Group", "fn tests_of_answer(&mut self, g: &Group"),
                ("respond(", "response("),
                ("tests_of_answer(", "respond("),
                ("fn widened(", "fn sent_score("),
                ("struct Call {", "struct Asked {"),
                ("Option<Call>", "Option<Asked>"),
                ("Some(Call {", "Some(Asked {"),
                ("blocks::", "strings::"),
                ("Abort::Malformed", "Abort::Form"),
                ("Abort::Coordinator", "Abort::State"),
                ("&self.ready.sid", "self.run.sid()"),
                ("&r.sid", "run.sid()"),
                ("fn commit_on(", "fn commit("),
                ("fn reveal_closed(", "fn reveal("),
                ("fn score_closed(", "fn score("),
                ("fn prove_closed(", "fn prove("),
                ("pub fn take(", "pub fn start("),
                ("fn accept(", "fn start("),
            ],
            "*=e79c993d Asked=de34c6b7 Block=a644c4c1 Called=1f09faf4 Committed=6e8f218e Pool=4f1ec106
             Pool::=8770beeb Pool::block=719066ad Pool::called=7f42602c Pool::commit=5b01a134
             Pool::holds=f18677ac Pool::open_leaf=0c225210 Pool::prove=7c497b3b Pool::respond=f9899ea5
             Pool::reveal=8b9342d7 Pool::score=f5f95e5e Pool::wipe=bf50c1ba Signer=6014e0fb
             Signer::=ca6ab781 Signer::answer=4c747bd6 Signer::commit=b2edb3be Signer::prove=3dea305e
             Signer::retire=c417c10b Signer::reveal=685ffe37 Signer::score=0cada964 Signer::start=b4373113
             hedged=24daba4c read_call=e7dd78b1 read_links=1a4c93f3 sent_score=65d198b2 spans=83b2b32d
             use=6332a2ac",
        ),
        // The tossed steps share Take and the tests of a call with Prove, carry the differences, and end in
        // Check.
        faults(
            "sign/tossed",
            &[include_str!("../../joined/src/sign/tossed.rs")],
            &[include_str!("../src/sign/tossed.rs")],
            &[
                ("blocks::", "strings::"),
                ("Abort::Malformed", "Abort::Form"),
                ("Abort::Coordinator", "Abort::State"),
                ("relation::tossed::", "proof::"),
                ("struct View {", "struct Seen {"),
            ],
            "*=2559f578 Held=0865eb6c Pool::call=619d42d7 Pool::first_part=aa286494 Pool::fits=a2672e47
             Pool::fix=30d803d8 Pool::open=4ec3f5c5 Seen=c2c198d1 Signer::call=22d64520
             Signer::fix=fe5868d6 Signer::open=6dfb4bb8 use=06f9d1d0",
        ),
        // Digests have 48 bytes alone, and a leaf holds one share of u.
        faults(
            "strings",
            &[include_str!("../../joined/src/blocks.rs")],
            &[include_str!("../src/strings.rs")],
            &[
                ("(size: usize, ", "("),
                ("label: &[u8], size: usize, ", "label: &[u8], "),
                ("(size, ", "("),
                ("\", size, ", "\", "),
                ("..size]", "..SHORT]"),
                ("/ size", "/ SHORT"),
                ("* size", "* SHORT"),
                ("(size *", "(SHORT *"),
            ],
            "*=bff78fd0 pre=6d88fd7f use=cc8cc227",
        ),
        // Roots and List ride on rounds of the session, whose channel tests the own entry, and there is no
        // key block.
        faults(
            "pool on listing",
            &[include_str!("../../joined/src/listing.rs")],
            &[include_str!("../src/pool.rs"), include_str!("../src/strings.rs")],
            &[
                ("impl Lister {", "impl Run {"),
                ("impl Setting {", "impl Request {"),
                ("fn rooted(", "fn entry("),
                ("fn take(", "fn take_turn("),
                ("fn block(", "fn node("),
                ("fn draw(", "fn upload("),
                ("fn seed(", "fn first_seed("),
                ("fn early(", "fn opening("),
                ("fn toss(", "fn opening("),
                ("fn commitment(", "fn toss_commit("),
                ("blocks::", "strings::"),
            ],
            "*=f1d2f915 Request::entry=756dcd06 Run::=c9d79355 Run::first_seed=f1ad4569 Run::list=4a0bde6c
             Run::node=bdb2ca24 Run::opening=2184e04c Run::roots=35c38002 Run::upload=5bfbbf73
             toss_commit=435422be toss_seed=401868b6 use=570b96a0",
        ),
        // Of the pool only what List fixes, the task and the seed of the engine's matrices follow the joined
        // form.
        faults(
            "pool",
            &[include_str!("../../joined/src/pool.rs")],
            &[include_str!("../src/pool.rs"), include_str!("../src/setup.rs")],
            &[
                ("pub struct Ready {", "pub(crate) struct Listed {"),
                ("impl Drop for Ready", "impl Drop for Listed"),
                ("self.setting.group", "self.key"),
            ],
            "*=a5728b06 DESIGN=97635562 Drop-for-Listed::drop=5578dda3 Listed=8979560f Request=ad5aa36c
             Request::=ab9e722f Request::expand=d07fafb9 Request::new=bb5a886b Request::task=c4a7f9af
             START=adbbe820 use=37e3a250",
        ),
        // The merged block holds the bits of kappa in place of the tie, one share of u, and two fixed
        // layouts.
        faults(
            "relation",
            &[include_str!("../../joined/src/relation.rs")],
            &[include_str!("../src/relation.rs")],
            &[
                ("leaf_place", "leaf_entry"),
                ("later_place", "later_entry"),
                ("glaze-joined/", "glaze-lasting/"),
                ("l.test", "TEST"),
                ("product(at::", "product(p, at::"),
                ("fn kappa_hat(", "fn hold("),
                ("fn write(", "fn conclude("),
                ("pub(crate) fn back", "fn back"),
                ("pub(crate) const WIPE", "const WIPE"),
                ("pub const CUT_BITS", "const CUT_BITS"),
                ("l: &Layout, context", "p: &Params, context"),
                ("l.block.digest", "p.digest"),
                ("constraints(&st.numbers.layout)", "CONSTRAINTS"),
            ],
            "*=c3d1847b BITS=8abf1c31 Block=f87972ba Drop-for-Block::drop=3df68939 LEAF=9650cd50
             Numbers=befae5bb Pre=eb88e227 Statement=3e2a857e TESTS=f528b9f7 accept=f099b643
             after_test=1a7d059d at::A=75bfc8d8 at::E=e3661428 at::FIRST=e3562137 at::LAST=710b36b5
             at::MU=2974e9a7 at::N1=820b0598 at::PAD=1ec3ed4a at::PHI=27191b60 at::RADIUS=3805ee06
             at::SECOND=d105ec59 at::TOP=ec3129ad at::Y=2b3d7294 commit=8e2503af committed=e9384fd7
             conclude=7e829b63 entries=bfacd962 hold=76ee4fa1 leaf_entry=a08c77ad leaves=099e8fbd
             linked=8e10c305 offsets=bcc90957 open_leaf=fb99a8d8 opening=d23b8463 product=3a3706c1
             prove=7967bed6 read=5e62a45c read_entries=24617cdb setup=e07e7cdd shell=518677d4
             square=a727c91e sum=e3b1ee15 sum_roots=f1aae96d sum_score=bfe6d524 sum_shell=37143ca2
             trials=092aa656 use=58637f3a verify=21c478d1 witness=d9afe1c2 write_entries=7ed2c1e6",
        ),
        // The range of kappa moved from the key block into the merged block, and the other steps of the key
        // block have no twin.
        faults(
            "relation on the key block",
            &[include_str!("../../joined/src/keyblock.rs")],
            &[include_str!("../src/relation.rs")],
            &[
                ("fn places(", "fn digits("),
                ("fn values(", "fn hold("),
                ("fn sum(", "fn sum_kappa("),
                ("fn setup(", "fn key_setup("),
                ("fn commit(", "fn key_commit("),
                ("fn opening(", "fn key_opening("),
                ("fn sums(", "fn key_sums("),
                ("fn prove(", "fn key_prove("),
                ("fn verify(", "fn key_verify("),
                ("const BITS", "const KEY_BITS"),
                ("places(t)", "digits(t)"),
            ],
            "*=f147ee4b digits=3b5717a7 hold=8a2af0d5 sum_kappa=22ed224d use=3aa118fb",
        ),
        // The tossed proof takes the merged block on its own layout, with eleven positions and labels of its
        // own.
        faults(
            "relation/tossed",
            &[
                include_str!("../../joined/src/relation/tossed.rs"),
                include_str!("../../joined/src/tossed.rs"),
            ],
            &[include_str!("../src/relation/tossed.rs")],
            &[
                ("glaze-tossed/", "glaze-lasting/"),
                ("fit(&committed(block", "placed(&P, &committed(&P, block"),
                ("committed(block", "committed(&P, block"),
                ("&fit(&mask)", "&placed(&P, &mask)"),
                ("&fit(&offsets(&NARROW, &m))", "&offsets(&P, &m)"),
                ("= fit_sums(", "= sums("),
                ("setup()", "setup(&P)"),
                ("NARROW.test", "TEST"),
                ("after_test(&NARROW, ", "after_test("),
                ("write_entries(&NARROW, ", "write_entries("),
                ("trials(&NARROW, ", "trials("),
                ("(&NARROW, ", "(&P, "),
                ("open_leaf(block", "open_leaf(&P, block"),
                ("(MOST", "(most(&P)"),
                ("&Digest", "&[u8; 64]"),
            ],
            "*=4eb58228 FIRST=71b086ec distinct=86ffee06 fix=bed61fed lab::fix=f434bcb4 use=fcb5a0d3
             verify=0bb1ac9a",
        ),
        // The cheating prover takes the layout as an argument, and moves the first entry of z alone.
        faults(
            "relation/lab",
            &[include_str!("../../joined/src/relation/lab.rs")],
            &[include_str!("../src/relation/lab.rs")],
            &[
                ("l.test", "TEST"),
                ("matrix(l: &Layout, ", "matrix("),
                ("matrix(l, ", "matrix("),
                ("bit(&numbers.layout, ", "bit("),
            ],
            "*=03b191c4 Cheat=1726565e bit=e9139b52 missed=0bbe155a prove=bc26e593 trial=4c809a1d
             verify=9662fcf4",
        ),
        // The coordinator wraps the joined block, adds the last opening to the window, and carries Check.
        faults(
            "coordinator",
            &[include_str!("../../joined/src/coordinator.rs")],
            &[include_str!("../src/coordinator.rs")],
            &[
                ("fn all_of(", "fn sized("),
                ("fn framed(", "fn add_proof("),
                ("fn call_request(", "fn weigh_request("),
                ("fn opened_requests(", "fn answer_requests("),
                ("blocks::", "strings::"),
            ],
            "*=9529711b Block=6a7cf6c4 Block::answer_requests=56302d81 Block::call=fd3c677f
             Block::combine=00f0f19c Block::new=dbd1d17c Block::open_request=cef40064
             Block::passing=c3938ddd Block::prove_request=43eee1e4 Block::reveal_request=5c212115
             Block::score_request=ebf653f9 Block::steer=eb09ef7f Block::take_scores=75638d09
             Block::take_seeds=1f6c57e9 Block::weigh_request=1d7a9562 add_proof=08ad657e
             commit_request=256883cc first_least=a7fd3353 in_window=27d6ae45 requests=b1963765
             sized=4e0ffb5c use=8a935c1c",
        ),
        // The program has a tape of its own, and keeps the comb, the tables of bits and the forms.
        faults(
            "program",
            &[include_str!("../../joined/src/squares.rs"), include_str!("../../joined/src/gates.rs")],
            &[include_str!("../src/program.rs")],
            &[("pub const COMB_64", "const COMB_64"), ("fn of_index(", "fn forms_of(")],
            "*=66bc21ad comb=913965a3 forms_of=535452b0 use=d26a052c",
        ),
        // The permutation runs on any count of lanes.
        faults(
            "lanes",
            &[include_str!("../../joined/src/tree.rs")],
            &[include_str!("../src/lanes.rs")],
            &[],
            "*=037476f8 RATE=64b7e1a1 Sponges=924dfc48 Sponges::=9df904ee round=eb091658 row=2181e5e1
             use=f06fdf0f",
        ),
    ]
    .concat();
    assert!(found.is_empty(), "{}", found.join("\n"));
}
