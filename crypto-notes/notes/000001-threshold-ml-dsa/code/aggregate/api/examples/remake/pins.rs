//! Builds each system from its levels, and writes its table, its key and its pin.
use sha2::Digest;
use std::fmt::Write;
use std::path::Path;

const LEVELS: &str = include_str!("../../levels.txt");

fn level(name: &str, word: &str) -> Option<&'static str> {
    let mut found = LEVELS
        .lines()
        .filter_map(|l| l.strip_prefix(name)?.strip_prefix(' ')?.strip_prefix(word)?.strip_prefix(' '));
    let first = found.next();
    assert!(found.next().is_none(), "two lines name {name}");
    first
}
fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn listed(words: &[u64]) -> String {
    words.iter().map(|w| format!("{w:#018x}")).collect::<Vec<_>>().join(", ")
}

/// One system: its name, the name of the system whose table it shares, and what its pin holds.
struct Made {
    name: String,
    shared: String,
    label: u64,
    vars: usize,
    most: usize,
    key: Vec<u64>,
    value: Vec<u64>,
    files: [Vec<u8>; 3],
}

/// A system of a prover crate under one of its parameter sets.
macro_rules! made {
    ($p:ident, $s:expr, $kind:expr, $key:expr, $label:expr, $name:expr, $shared:expr) => {{
        use $p::forms::pinned::{pieces, point_under, prefix_under};
        use $p::outer::terms::Pack;
        let (s, vars) = ($s, $s.st.vars());
        let prefix = prefix_under(s, core::slice::from_ref($kind), $label);
        let (least, target) = match ($label >> 24 & 1, $label & 255) {
            (0, _) => ($p::outer::system::ledger_runs($kind).min(), 218.0),
            (_, 0x6b) => ($p::outer::system::ledger_runs($kind).min(), 206.0),
            _ => ($p::outer::system::ledger_runs($kind).min(), 142.0),
        };
        println!("{}: the weakest round has {least:.2} bits", $name);
        assert!(least >= target, "{} misses {target} bits", $name);
        Made {
            name: $name,
            shared: $shared,
            label: $label,
            vars,
            most: $p::outer::most_words::most_words(&s.st, $kind),
            key: $key.to_vec(),
            value: point_under(s, $key)[4 * vars..].to_vec(),
            files: [bytes(&prefix), s.terms.encode(), bytes(&pieces(s))],
        }
    }};
}
macro_rules! two_layer {
    ($p:ident, $version:expr) => {{
        use $p::forms::{levels::outer_spec, two_layer::*};
        let (name, mut out) = (|f: Form| format!("{:x}-c{}", $version.byte(), f.byte()), Vec::new());
        let served =
            |c: &Class| prover::class_of($version, 3 << (c.lc - 2)) == Some((c.lc as u8, c.ln as u8));
        for (class, k) in CIRCUITS.iter().map(|c| (Class { lc: c.0, ln: c.1 }, c.2)).filter(|x| served(&x.0))
        {
            let (st, lay) = search(class, k).unwrap();
            let form = |param_set| Form { class, k, param_set };
            let spec = |param_set| {
                outer_spec(lay, form(param_set).byte(), level(&name(form(param_set)), "framed").unwrap())
                    .unwrap()
            };
            let q = TwoLayerProver::build(
                form(ParamSet::Small),
                st,
                spec(ParamSet::Small),
                &$p::outer::terms::extracted,
            )
            .unwrap();
            let q = q.with_set(ParamSet::Fast, spec(ParamSet::Fast)).unwrap();
            for (f, kind, key) in [ParamSet::Small, ParamSet::Fast].map(|param_set| q.at(param_set).unwrap())
            {
                out.push(made!($p, &q.sys, kind, key, f.label(), name(f), name(q.form)))
            }
        }
        out
    }};
}
use aggregate_prove as module;
use aggregate_prove_ring as ring;
use aggregate_verify::{Version, prover};

fn any_keys() -> (Vec<Made>, String) {
    use ring::forms::{any_keys::*, levels::outer_spec};
    use ring::lattice::inner::{key_table::KeyTable, system::InnerSystem};
    let (name, mut out, mut digests) = (|f: Form| format!("79-c{}", f.byte()), Vec::new(), Vec::new());
    for (ln, k, _) in CIRCUITS {
        let (st, lay) = search(ln, k).unwrap();
        let form = |param_set| Form { ln, k, param_set };
        let spec = |param_set| {
            outer_spec(lay, form(param_set).byte(), level(&name(form(param_set)), "framed").unwrap()).unwrap()
        };
        let q = AnyKeysProver::build(
            form(ParamSet::Small),
            st,
            spec(ParamSet::Small),
            &ring::outer::terms::extracted,
        )
        .unwrap();
        let q = q.with_set(ParamSet::Fast, spec(ParamSet::Fast)).unwrap();
        for (f, kind, key) in [ParamSet::Small, ParamSet::Fast].map(|param_set| q.at(param_set).unwrap()) {
            out.push(made!(ring, &q.sys, kind, key, f.label(), name(f), name(q.form)))
        }
        if k == 1 {
            let base = InnerSystem::any(ln);
            let com = KeyTable::table(&base.p, &prover::any_salt()).unwrap().com_words();
            digests
                .push(format!("    ({ln}, [{}]),\n", listed(&ring::api::any_keys::table_root(&base, &com))))
        }
    }
    let salt =
        format!("#[rustfmt::skip]\npub const TABLE_SALT: [u64; 7] = [{}];\n", listed(&prover::any_salt()));
    let digests = format!(
        "#[rustfmt::skip]\npub const TABLE_DIGESTS: &[(u8, [u64; 7])] = &[\n{}];\n",
        digests.concat()
    );
    let docs =
        ["/// The salt of the constant tables.\n", "/// The digest of the constant table of each size.\n"];
    (out, [docs[0], &salt, docs[1], &digests].concat())
}

fn tree() -> [Vec<Made>; 2] {
    use ring::forms::{levels::outer_spec, tree::*};
    use ring::outer::terms::extracted;
    let (mut middle, mut outer) = (Vec::new(), Vec::new());
    for class in CLASSES {
        let name = format!("6f-a-lc{}", class.lc);
        let (st, m) =
            search_middle(class, &ring::outer::params::levels(level(&name, "merge").unwrap())).unwrap();
        let a = MiddleProver::build(class, st, m, &extracted).unwrap();
        middle.push(made!(ring, &a.sys, &a.sys.kinds[0], &a.sys.key, class.label(), name.clone(), name));
        for f in forms(class) {
            let (name, (st, lay)) = (|f: Form| format!("6f-c{}", f.byte()), search_outer(&a, f.k));
            let spec = outer_spec(lay, f.byte(), level(&name(f), "framed").unwrap()).unwrap();
            let top = TreeProver::build(f, &a, st, spec, &extracted).unwrap();
            let s = &top.sys;
            outer.push(made!(
                ring,
                s,
                &s.kinds[0],
                &s.key,
                f.label(),
                name(f),
                name(Form { param_set: ParamSet::Small, ..f })
            ))
        }
    }
    [middle, outer]
}

fn level3() -> Vec<Made> {
    use ring::api::level3::ParamSet;
    use ring::forms::{level3::*, levels::level3_spec};
    let name = |f: Form| format!("6b-c{}", f.class());
    let made = |f: Form| {
        let (st, lay) = search(f, level(&name(f), "lu").map(|x| x.parse().unwrap())).unwrap();
        let spec = level3_spec(lay, f.class(), level(&name(f), "framed").unwrap()).unwrap();
        let q = Level3Prover::build(f, st, spec).unwrap();
        made!(
            ring,
            &q.sys,
            &q.sys.kinds[0],
            &q.sys.key,
            f.label(),
            name(f),
            name(Form { param_set: ParamSet::Small, ..f })
        )
    };
    FORMS.map(made).into()
}

/// The text of a list of pins, whose files start at row `first` of the table of files.
fn text(doc: &str, name: &str, all: &[Made], first: usize) -> String {
    let outer = all[0].label >> 24 & 1 == 1;
    let kind = if outer { "SystemPin" } else { "Pin" };
    let mut out = format!("/// {doc}\n#[rustfmt::skip]\npub const {name}: [{kind}; {}] = [\n", all.len());
    for (i, m) in all.iter().enumerate() {
        let [version, lc, ln] = [0, 8, 16].map(|at| m.label >> at & 255);
        let system = if outer { "Outer" } else { "Middle" };
        let pin = format!(
            "Pin {{ version: {version:#x}, lc: {lc}, ln: {ln}, system: Which::{system}, label: {:#018x}, nv: {}, \
             max_words: {}, files: {},\n        key: [{}],\n        value: [{}] }}",
            m.label,
            m.vars,
            m.most,
            first + i,
            listed(&m.key),
            listed(&m.value)
        );
        match outer {
            true => writeln!(out, "    SystemPin {{ class: {}, pin: {pin} }},", m.label >> 48).unwrap(),
            false => writeln!(out, "    {pin},").unwrap(),
        }
    }
    out + "];\n"
}

/// Writes the tables and pins under the verifier's folder, and the inner proof's constants among the vectors.
pub fn write(verify: &Path, vectors: &Path) {
    let ((any, constants), [middle, outer]) = (any_keys(), tree());
    let all =
        [two_layer!(module, Version::Module), two_layer!(ring, Version::Ring), any, middle, outer, level3()];
    let first = |k: usize| all[..k].iter().map(Vec::len).sum::<usize>();
    let put = |name: &str, what: &str, body: String| {
        let head = format!(
            "//! The pinned systems of {what}. The example remake of the crate aggregate writes this file.\n"
        );
        let uses =
            "use crate::pins::SystemPin;\nuse crate::pins::pin::Pin;\nuse crate::pins::pin::Which;\n\n";
        std::fs::write(verify.join(format!("src/pins/{name}.rs")), head + uses + &body).unwrap()
    };
    let outer = "The outer systems.";
    put("two_layer", "the module form", text(outer, "TWO_LAYER", &all[0], 0));
    put("ring", "the ring form", text(outer, "RING", &all[1], first(1)));
    put(
        "any_keys",
        "the form for unregistered keys",
        constants + &text(outer, "ANY_KEYS", &all[2], first(2)),
    );
    let middle = text("The middle systems.", "TREE_MIDDLE", &all[3], first(3));
    put("tree", "the tree", middle + &text(outer, "TREE_OUTER", &all[4], first(4)));
    put("level3", "the form near category 3", text(outer, "LEVEL3_PINS", &all[5], first(5)));
    let mut written = std::collections::BTreeMap::new();
    let digits = |m: &Made| format!("    b\"{}\",\n", harness::hex(&sha2::Sha256::digest(&m.files[1])));
    let digests: String = all.iter().flatten().map(digits).collect();
    let head = "//! SHA-256 of the packed term list of each row of files. The example remake of the crate aggregate \
                writes\n//! this file.\n\n#[rustfmt::skip]\npub(crate) const LIST_DIGESTS: [&[u8; 64]; ";
    let last = "    #[cfg(test)]\n    &[b'0'; 64],\n";
    let text = format!("{head}{} + cfg!(test) as usize] = [\n{digests}{last}];\n", first(all.len()));
    std::fs::write(verify.join("src/pins/digests.rs"), text).unwrap();
    for m in all.iter().flatten() {
        for (name, ending, bytes) in [(&m.name, "kinds", 0), (&m.shared, "trc", 1), (&m.shared, "pieces", 2)]
        {
            let before = written.insert((name, ending), &m.files[bytes]);
            assert!(
                before.is_none_or(|b| bytes > 0 && *b == m.files[bytes]),
                "{name}.{ending} has two values"
            );
            std::fs::write(verify.join(format!("tables/{name}.{ending}")), &m.files[bytes]).unwrap()
        }
    }
    for nu in [8, 10] {
        let vk = ring::lattice::inner::system::InnerSystem::registered(nu)
            .for_version(Version::Tree.byte().into())
            .setup
            .vk;
        println!("the tree's inner key at 2^{nu} slots: {}", listed(&vk))
    }
    for nu in [8, 10, 12] {
        let s = module::lattice::inner::system::InnerSystem::registered(nu)
            .for_version(Version::Module.byte().into());
        let pairs =
            |kw: &[(usize, u64)]| bytes(&kw.iter().flat_map(|x| [x.0 as u64, x.1]).collect::<Vec<_>>());
        let at = bytes(&s.clear_at.iter().map(|&x| x as u64).collect::<Vec<_>>());
        for (name, file) in [("kw0", pairs(&s.konsts[0])), ("kw1", pairs(&s.konsts[1])), ("clear-at", at)] {
            std::fs::write(vectors.join(format!("two-layer/{name}-{nu}.dat")), file).unwrap()
        }
    }
}
