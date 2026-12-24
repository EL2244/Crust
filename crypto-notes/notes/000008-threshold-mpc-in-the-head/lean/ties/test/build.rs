//! Copies the crate mqom-threshold, with its private items made public, for src/lib.rs.
use std::{env, fs, path::Path};

fn main() {
    let (from, to) = (Path::new("../../../rust/crates/mqom-threshold/src"), env::var("OUT_DIR").unwrap());
    println!("cargo::rerun-if-changed={}\ncargo::rustc-env=SOURCE_CHECKSUM=0", from.display());
    for file in fs::read_dir(from).unwrap().map(|entry| entry.unwrap().path()).filter(|path| path.is_file()) {
        let line = |line: &str| match line.strip_prefix("mod ").and_then(|name| name.strip_suffix(';')) {
            Some(name) => format!("#[path = \"{to}/{name}.rs\"] pub mod {name};\n"),
            None if line.starts_with("//!") => String::new(),
            None if line.starts_with("fn ") => format!("pub {line}\n"),
            None if ["weights", "corrections", "from_bytes"].iter().any(|f| line.starts_with(&format!("    fn {f}("))) => {
                format!("pub {line}\n")
            }
            None => line.replace("pub(crate)", "pub") + "\n",
        };
        let text: String = fs::read_to_string(&file).unwrap().lines().map(line).collect();
        fs::write(Path::new(&to).join(file.file_name().unwrap()), text).unwrap();
    }
}
