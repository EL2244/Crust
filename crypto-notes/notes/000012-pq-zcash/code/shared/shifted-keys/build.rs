//! Turns the tables of the many-message signer, a C header, into Rust constants.
use std::{env, fs};
fn main() {
    let src = "../../keys/rerandomisable-lattice-signatures/table_full.h";
    println!("cargo:rerun-if-changed={src}");
    let mut o = String::new();
    for l in fs::read_to_string(src).unwrap().lines() {
        let w: Vec<&str> = l.split(' ').collect();
        if w[0] == "#define" {
            o += &format!("pub const {}: i64 = {};\n", w[1], w[2].trim_end_matches(['U', 'L']));
            continue;
        }
        // NAME[a][b]={..},NAME..;  each table is written flat
        let mut rest = w[3];
        while let Some(e) = rest.find('=') {
            let name = &rest[..rest.find('[').unwrap()];
            let end = rest[e..].find(|c: char| c.is_ascii_uppercase()).map_or(rest.len(), |i| e + i);
            let v: Vec<&str> = rest[e..end].split(|c: char| !c.is_ascii_digit() && c != '-').filter(|s| !s.is_empty()).collect();
            o += &format!("pub const {name}: [{}; {}] = [{}];\n", if w[2] == "int" { "i32" } else { "u32" }, v.len(), v.join(","));
            rest = &rest[end..];
        }
    }
    fs::write(env::var("OUT_DIR").unwrap() + "/tables.rs", o).unwrap();
}
