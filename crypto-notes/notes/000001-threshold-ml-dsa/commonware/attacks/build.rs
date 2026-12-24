//! The calls on streams of chain-prepared are private, so the plays on them build the crate's own file, without its tests.

use std::{env, fs, path::Path};

fn main() {
    let from = "../prepared/src/streams.rs";
    println!("cargo::rerun-if-changed={from}");
    let text = fs::read_to_string(from).expect("the file of streams");
    let lines: Vec<&str> = text.lines().take_while(|line| *line != "#[cfg(test)]").collect();
    let module = format!("mod streams {{\n#![allow(dead_code, unused_imports)]\n{}\n}}\n", lines.join("\n"));
    let to = Path::new(&env::var("OUT_DIR").expect("set by cargo")).join("streams.rs");
    fs::write(to, module).expect("room for the copy");
}
