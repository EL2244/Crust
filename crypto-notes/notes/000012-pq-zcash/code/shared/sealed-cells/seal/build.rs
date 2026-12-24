use std::process::Command;
fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    let node = "../../proof-node";
    let flags = format!("-O3 -fopenmp -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w -fPIE -DFORM=1 -DFB0=1 -DNW=8 -Dmmap=seal_map \
        -iquote c -iquote {node}/batch -iquote {node}/common '-DORACLE=\"oracle.h\"' '-DORACLE_PATHS=\"paths.h\"'");
    let files = ["c/sealer.c".to_string(), format!("{node}/batch/commit.c"), format!("{node}/common/blake3_batch.c")];
    let jobs: Vec<String> =
        files.iter().enumerate().map(|(i, f)| format!("gcc {flags} -c {f} -o {out}/{i}.o &")).collect();
    let script = format!("{} wait; ar rcs {out}/libsealer.a {out}/0.o {out}/1.o {out}/2.o", jobs.join(" "));
    assert!(Command::new("sh").arg("-c").arg(script).status().unwrap().success());
    let gomp = Command::new("gcc").arg("-print-file-name=libgomp.so").output().unwrap().stdout;
    let dir = std::path::Path::new(std::str::from_utf8(&gomp).unwrap().trim()).parent().unwrap().display().to_string();
    println!("cargo:rerun-if-changed=c\ncargo:rerun-if-changed={node}");
    println!("cargo:rustc-link-search={out}\ncargo:rustc-link-search={dir}");
    println!("cargo:rustc-link-lib=static=sealer\ncargo:rustc-link-lib=gomp\ncargo:rustc-link-lib=m");
}
