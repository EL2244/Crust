//! Keeps the crates within the layers of `docs/ARCHITECTURE.md`.

use std::fs;
use std::path::{Path, PathBuf};

const DEPLOYMENT: [&str; 2] = ["tf-cli", "tf-tcp"];
const SIGNING: [&str; 3] = ["faest", "tf-circuit", "tf-threshold"];

fn may_use(user: &str, used: &str) -> bool {
    match user {
        "tf-core" => false,
        "faest" | "tf-net" => used == "tf-core",
        "tf-mpc" | "tf-tcp" => ["tf-core", "tf-net"].contains(&used),
        "tf-circuit" | "tf-threshold" => {
            ["tf-core", "tf-net", "tf-mpc", "faest", "tf-circuit"].contains(&used)
        }
        "tf-cli" => true,
        _backend => !DEPLOYMENT.contains(&used) && !SIGNING.contains(&used),
    }
}

fn entries(directory: &Path) -> impl Iterator<Item = PathBuf> + use<> {
    directory.read_dir().unwrap().map(|entry| entry.unwrap().path())
}

/// The name and directory of each crate.
fn crates() -> impl Iterator<Item = (String, PathBuf)> {
    let directories = entries(Path::new("..")).filter(|directory| directory.join("Cargo.toml").exists());
    directories.map(|directory| (directory.file_name().unwrap().to_str().unwrap().into(), directory))
}

fn files(path: PathBuf) -> Vec<PathBuf> {
    if path.is_dir() { entries(&path).flat_map(files).collect() } else { vec![path] }
}

#[test]
fn each_crate_depends_only_on_the_layers_that_it_needs() {
    for (name, directory) in crates() {
        let manifest = fs::read_to_string(directory.join("Cargo.toml")).unwrap();
        let (_, rest) = manifest.split_once("[dependencies]\n").unwrap();
        let lines = rest.lines().take_while(|line| !line.starts_with('['));
        for line in lines.filter(|line| line.starts_with(char::is_alphabetic)) {
            let (used, _) = line.split_once(['.', ' ']).unwrap();
            assert!(may_use(&name, used), "{name} must not depend on {used}");
        }
    }
}

#[test]
fn only_the_example_deployment_uses_files_or_sockets() {
    for (_, directory) in crates().filter(|(name, _)| !DEPLOYMENT.contains(&name.as_str())) {
        for file in files(directory.join("src")) {
            let bytes = fs::read(&file).unwrap();
            for module in ["std::fs", "std::net", "std::os"] {
                assert!(
                    !String::from_utf8_lossy(&bytes).contains(module),
                    "{} uses {module}",
                    file.display()
                );
            }
        }
    }
}
