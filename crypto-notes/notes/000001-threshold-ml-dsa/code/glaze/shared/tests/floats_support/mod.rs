//! A search of a library's source for floating point.
use std::path::Path;

/// The private functions of the rotation that turn words into floats.
const CALLS: [&str; 4] = ["float(", "estimate(", "propose(", "computed("];

/// Whether a line of code names a type of floats or holds such a number.
pub fn names(code: &str) -> bool {
    let digits = |x: &str| x.bytes().all(|c| c.is_ascii_digit() || c == b'_');
    let number =
        |w: &str| w.split_once(['.', 'e', 'E']).is_some_and(|(a, b)| !a.is_empty() && digits(a) && digits(b));
    let mut words =
        code.split("..").flat_map(|x| x.split(|c: char| !c.is_alphanumeric() && c != '.' && c != '_'));
    ["f64", "f32", "c_double", "c_float"].iter().any(|x| code.contains(x)) || words.any(number)
}

/// The functions with such lines or calls in the files under a folder, apart from unit tests, each after the name of its file.
/// Lines before the first function of a file stand under this name alone.
pub fn floats(folder: &Path) -> Vec<String> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            out.extend(floats(&path));
        } else if path.extension().is_some_and(|x| x == "rs") && !path.ends_with("tests.rs") {
            let (text, file) = (std::fs::read_to_string(&path).unwrap(), path.file_name().unwrap().display());
            let mut place = file.to_string();
            for line in text.split("mod tests {").next().unwrap().lines() {
                let code = line.split("//").next().unwrap();
                if let Some((_, rest)) = code.split_once("fn ") {
                    place = format!("{file} {}", rest.split(['(', '<']).next().unwrap());
                }
                if names(code) || path.ends_with("rotation.rs") && CALLS.iter().any(|x| code.contains(x)) {
                    out.push(place.clone());
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}
