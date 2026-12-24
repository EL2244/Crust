//! An erased key still answers, with zeros for its secrets. So this crate makes the core's erase calls only on values that are being dropped.

#[test]
fn erasure_is_called_in_drop_only() {
    let (mut calls, mut todo) = (0, vec![std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/src"))]);
    while let Some(path) = todo.pop() {
        if path.is_dir() {
            todo.extend(path.read_dir().unwrap().map(|f| f.unwrap().path()));
            continue;
        }
        let mut within = String::new();
        for line in std::fs::read_to_string(&path).unwrap().lines() {
            let code = line.split("//").next().unwrap();
            if code.contains("fn ") {
                within = code.trim().to_string();
            }
            if code.to_lowercase().contains("erase") && !code.starts_with("use ") {
                assert_eq!(within, "fn drop(&mut self) {", "{}: {line}", path.display());
                calls += 1;
            }
        }
    }
    assert!(calls >= 3);
}
