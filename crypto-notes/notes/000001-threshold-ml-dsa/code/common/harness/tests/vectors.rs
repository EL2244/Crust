//! The variable that writes a file of vectors, and lines that hold a digest.
use harness::vectors::digest;
use harness::{Vectors, hex};

/// The test runs itself in further processes.
#[test]
fn a_file_is_written_on_request_and_else_checked() {
    if let (Ok(path), Ok(value)) = (std::env::var("VECTORS_PATH"), std::env::var("VECTORS_VALUE")) {
        let mut vectors = Vectors::open(path, "A file for a test.");
        vectors.digest("a", value.as_bytes());
        return vectors.finish();
    }
    let path = std::env::temp_dir().join(format!("harness-written-{}.txt", std::process::id()));
    let passes = |write, value| {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child
            .arg("a_file")
            .env("VECTORS_PATH", &path)
            .env("VECTORS_VALUE", value)
            .env("WRITE_VECTORS", write);
        child.output().unwrap().status.success()
    };
    assert!(passes("1", "x") && passes("0", "x") && !passes("0", "y"));
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(text, format!("# A file for a test.\na = {}\n", hex(&digest(b"x"))));
}
