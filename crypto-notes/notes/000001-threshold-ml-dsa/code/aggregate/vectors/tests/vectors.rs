//! The digest of each file.
use aggregate_vectors::{FORMS, cases, folder};
use harness::vectors::Vectors;

#[test]
fn files_keep_their_digests() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/files.txt");
    let mut v = Vectors::open(path, "The SHAKE256 digest of each file under data.");
    for form in FORMS {
        let mut names: Vec<_> = folder().join(form).read_dir().unwrap().map(|e| e.unwrap().path()).collect();
        names.sort();
        for path in names {
            let name = format!("{form}/{}", path.file_name().unwrap().to_str().unwrap());
            v.digest(&name, &std::fs::read(path).unwrap())
        }
        assert!(!cases(form).get("cases").list().is_empty())
    }
    v.finish()
}
