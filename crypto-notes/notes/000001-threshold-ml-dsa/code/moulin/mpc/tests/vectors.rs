//! Known answers of the engine's functions, which vectors/engine.txt holds. WRITE_VECTORS=1 writes the file afresh.

#[test]
fn vectors_of_the_engine() {
    let (path, lines) = (
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/engine.txt"),
        moulin_mpc::engine::vectors::engine_vectors(),
    );
    if std::env::var_os("WRITE_VECTORS").is_some() {
        std::fs::write(path, &lines).unwrap();
    }
    assert_eq!(std::fs::read_to_string(path).unwrap(), lines);
}
