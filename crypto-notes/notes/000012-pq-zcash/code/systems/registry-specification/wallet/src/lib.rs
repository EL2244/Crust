macro_rules! must { ($n:expr, $c:expr) => { if !base::need($n, $c) { return Err($n); } } }
pub type R<T> = Result<T, &'static str>;
pub mod device; pub mod net; pub mod host; pub mod joint; pub mod world;
