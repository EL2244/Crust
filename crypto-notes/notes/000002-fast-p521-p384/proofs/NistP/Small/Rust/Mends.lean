import NistP.Small.Rust.Mulx384
import NistP.Kernel.Written
namespace NistP.Small.Rust

/-- a crate whose memory is not aligned by its type is not read. -/
#control unaligned : (Mulx384.text 2 0 0 0 false (x86.replace "align 64 dereferenceable(61632)" "align 8 dereferenceable(61632)")).funcs.isEmpty = true

end NistP.Small.Rust
