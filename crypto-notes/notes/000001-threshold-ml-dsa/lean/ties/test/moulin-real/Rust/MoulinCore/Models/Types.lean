import Rust.Std.Bytes
import Rust.MoulinCoreHash.Funs
/-! For runs on vectors: sponges are those of the second translation, which reads the bodies of the hash calls. The class Ext
keeps its form, and no call reads it. -/
open Common (Bytes)

abbrev moulin_core.Xof := ℕ → Fin 256
class moulin_core.Ext where
  hash : Bytes → Fin 64 → Fin 256
  g : Bytes → Bytes → moulin_core.Xof
  prf : Bytes → Bytes → Bytes → moulin_core.Xof
  shake256 : Bytes → moulin_core.Xof
  shake128 : Bytes → moulin_core.Xof
instance : Inhabited moulin_core.Ext := ⟨⟨0, 0, 0, 0, 0⟩⟩
abbrev moulin_core.hash.Sponge := moulin_core_hash.hash.Sponge
abbrev moulin_core.hash.Four := moulin_core_hash.hash.Four
