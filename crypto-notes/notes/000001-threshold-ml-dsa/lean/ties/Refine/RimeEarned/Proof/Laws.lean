import Refine.RimeEarned.Statement.Values
import Refine.RimeEarned.Proof.Math.Names
import Rust.Std.Spec
/-! # The laws on outside calls that the proofs read -/
namespace Refine.RimeEarned
abbrev Laws [rime_earned.Ext] (φ : Fns) : Prop := Computes φ
end Refine.RimeEarned
