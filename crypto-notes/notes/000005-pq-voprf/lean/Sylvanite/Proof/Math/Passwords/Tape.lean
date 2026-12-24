import Sylvanite.Spec.Math.Passwords.Tape
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Proof.Math.Sampler.Basic
/-!
Facts on the tape of uniform bytes: `bytes` splits over a sum of lengths, `next` takes a prefix of the given length,
and `runPure` runs a program that answers queries from a state and fails on sampling.
-/
namespace Sylvanite.Pw
open Final PMF

theorem bytes_add (a b : ℕ) : bytes (a + b) = (bytes a).bind fun x => (bytes b).map (x ++ ·) := by
  let e : List.Vector Byte a × List.Vector Byte b ≃ List.Vector Byte (a + b) :=
    { toFun := fun p => ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2]⟩
      invFun := fun v => (⟨v.1.take a, by simp [v.2]⟩, ⟨v.1.drop a, by simp [v.2]⟩)
      left_inv := fun p => by ext1 <;> apply Subtype.ext <;> simp [p.1.2]
      right_inv := fun v => Subtype.ext (by simp) }
  rw [bytes, ← Sample.uniform_map_equiv e, map_comp, uniform_prod, bytes, bytes, PMF.map_bind, PMF.bind_map]
  congr 1; funext x
  simp only [map_comp, Function.comp_def]; rfl

@[simp] theorem length_next (n t) : (next n t).length = n := by simp [next]
theorem next_append {x : Bytes} (y) : next x.length (x ++ y) = x := by simp [next]

variable {Q : Type} {R : Q → Type} {σ α : Type}

def runPure {η : Type} (ans : ∀ q, η → R q × η) : Comp Q R α → η → Option (α × η)
  | .pure a, h => some (a, h)
  | .query q k, h => runPure ans (k (ans q h).1) (ans q h).2
  | .sample .., _ => none

end Sylvanite.Pw
