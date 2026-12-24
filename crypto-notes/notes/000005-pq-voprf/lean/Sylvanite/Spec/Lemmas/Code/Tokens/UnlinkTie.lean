import Sylvanite.Spec.Code.Tokens.MachineView
import Sylvanite.Spec.Tokens.Unlink
import Sylvanite.Spec.Math.Tokens.Pub
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-!
Byte strings as the code's bytes: a list of strings converts to arrays of digest size exactly if each string has that
length.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme

instance : Nonempty machine.Action := ⟨.List⟩

theorem bytesV_from (b : Sylvanite.Tok.Bytes) : bytesV (b.map fun x => (⟨x⟩ : U8)) = b := by
  simp [bytesV, Function.comp_def]

theorem mapM_arrays (l : List Sylvanite.Tok.Bytes) : ((l.mapM fun b : Sylvanite.Tok.Bytes => if h : b.length = num(digestBytes) then
      some (Array.make num(digestBytes)#usize (b.map fun x => (⟨x⟩ : U8)) (by simpa using h)) else none).map asV) =
    if ∀ y ∈ l, y.length = num(digestBytes) then some l else none := by
  induction l with
  | nil => simp [asV]
  | cons b l ih =>
    rw [List.mapM_cons]
    by_cases h : b.length = num(digestBytes)
    · rw [dif_pos h]
      revert ih
      rcases List.mapM (m := Option) _ l with _ | r <;> intro ih <;> by_cases c : ∀ y ∈ l, y.length = num(digestBytes) <;>
        first | rw [if_pos c] at ih | rw [if_neg c] at ih
      · cases ih
      · rw [if_neg (by simpa [h] using c)]; rfl
      swap
      · cases ih
      · rw [if_pos (by simpa [h] using c), ← Option.some.inj ih]
        exact congrArg (fun x => some (x :: _)) ((congrArg bytesV (Array.from_val ..)).trans (bytesV_from b))
    · simp [h]

end Sylvanite.Impl.Tok.Un
