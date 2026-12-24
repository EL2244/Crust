import Refine.Glaze.Game
import Refine.Glaze.Proof.Listed.Taken
/-! # The top on from_dealer and passes -/
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze
theorem Taken.total : Taken.Total := by
  intro _ row d rest h v b ver hw hr D
  have f := Taken.fromDealer row d rest h v b ver (Listed.claim.2.2.1 row d (.inl hr) D).1
  dsimp only at f
  split_ifs at f with n some
  · cases e : Listed.verdict d rest with
    | error _ => rw [e] at f; rw [f]; exact (spec_ok _).2 nofun
    | ok y =>
      rw [e] at f
      dsimp only at f
      split_ifs at f with same
      · obtain ⟨κ, ek, f⟩ := f
        have ok : Listed.designed row d rest = .ok (ip κ, y.2) := by rw [Listed.designed, if_pos n.2.1, e, ek]
        obtain ⟨T, eT, keeps, -⟩ := shaped.2.1 row d rest κ y.2 hw hr D ok
        have t := Listed.claim.1.2 row d rest (Listed.claim.2.2.1 row d (.inl hr) D).1
        rw [ok] at t
        obtain ⟨κ', e', t⟩ := t
        obtain rfl : κ' = κ := Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 _ => by
          have hi : i < 256 := by simpa using h1
          have := congrArg (·[i]!) e'
          simp only [ip_get! _ _ hi] at this
          rw [← getElem!_pos, ← getElem!_pos]
          exact IScalar.eq_of_val_eq this)
        rw [f, ← t, eT]
        refine (spec_ok _).2 fun T' x => ?_
        cases x
        exact ⟨rfl, by rw [keeps.copied.2.1, ek, same]⟩
      · rw [f]; exact (spec_ok _).2 nofun
  · rw [f]; exact (spec_ok _).2 nofun
  · rw [f]; exact (spec_ok _).2 nofun
theorem taken : Taken.Claim := ⟨Taken.fromDealer, Taken.passes, Taken.total⟩
end Refine.Glaze
