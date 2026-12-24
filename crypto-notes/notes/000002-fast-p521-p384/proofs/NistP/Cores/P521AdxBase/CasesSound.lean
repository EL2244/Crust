import NistP.Cores.P521AdxBase.Cases
import NistP.Word.NormSound
/-! # Soundness of `constCases` -/
namespace NistP.Word
open Isa Isa.Sym

theorem consts_eval (σ : Nat → W) : ∀ {l ws}, consts l = some ws → l.map (·.eval σ) = ws
  | [], _, h => by cases h; rfl
  | .c v :: r, _, h => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_cons, consts_eval σ ht]; rfl
  | .n _ :: _, _, h => by cases h

/-- STATUS: if `constCases` accepts, the named results of the function pass the test for the value of the named bits. -/
theorem constCases_sound {F f bits outs P} (e : constCases f bits outs P = true) (x : List W) :
    P (catNat (x.getD · 0) (bits.map (·.slice))) (outs.map ((f.eval F x).getD · 0)) = true := by
  unfold constCases at e
  split at e
  case h_2 => cases e
  rename_i g hg
  simp only [Bool.and_eq_true] at e
  have h := allBelow_spec e.2 _ (catNat_lt (x.getD · 0) bits)
  unfold constAt at h
  split at h
  case h_2 => cases h
  rename_i k hk
  split at h
  case h_2 => cases h
  rename_i ws hw
  have e1 := normAt_sound (Inlines.nil F) hk x
  rw [fixBits_val x bits _ e.1, eval_idArgs, flatten_sound (Inlines.nil F) hg, pick_eval] at e1
  · rw [← e1, Fn.eval, consts_eval _ hw]; exact h
  · intro i l hl
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    have : j = i := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
      simpa using h2.symm
    subst this
    exact catEval_whole (.n j)

end NistP.Word
