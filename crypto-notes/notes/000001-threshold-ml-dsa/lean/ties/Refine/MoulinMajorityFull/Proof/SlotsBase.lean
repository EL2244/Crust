import Refine.MoulinMajorityFull.Proof.CircuitBase
open Moulin
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Moulin.Proof
variable {l : List U64} {n : ℕ} {f : ℕ → Fp}
theorem Fps.get (h : Fps l n f) {i : ℕ} (hi : i < l.length) : Fp1 l[i] (f i) := by
  have := h.2 i (h.1 ▸ hi)
  rwa [getElem!_pos l i hi] at this
theorem Fps.set (h : Fps l n f) (i : ℕ) {x : U64} {a : Fp} (hx : Fp1 x a) :
    Fps (l.set i x) n fun k => if k = i then a else f k := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  have hl : k < l.length := h.1 ▸ hk
  rw [getElem!_pos _ k (by simpa using hl), List.getElem_set]
  by_cases e : k = i
  · simp [e, hx]
  · simpa [Ne.symm e, e] using h.get hl
end Refine.MoulinMajorityFull
