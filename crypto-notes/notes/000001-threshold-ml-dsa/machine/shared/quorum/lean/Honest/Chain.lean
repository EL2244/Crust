import Honest.EndKey
import Honest.EndRes
import Honest.EndBat
import Honest.EndPhase
import Honest.Signs
/-! The claims chain: what one session gives is what the next one asks. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical

theorem Kept.sub {o G G' f fl y k x} (h : Kept o G f fl y k x) (hs : G' ⊆ G) : Kept o G' f fl y k x := by
  obtain ⟨a, b, c, F, d, e⟩ := h
  exact ⟨a, b, c, F, ⟨fun n => (d.1 n).subset hs, fun n => (d.2 n).subset hs⟩, fun i hi =>
    let z := e i (hs hi); ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, fun j hj => z.2.2.2.2 j (hs hj)⟩⟩
theorem serves {o U G f fl y k x} (h : Kept o G f fl y k x) : Serves o U G f fl y k x := by
  intro C hS hk h1 h2 h3
  dsimp only
  intro hp hf ha hr
  have Q := batch_spec o U C y k x hS hk h1 h2 (by rw [h3, hf]; exact h.sub hp) ha hr
  generalize session o U C 20 = s at Q ⊢
  obtain ⟨d, a, wh, r, u, e, -⟩ := Q
  exact ⟨d, a, wh, r, u, e⟩
/-- **Key generation serves batches**, and so does a resharing after it. -/
theorem keygen_serves (o : Ops) (U : Setup) (C : Crew) (hS : C.Sound U) (hk : C.hd.kind = .keygen) (h1 : C.hd.kh = none) (h2 : C.name = none) :
    let R := U.par C.hd; let s := session o U C 28; let x := keyK R (C.lanes o U)
    ¬ KemErr o U C → ¬ FewK R (C.lanes o U) → rowL.KeyTest x → ¬ Wraps o R.S x (session o U C 23).P s.P →
    ∃ y k, Kept o R.S R.f s.file y k x ∧ Serves o U R.S R.f s.file y k x := by
  dsimp only
  intro a b c d
  have Q := keygen_spec o U C hS hk h1 h2 a b c d
  generalize session o U C 28 = s at Q ⊢
  obtain ⟨y, k, q, -⟩ := Q
  exact ⟨y, k, q, serves q⟩
theorem reshare_serves (o : Ops) (U : Setup) (C : Crew) (y k x) (hS : C.Sound U) (hk : C.hd.kind = .reshare) (hd : C.hd.desc ≠ C.hd.newDesc)
    (h1 : C.hd.kh = some k) (h2 : C.name = some y) :
    let R := U.par C.hd; let s := session o U C 7
    Kept o R.S R.f C.file y k x → (∀ j ∈ R.N, C.file j = none) → ¬ KemErr o U C →
    ∃ y', Serves o U (R.N.map (· - 128)) R.f' (fun i => s.file (i + 128)) y' k x := by
  dsimp only
  intro a b c
  have Q := reshare_spec o U C y k x hS hk hd h1 h2 a b c
  generalize session o U C 7 = s at Q ⊢
  obtain ⟨y', q, -⟩ := Q
  exact ⟨y', serves q⟩
end Threshold.Moulin.Hon
