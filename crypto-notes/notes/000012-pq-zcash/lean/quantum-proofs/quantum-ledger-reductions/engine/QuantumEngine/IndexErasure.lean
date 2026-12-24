import QuantumEngine.TwoRoundInstance
import QuantumEngine.PeekUnderAmp
import QuantumEngine.LinearChargedSum
/-! Erasing the index. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
/-- The output names n distinct candidates, among them every point with Sel.  Then at most n points are selected, and
after "add a uniform index j, keep the branch where candidate j has label u" the shift of j by the index of u₁
leaves n^(-1/2) Π_u M_Z φ at j = 0 and nothing elsewhere. -/
theorem erase_index {σ : Sig} (M : Data σ) {n : ℕ} [NeZero n] (cand : σ.A → Fin n → Option σ.Pt)
    (inj : ∀ a j j' z, cand a j = some z → cand a j' = some z → j = j') (all : ∀ z Z b, M.Sel z Z b → ∃ j, cand b.1 j = some z) :
    (∀ b, (univ.filter fun z => M.Sel z (M.lab z b) b).card ≤ n) ∧ ∃ idx : σ.Pt → σ.A → Fin n, ∀ (φ : σ.Hs) u j b,
      pj (fun b' => cand b'.1 (j + idx u.1 b.1) = some u.1 ∧ M.occ u b') φ b = if j = 0 then pj (M.occ u) φ b else 0 := by
  refine ⟨fun b => le_trans (Finset.card_le_card_of_injOn some (t := univ.image (cand b.1)) (fun z hz => ?_)
    (Option.some_injective _).injOn) (card_image_le.trans (by simp)),
    fun z a => if h : ∃ j, cand a j = some z then h.choose else 0, fun φ u j b => ?_⟩
  · obtain ⟨j, e⟩ := all z _ b (by simpa using hz)
    exact mem_coe.2 (mem_image.2 ⟨j, mem_univ _, e⟩)
  by_cases o : M.occ u b
  · have e := all _ _ b o.1.1
    simp only [pj_ap, o, and_true, if_true, dif_pos e]
    exact if_congr ⟨fun k => add_eq_right.1 (inj _ _ _ _ k e.choose_spec), fun k => by rw [k, zero_add]; exact e.choose_spec⟩
      rfl rfl
  · simp [pj_ap, o]

end QueryEngine
