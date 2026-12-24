import NunatakCores.Plain.Proof.Store.Code
/-! # The cells of a vault, and the parts of the code on a store -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
open scoped ENNReal
variable {p : Profile} {ω : Widths}

/-- Answers on a state and on an image of it. -/
theorem value_image {α τ τ' : Type} {Q : ℕ} {ans : Answers p τ} {ans' : Answers p τ'} (f : τ → τ') {Inv : Seen p → τ → Prop}
    (step : ∀ x s t, s.Wf ω Q → s.Allows ω Q x → Inv s t → ans' x s (f t) = (ans x s t).map (fun r => (r.1, f r.2)) ∧
      ∀ r ∈ (ans x s t).support, Inv (s.note x r.1) r.2)
    {t : τ} (start : Inv {} t) (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q ans t D F = value ω Q ans' (f t) D F := by
  refine le_antisymm (value_le' (Rel := fun s t u => u = f t ∧ Inv s t) ?_ ⟨rfl, start⟩ D one)
    (value_le' (Rel := fun s u t => u = f t ∧ Inv s t) ?_ ⟨rfl, start⟩ D one)
  · rintro x s t _ w h ⟨rfl, i⟩
    obtain ⟨e, k⟩ := step x s t w h i
    rw [e]
    have := Coupled.map (f := id) (g := fun r : x.Shows × τ => (r.1, f r.2))
      (Rel := fun r r' => r.1 = r'.1 ∧ r'.2 = f r.2 ∧ Inv (s.note x r.1) r.2)
      ((coupled_support (.refl (ans x s t))).mono (fun a _ e => e.1 ▸ ⟨rfl, rfl, k a e.2.1⟩) le_rfl le_rfl)
    rwa [PMF.map_id] at this
  · rintro x s _ t w h ⟨rfl, i⟩
    obtain ⟨e, k⟩ := step x s t w h i
    rw [e]
    have := Coupled.map (g := id) (f := fun r : x.Shows × τ => (r.1, f r.2))
      (Rel := fun r r' => r.1 = r'.1 ∧ r.2 = f r'.2 ∧ Inv (s.note x r.1) r'.2)
      ((coupled_support (.refl (ans x s t))).mono (fun a _ e => e.1 ▸ ⟨rfl, rfl, k a e.2.1⟩) le_rfl le_rfl)
    rwa [PMF.map_id] at this

/-! ## The parts of the code -/
theorem each_laws (σ : Start p) : each _ (laws σ) = σ.fresh.map valAt := by
  show (σ.born.again.map asN).bind (fun a => (each _ fun b => (newCore (σ.named b)).map asC).bind fun v => .pure (Fin.cons (α := fun _ => Val p) a v)) = _
  simp only [each_map_law, Start.fresh, pbind, ppure, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  rfl
variable (late : Cell p → Prop)
theorem law_putItems {h : Pos p → Cell p} (hi : Injective h) (hl : ∀ o, ¬ late (h o)) (σ : Start p) (c : Cells p) :
    lawWith (store late) (putItems h σ) c = σ.fresh.map fun X => ((), extend h (fun o => .pure (valAt X o)) c) := by
  rw [putItems, lawWith_map, law_puts_early late hi hl, each_laws, PMF.map_comp, PMF.map_comp]; rfl
theorem law_reading (key : Key) (a : Name) {h : Pos p → Cell p} (m) {c : Cells p} {X : Items p}
    (e : ∀ o, c (h o) = .pure (valAt X o)) : lawWith (store early) (reading ω key a h m) c = (onItems ω X).map fun x =>
      ((x.term key.1.2 0, update m a x.masks), update c (.dither a) (.pure (asD x.dither))) := by
  simp only [reading, lawWith_seq, law_getItems early e, PMF.pure_bind, lawWith_sample, PMF.bind_map, comp_def, law_putDither,
    law_get_point early (update_self (Cell.dither a) _ c), lawWith_pure, onItems, pbind, ppure, PMF.map_bind, PMF.pure_map]
  rfl

end NunatakCores.Plain.Store
