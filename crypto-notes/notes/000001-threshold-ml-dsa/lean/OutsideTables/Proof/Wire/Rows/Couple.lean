import OutsideTables.Proof.Wire.Plan
import MoulinCores.Proof.Cells
import MoulinCores.Proof.Late.BlindFacts

/-! # Two programs on two tables of cells, step by step -/
noncomputable section
namespace OutsideTables.Wire.RowStep
open Common Common.KeyOnly Function Classical MoulinCores
variable {Z α α' β β' : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {I : Tab V → Tab V → Prop} {T T' : Tab V}

/-- The second table keeps each cell of the first one. -/
def Ext (T U : Tab V) : Prop := ∀ c v, T c = some v → U c = some v
theorem Ext.refl (T : Tab V) : Ext T T := fun _ _ h => h
theorem Ext.trans {T U W : Tab V} (a : Ext T U) (b : Ext U W) : Ext T W := fun c v h => b c v (a c v h)
theorem Ext.update {c : Z} (h : T c = none) (v : V c) : Ext T (update T c (some v)) := fun c' w e => by
  rw [update_of_ne (by rintro rfl; simp [h] at e)]; exact e
theorem Ext.ne {U : Tab V} (e : Ext T U) {c : Z} (h : T c ≠ none) : U c = T c := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  rw [hv, e c v hv]

variable (ν I T T') in
/-- An exact coupling of two runs, which keeps `I` and ends in `Q`. -/
def Cp (p : Prog Z V α) (p' : Prog Z V α') (Q : α → α' → Tab V → Tab V → Prop) : Prop :=
  Coupled (fun r r' => Q r.1 r'.1 r.2 r'.2 ∧ I r.2 r'.2 ∧ Ext T r.2 ∧ Ext T' r'.2) 1 0 (lawWith (ro ν) p T) (lawWith (ro ν) p' T')
/-- Equal results. -/
abbrev Same : α → α → Tab V → Tab V → Prop := fun a a' _ _ => a = a'
/-- Both tables hold the same value of the cell, and a common draw keeps `I`. -/
def Shared (I : Tab V → Tab V → Prop) (c : Z) : Prop :=
  ∀ T T', I T T' → T c = T' c ∧ ∀ v, T c = none → I (update T c (some v)) (update T' c (some v))

namespace Cp
variable {p : Prog Z V α} {p' : Prog Z V α'} {Q Q' : α → α' → Tab V → Tab V → Prop} {S : β → β' → Tab V → Tab V → Prop}
theorem pure {a : α} {a' : α'} (i : I T T') (h : Q a a' T T') : Cp ν I T T' (pure a) (pure a') Q := Coupled.pure ⟨h, i, .refl _, .refl _⟩
theorem mono (h : Cp ν I T T' p p' Q) (m : ∀ a a' U U', Q a a' U U' → I U U' → Ext T U → Ext T' U' → Q' a a' U U') : Cp ν I T T' p p' Q' :=
  Coupled.mono h (fun _ _ e => ⟨m _ _ _ _ e.1 e.2.1 e.2.2.1 e.2.2.2, e.2⟩) le_rfl le_rfl
theorem bind {f : α → Prog Z V β} {f' : α' → Prog Z V β'} (h : Cp ν I T T' p p' Q)
    (k : ∀ a a' U U', Q a a' U U' → I U U' → Ext T U → Ext T' U' → Cp ν I U U' (f a) (f' a') S) : Cp ν I T T' (p >>= f) (p' >>= f') S := by
  unfold Cp
  rw [lawWith_seq, lawWith_seq]
  exact coupled_seq h fun r r' e => Coupled.mono (k _ _ _ _ e.1 e.2.1 e.2.2.1 e.2.2.2)
    (fun _ _ g => ⟨g.1, g.2.1, e.2.2.1.trans g.2.2.1, e.2.2.2.trans g.2.2.2⟩) le_rfl le_rfl
theorem same {p p' : Prog Z V α} {f : α → Prog Z V β} {f' : α → Prog Z V β'} (h : Cp ν I T T' p p' Same)
    (k : ∀ a U U', I U U' → Ext T U → Ext T' U' → Cp ν I U U' (f a) (f' a) S) : Cp ν I T T' (p >>= f) (p' >>= f') S :=
  h.bind fun a _ U U' e => e ▸ k a U U'
theorem map {f : α → β} {f' : α' → β'} (h : Cp ν I T T' p p' fun a a' => S (f a) (f' a')) : Cp ν I T T' (f <$> p) (f' <$> p') S := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ _ e i _ _ => .pure i e
theorem sample (μ : PMF α) (i : I T T') : Cp ν I T T' (sample μ) (sample μ) Same :=
  coupled_maps μ fun _ _ => ⟨rfl, i, .refl _, .refl _⟩
theorem draw {γ : Type} (μ : PMF γ) {f : γ → Prog Z V α} {f' : γ → Prog Z V α'} (h : ∀ u, Cp ν I T T' (f u) (f' u) Q) :
    Cp ν I T T' (Common.sample μ >>= f) (Common.sample μ >>= f') Q := coupled_binds μ fun u _ => h u
theorem ite {c : Prop} [Decidable c] {q : Prog Z V α} {q' : Prog Z V α'} (a : c → Cp ν I T T' p p' Q) (b : ¬ c → Cp ν I T T' q q' Q) :
    Cp ν I T T' (if c then p else q) (if c then p' else q') Q := by split_ifs with h; exacts [a h, b h]
theorem cell {c : Z} (h : Shared I c) (i : I T T') : Cp ν I T T' (call c) (call c) fun v v' U _ => v = v' ∧ U c = some v := by
  unfold Cp
  rw [lawWith_call, lawWith_call]
  rcases e : T c with _ | v
  · have e' := (h T T' i).1 ▸ e
    rw [ro_none ν e, ro_none ν e']
    exact coupled_maps _ fun v _ => ⟨⟨rfl, update_self c (some v) T⟩, (h T T' i).2 v e, .update e v, .update e' v⟩
  · rw [ro_some ν e, ro_some ν ((h T T' i).1 ▸ e)]
    exact Coupled.pure ⟨⟨rfl, e⟩, i, .refl _, .refl _⟩
theorem only {P : Z → Prop} (hP : ∀ c, P c → Shared I c) {p : Prog Z V α} (h : Only P p) (i : I T T') : Cp ν I T T' p p Same := by
  induction p generalizing T T' with
  | ret a => exact .pure i rfl
  | draw μ k ih =>
    unfold Cp
    exact coupled_binds μ fun b hb => ih b (h b hb) i
  | ask c k ih => exact (cell (hP c h.1) i).bind fun v _ _ _ e i _ _ => e.1 ▸ ih v (h.2 v) i
/-- The right side reads a cell that it holds. -/
theorem drawn {c : Z} {v : V c} {f : V c → Prog Z V α'} (e : T' c = some v) (h : Cp ν I T T' p (f v) Q) : Cp ν I T T' p (call c >>= f) Q := by
  unfold Cp
  rwa [lawWith_call_seq, ro_some ν e, PMF.pure_bind]
/-- The right side reads a cell that `I` does not read. -/
theorem junk {c : Z} {f : V c → Prog Z V α'} (free : ∀ v, T' c = none → I T (update T' c (some v))) (i : I T T')
    (h : ∀ v U', I T U' → Ext T' U' → Cp ν I T U' p (f v) Q) : Cp ν I T T' p (call c >>= f) Q := by
  rcases e : T' c with _ | v
  · unfold Cp
    rw [lawWith_call_seq, ro_none ν e, PMF.bind_map]
    exact coupled_right _ fun v _ => Coupled.mono (h v _ (free v e) (.update e v))
      (fun _ _ g => ⟨g.1, g.2.1, g.2.2.1, (Ext.update e v).trans g.2.2.2⟩) le_rfl le_rfl
  · exact drawn e (h v _ i (.refl _))
theorem each {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z V α'} {Q : Fin n → α → α' → Tab V → Tab V → Prop}
    (m : ∀ j a a' U U' W W', Q j a a' U U' → Ext U W → Ext U' W' → Q j a a' W W')
    (h : ∀ j U U', I U U' → Ext T U → Ext T' U' → Cp ν I U U' (f j) (f' j) (Q j)) (i : I T T') :
    Cp ν I T T' (each n f) (each n f') fun a a' U U' => ∀ j, Q j (a j) (a' j) U U' := by
  induction n generalizing T T' with
  | zero => exact .pure i fun j => j.elim0
  | succ n ih =>
    refine (h 0 _ _ i (.refl _) (.refl _)).bind fun a a' U U' e i x x' => ?_
    refine (ih (fun j => m j.succ) (fun j W W' i y y' => h j.succ W W' i (x.trans y) (x'.trans y')) i).bind fun v v' W W' g i y y' => .pure i fun j => ?_
    cases j using Fin.cases with
    | zero => exact m _ _ _ _ _ _ _ e y y'
    | succ j => exact g j
theorem each_same {n : ℕ} {f f' : Fin n → Prog Z V α} (h : ∀ j U U', I U U' → Ext T U → Ext T' U' → Cp ν I U U' (f j) (f' j) Same) (i : I T T') :
    Cp ν I T T' (Common.each n f) (Common.each n f') Same :=
  (each (Q := fun _ => Same) (fun _ _ _ _ _ _ _ e _ _ => e) h i).mono fun _ _ _ _ e _ _ _ => funext e
/-- The right side reads cells that it holds. -/
theorem drawn_each {n : ℕ} {W : Type} {g : Fin n → Prog Z V W} {w : Fin n → W} {f : (Fin n → W) → Prog Z V α'}
    (e : ∀ j, lawWith (ro ν) (g j) T' = .pure (w j, T')) (h : Cp ν I T T' p (f w) Q) : Cp ν I T T' p (Common.each n g >>= f) Q := by
  have : lawWith (ro ν) (Common.each n g) T' = .pure (w, T') := by
    clear h f
    induction n with
    | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
    | succ n ih =>
      rw [Common.each, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, ih (fun j => e j.succ), PMF.pure_bind]
      exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail w) rfl)
  unfold Cp
  rwa [lawWith_seq, this, PMF.pure_bind]
end Cp

theorem only_bind {P : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Only P p) (k : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw μ g ih => exact fun b hb => ih b (h b hb)
  | ask c g ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem only_pure {P : Z → Prop} (a : α) : Only P (pure a : Prog Z V α) := trivial
theorem only_map {P : Z → Prop} {p : Prog Z V α} (f : α → β) (h : Only P p) : Only P (f <$> p) := by
  rw [← bind_pure_comp]; exact only_bind h fun _ => trivial
theorem only_call {P : Z → Prop} {c : Z} (h : P c) : Only P (call c : Prog Z V (V c)) := ⟨h, fun _ => trivial⟩
theorem only_sample {P : Z → Prop} (μ : PMF α) : Only P (sample μ : Prog Z V α) := fun _ _ => trivial
theorem only_each {P : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ j, Only P (f j)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun j => h j.succ) fun _ => trivial
theorem only_ite {P : Z → Prop} {c : Prop} [Decidable c] {p q : Prog Z V α} (a : Only P p) (b : Only P q) : Only P (if c then p else q) := by
  split_ifs <;> assumption

variable {p : Profile} {R : Rings p}
theorem odds_le {h h' : Host R} (u : Under (under (ro (Cell.law R)) h) ({}, fun _ => none) (under (ro (Cell.law R)) h') ({}, fun _ => none))
    (E : Caller R Prop) : odds h E ≤ odds h' E := by
  have e (h : Host R) : lazy (Cell.law R) (Prod.fst <$> E.serve h {}) (fun _ => none) True =
      mean (lawWith (under (ro (Cell.law R)) h) E ({}, fun _ => none)) fun r => ind r.1 := by
    rw [← mean_ind_true, Blur.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve]
  unfold odds
  rw [e, e]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (u Prop E ind ind_le_one)

end OutsideTables.Wire.RowStep
