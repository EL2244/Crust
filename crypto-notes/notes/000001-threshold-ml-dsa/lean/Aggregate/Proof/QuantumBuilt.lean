import Aggregate.Statement.QuantumBuilt
import Aggregate.Proof.Quantum
import Aggregate.Proof.QuantumBuiltCounts
import Quantum.Extract.Proof.Exact
import Quantum.Extract.Proof.CellsSlot
/-! # The named program has the law of the recorded run -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum Matrix Finset
open _root_.Quantum.Extract (DB onDB onOwn part look turn measuring empty Within tab full mk own db swap settle)
open scoped ENNReal

/-- The same order with the classical test of equality, which the definitions of `Statement.Quantum` use. -/
@[reducible] def classical {C : Type} (o : LinearOrder C) : LinearOrder C :=
  { o with
    toDecidableEq := fun a b => propDecidable (a = b)
    compare_eq_compareOfLessAndEq := fun a b => by convert o.compare_eq_compareOfLessAndEq a b }
theorem classical_eq {C : Type} (o : LinearOrder C) : classical o = o := by
  cases o; simp only [classical]; congr; exact Subsingleton.elim _ _
/-- A type with a chosen order. -/
class Ordered (C : Type) where order : LinearOrder C
@[reducible] def Ordered.linear (C : Type) [o : Ordered C] : LinearOrder C := classical o.order
attribute [local instance] Ordered.linear

variable {C V W : Type} [Fintype C] [Ordered C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ} {Q : Type}
  {A : Q → Type} {α β σ : Type}

theorem entry_swap (o : Option V) (v : V) : entry o v = swap o (some v) := by
  cases o <;> rfl

/-- The reflection at a table is the product of `entry`. -/
theorem turn_full (L : Finset C) (R : C → Option V) (hL : ∀ c, c ∈ L ↔ R c ≠ none) (D : DB C V) (H : C → V) :
    turn L D (full H) = toDB R D H := by
  unfold turn toDB
  refine prod_congr rfl fun c _ => ?_
  by_cases h : R c = none
  · rw [if_neg (fun m => (hL c).1 m h), if_pos h, entry_swap]; rfl
  · rw [if_pos ((hL c).2 h), if_neg h]; rfl

/-- The vector beside the tables, read at the database D. -/
theorem turn_tab_apply (L : Finset C) (Ψ : (C → V) → (regs C V W K).Basis → ℂ) (z : (dbRegs C V W K).Basis) :
    (onDB (turn L) *ᵥ tab Ψ) z = ∑ H, turn L (db z) (full H) * Ψ H (own z) := by
  rw [Extract.onDB_mulVec]
  have : ∀ D, tab Ψ (mk (own z) D) = ∑ H, if D = full H then Ψ H (own z) else 0 := fun D => rfl
  simp only [this, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_eq_single (full H) (fun D _ hD => by rw [if_neg hD, mul_zero]) (by simp), if_pos rfl]

theorem mass_turn_tab (L : Finset C) (Ψ : (C → V) → (regs C V W K).Basis → ℂ) :
    mass (onDB (turn L) *ᵥ tab Ψ) = total Ψ := by
  have u : (onDB (S := regs C V W K) (turn (Y := V) L))ᴴ * onDB (turn L) = 1 := by
    rw [Extract.onDB_conj, Extract.turn_conj, Extract.onDB_mul, Extract.turn_mul, Extract.onDB_one]; exact Extract.one_eq _ _
  rw [Extract.mass_keeps (u.trans (Extract.one_eq _ _)), Extract.mass_eq, sum_comm]
  refine (sum_of_injOn full Extract.full_injective.injOn (fun _ _ => mem_univ _) (fun D _ hD => ?_) fun H _ => ?_).symm
  · exact sum_eq_zero fun b _ => by
      rw [Extract.tab_other Ψ (z := mk b D) fun H e => hD ⟨H, by simp, Eq.symm e⟩]; simp
  · exact sum_congr rfl fun b _ => by rw [Extract.tab_full]

/-- The weight of the database D in the final measurement. -/
theorem mass_part (L : Finset C) (R : C → Option V) (hL : ∀ c, c ∈ L ↔ R c ≠ none) (Ψ : (C → V) → (regs C V W K).Basis → ℂ)
    (D : DB C V) : mass (onDB (part (· = D)) *ᵥ (onDB (turn L) *ᵥ tab Ψ)) =
      mass fun z : (regs C V W K).Basis => ∑ h, toDB R D h * Ψ h z := by
  rw [Extract.mass_eq, sum_comm]
  rw [sum_eq_single D (fun D' _ hD' => sum_eq_zero fun b _ => by simp [Extract.part_mulVec, hD']) (by simp)]
  refine sum_congr rfl fun b _ => ?_
  simp only [Extract.part_mulVec, Extract.db_mk, if_true, turn_tab_apply, Extract.own_mk, turn_full L R hL]

theorem sum_mass_part (L : Finset C) (R : C → Option V) (hL : ∀ c, c ∈ L ↔ R c ≠ none)
    (Ψ : (C → V) → (regs C V W K).Basis → ℂ) :
    ∑ D : DB C V, mass (fun z : (regs C V W K).Basis => ∑ h, toDB R D h * Ψ h z) = total Ψ := by
  rw [← mass_turn_tab L Ψ, Extract.mass_eq, Finset.sum_comm]
  refine sum_congr rfl fun D _ => ?_
  unfold mass
  refine sum_congr rfl fun b _ => ?_
  rw [turn_tab_apply]
  simp only [Extract.db_mk, Extract.own_mk, turn_full L R hL]

theorem look_turn_tab (L : Finset C) (c : C) (v : V ⊕ V) (Ψ : (C → V) → (regs C V W K).Basis → ℂ) :
    look L c v *ᵥ (onDB (turn L) *ᵥ tab Ψ) = onDB (turn (insert c L)) *ᵥ (onDB (settle c v) *ᵥ tab Ψ) := by
  rw [look, ← Extract.onDB_mul, ← Extract.onDB_mul, ← mulVec_mulVec, ← mulVec_mulVec, Extract.turn_turn]

variable (h : (x : Q) → σ → PMF (A x × σ)) (val : σ → Prog Q A V → V) (out : α → (C → Option V) → DB C V → β)
  (φ : β × σ → ℝ≥0∞)

theorem form_named (t : Program C V W K Q A α) (ht : Good t) (Ψ : Joint C V W K)
    (R : C → Option V) (L : Finset C) (hL : ∀ c, c ∈ L ↔ R c ≠ none) (hH : Held R Ψ) (s : σ) :
    (named out t R L).form h val φ (onDB (turn L) *ᵥ tab Ψ) s =
      ENNReal.ofReal (total Ψ) * mean h (recorded t Ψ R) s fun y => φ (out y.1.1 y.1.2.1 y.1.2.2, y.2) := by
  induction t generalizing Ψ R L s with
  | ret a =>
    rw [named, Extract.form_measuring]
    simp only [Tree.form, recorded, mean_draw, mean_ret]
    let w : (C → Option V) → ℝ := fun D => mass fun z : (regs C V W K).Basis => ∑ h, toDB R D h * Ψ h z
    refine Eq.trans ?_ ((congrArg (ENNReal.ofReal · * _) (sum_mass_part L R hL Ψ)).symm.trans
      (weighted_tsum w (fun _ => mass_nonneg _) fun D => φ (out a R D, s))).symm
    exact sum_congr rfl fun D _ => by rw [mass_part L R hL Ψ D, mul_comm]
  | draw p k ih =>
    simp only [named, Tree.form, recorded, mean_draw, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (ht b (by simpa using hb)) Ψ R L hL hH s, mul_left_comm]
  | ask x k ih =>
    cases x with
    | inl q =>
      simp only [named, Tree.form, recorded, mean_ask, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun r => by rw [ih r.1 (ht r.1) Ψ R L hL hH r.2, mul_left_comm]
    | inr c =>
      rw [named, Extract.form_measuring, Fintype.sum_sum_type]
      simp only [look_turn_tab, Extract.settle_inr_tab, mulVec_zero, form_zero, sum_const_zero, add_zero]
      simp only [settle, Extract.part_tab, Sum.elim_inl, id, full, Option.some.injEq]
      cases hc : R c with
      | none =>
        simp only [recorded, hc, Option.elim_none, mean_draw]
        rw [sum_congr rfl fun y _ => ih y (ht y) _ _ (insert c L) (fun c' => by
          by_cases e : c' = c
          · subst e; simp
          · rw [mem_insert, update_of_ne e, ← hL c']; simp [e]) (held_put hH c y) s]
        rw [← total_split Ψ c, weighted_tsum _ fun _ => total_nonneg _]
      | some v₀ =>
        have hcL : c ∈ L := (hL c).2 (by simp [hc])
        rw [sum_eq_single v₀]
        · have e : (fun H : C → V => if H c = v₀ then Ψ H else 0 : Joint C V W K) = Ψ := funext fun H => by
            by_cases h0 : Ψ H = 0
            · simp [h0]
            · rw [if_pos (hH H h0 c v₀ hc)]
          have e2 : update R c (some v₀) = R := by rw [← hc]; exact update_eq_self c R
          rw [e, insert_eq_of_mem hcL, e2, ih v₀ (ht v₀) Ψ R L hL hH s]
          simp only [recorded, hc, Option.elim_some]
        · intro y _ hy
          have e : (fun H : C → V => if H c = y then Ψ H else 0 : Joint C V W K) = 0 := funext fun H => by
            by_cases h0 : Ψ H = 0
            · simp [h0]
            · rw [if_neg (fun e => hy (e.symm.trans (hH H h0 c v₀ hc)).symm.symm)]; rfl
          rw [e, show tab (0 : Joint C V W K) = 0 from funext fun z => by simp [Extract.tab], mulVec_zero, form_zero]
        · simp
  | act m op k ih =>
    simp only [named, Tree.form, recorded, mean_draw]
    have e (i : Fin (m + 1)) : onOwn (op i) *ᵥ (onDB (turn L) *ᵥ tab Ψ) =
        onDB (turn L) *ᵥ tab (fun H => op i *ᵥ Ψ H : Joint C V W K) := by
      rw [mulVec_mulVec, ← Extract.onDB_onOwn, ← mulVec_mulVec, Extract.onOwn_tab]
    simp only [e]
    rw [sum_congr rfl fun i _ => ih i (ht.2 i) _ R L hL (held_act hH (op i)) s, ← total_act ht.1 Ψ,
      weighted_tsum _ fun _ => total_nonneg _]
  | layer l f k ih =>
    rw [named, if_pos (funext ht.1)]
    simp only [Tree.form, recorded]
    rw [Fin.sum_univ_one, Extract.query_mulVec, Extract.turn_turn, Extract.adds_tab, ← total_shift Ψ l]
    exact ih ht.2 _ R L hL (held_shift hH l) s

theorem empty_start (ψ : (regs C V W K).Basis → ℂ) : empty ψ = onDB (turn (∅ : Finset C)) *ᵥ tab (start ψ) := by
  rw [Extract.empty_eq]
  refine congrArg (fun Ψ => onDB (turn (∅ : Finset C)) *ᵥ tab Ψ) (funext fun H => funext fun z => ?_)
  have e : √((Fintype.card V : ℝ) ^ Fintype.card C) = √(Fintype.card V : ℝ) ^ Fintype.card C := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by positivity)]
  simp only [start, Pi.smul_apply, smul_eq_mul, Fintype.card_fun, Nat.cast_pow, e, Complex.ofReal_pow, one_div, inv_pow]
  rw [div_eq_inv_mul]

theorem same_named {t : Program C V W K Q A α} (ht : Good t) {ψ} (hψ : mass ψ = 1) {q d}
    (hc : (named out t (fun _ => none) ∅).Caps (fun _ => false) ⊥ q d 0) :
    Same ((fun r => out r.1 r.2.1 r.2.2) <$> record t ψ) ((named out t (fun _ => none) ∅).shadow (empty ψ)) := by
  intro σ h s
  refine Lifting.eq_of_means fun φ => ?_
  have right := mean_eq_form h (fun _ _ => 0) φ hc (fun _ _ u => u.elim) ((Extract.mass_empty (C := C) (Y := V) ψ).trans hψ) s
  have left := form_named h (fun _ _ => 0) out φ t ht (start ψ) (fun _ => none) ∅ (by simp) (held_empty _) s
  rw [total_start hψ, ENNReal.ofReal_one, one_mul, ← empty_start] at left
  exact ((mean_map h _ _ s φ).trans left.symm).trans right.symm
end Aggregate.Quantum

namespace Aggregate.Quantum
open Classical Common _root_.Quantum
theorem named_claim (C V W : Type) [Fintype C] [o : LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W]
    (K : ℕ) {Q : Type} (α β : Type) (A : Q → Type) : Named C V W K α β A := by
  intro out p ψ q d n hψ B
  refine ⟨fun hp => ⟨?_, spends_of_counts hp⟩, fun ok t e hp =>
    ⟨thin_named_empty out hp _ _ ψ, fun _ _ h => caps_of_skel (caps_named out hp _ _) (calls_named out h _ _)⟩⟩
  have hc := caps_named out (spends_of_counts hp) (fun _ => none) ∅
  obtain ⟨o', rfl⟩ : ∃ o', o = classical o' := ⟨o, (classical_eq o).symm⟩
  exact @same_named C V W _ ⟨o'⟩ _ _ _ _ K Q A α β out p hp.good ψ hψ _ _ hc
end Aggregate.Quantum
