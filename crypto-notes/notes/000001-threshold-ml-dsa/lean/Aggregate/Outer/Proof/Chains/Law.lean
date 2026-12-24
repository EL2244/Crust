import Aggregate.Outer.Proof.Oracle.Zero
import Aggregate.Outer.Statement.Chains
open Compressed

open Classical

namespace Aggregate.Iop.Chains

open Aggregate.Iop.Oracle

variable {C V W : Type} {K : ℕ}

section Cell
variable [Fintype V]

noncomputable def entryR (o : Option V) (v : V) : ℝ :=
  match o with
  | none => 1 / √(Fintype.card V : ℝ)
  | some u => (if u = v then 1 else 0) - 1 / Fintype.card V

theorem entryS_eq (o : Option V) (v : V) : entryS o v = (entryR o v : ℂ) := by
  cases o with
  | none => simp [entryS, entryR]
  | some u => simp only [entryS, entryR]; push_cast; split_ifs <;> simp

theorem entryR_orth [Nonempty V] (v v' : V) :
    ∑ o : Option V, entryR o v * entryR o v' = if v = v' then 1 else 0 := by
  have hM : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_option]
  simp only [entryR]
  have h1 : 1 / √(Fintype.card V : ℝ) * (1 / √(Fintype.card V : ℝ)) = 1 / Fintype.card V := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hM.le]
  rw [h1]
  have h2 : ∀ u : V, ((if u = v then (1 : ℝ) else 0) - 1 / Fintype.card V) *
      ((if u = v' then 1 else 0) - 1 / Fintype.card V) =
      (if u = v then (if u = v' then 1 else 0) else 0) - (if u = v then 1 else 0) / Fintype.card V -
        (if u = v' then 1 else 0) / Fintype.card V + 1 / (Fintype.card V) ^ 2 := by
    intro u; split_ifs <;> ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : v = v'
  · subst h; simp; field_simp; ring
  · simp [h]; field_simp; ring

end Cell

section Iso
variable [Fintype C] [Fintype V] [Nonempty V]

noncomputable def cellR (R : DB C V) (c : C) (o : Option V) (v : V) : ℝ :=
  if R c = none then entryR o v else if o = some v then 1 else 0

omit [Nonempty V] in
theorem toDB_eq (R D : DB C V) (h : C → V) : toDB R D h = ((∏ c, cellR R c (D c) (h c) : ℝ) : ℂ) := by
  unfold toDB cellR
  push_cast
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> simp [entryS_eq]

omit [Fintype C] in
theorem cellR_orth (R : DB C V) (c : C) (v v' : V) :
    ∑ o : Option V, cellR R c o v * cellR R c o v' = if v = v' then 1 else 0 := by
  unfold cellR
  by_cases hR : R c = none
  · simp only [hR, if_true]; exact entryR_orth v v'
  · simp only [hR, if_false]
    rw [Fintype.sum_option]
    simp only [reduceCtorEq, if_false, mul_zero, zero_add, Option.some.injEq]
    by_cases h : v = v' <;> simp [h, eq_comm]

theorem toDB_orth (R : DB C V) (h h' : C → V) :
    ∑ D : DB C V, (∏ c, cellR R c (D c) (h c)) * (∏ c, cellR R c (D c) (h' c)) =
      if h = h' then 1 else 0 := by
  have e : ∀ D : DB C V, (∏ c, cellR R c (D c) (h c)) * (∏ c, cellR R c (D c) (h' c)) =
      ∏ c, (cellR R c (D c) (h c) * cellR R c (D c) (h' c)) := fun D => (Finset.prod_mul_distrib).symm
  simp only [e]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun c o => cellR R c o (h c) * cellR R c o (h' c))]
  simp only [cellR_orth]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, forall_const]
  congr 1
  exact propext ⟨fun H => funext H, fun H c => by rw [H]⟩

end Iso

section Mass
variable [Fintype C] [Fintype V] [Nonempty V]

theorem sq_norm_eq_re (x : ℂ) : ‖x‖ ^ 2 = (starRingEnd ℂ x * x).re := by
  rw [Complex.conj_mul']; norm_cast

omit [Nonempty V] in
theorem toDB_real (R D : DB C V) (h : C → V) : starRingEnd ℂ (toDB R D h) = toDB R D h := by
  rw [toDB_eq, Complex.conj_ofReal]

theorem iso_norm (R : DB C V) (a : (C → V) → ℂ) :
    ∑ D : DB C V, ‖∑ h, toDB R D h * a h‖ ^ 2 = ∑ h, ‖a h‖ ^ 2 := by
  simp only [sq_norm_eq_re, ← Complex.re_sum]
  congr 1
  have e1 : ∀ D : DB C V, starRingEnd ℂ (∑ h, toDB R D h * a h) * (∑ h, toDB R D h * a h) =
      ∑ h, ∑ h', starRingEnd ℂ (a h) * a h' * (toDB R D h * toDB R D h') := by
    intro D
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    rw [map_mul, toDB_real]; ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ h' : C → V, ∑ D : DB C V, starRingEnd ℂ (a h) * a h' * (toDB R D h * toDB R D h') =
      starRingEnd ℂ (a h) * a h' * (if h = h' then 1 else 0) := by
    intro h'
    rw [← Finset.mul_sum]
    congr 1
    simp only [toDB_eq]
    rw [show (if h = h' then (1 : ℂ) else 0) = ((if h = h' then (1 : ℝ) else 0 : ℝ) : ℂ) by
      split_ifs <;> simp, ← toDB_orth R h h']
    push_cast
    rfl
  simp only [e2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [Fintype W]

theorem sum_mass_toDB (R : DB C V) (Ψ : (C → V) → Reg C V W K → ℂ) :
    ∑ D : DB C V, mass (fun z => ∑ h, toDB R D h * Ψ h z) = ∑ h, mass (Ψ h) := by
  unfold mass
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun h z => ‖Ψ h z‖ ^ 2)]
  exact Finset.sum_congr rfl fun z _ => iso_norm R fun h => Ψ h z

end Mass

section Shift
variable [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

def shiftEquiv (h : C → V) (slots : Finset (Fin K)) : Reg C V W K ≃ Reg C V W K where
  toFun z := (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2)
  invFun z := (z.1, fun i => if i ∈ slots then z.2.1 i + h (z.1 i) else z.2.1 i, z.2.2)
  left_inv z := by
    rcases z with ⟨x, y, w⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    funext i; split_ifs <;> simp
  right_inv z := by
    rcases z with ⟨x, y, w⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    funext i; split_ifs <;> simp

theorem mass_shift (h : C → V) (slots : Finset (Fin K)) (ψ : Reg C V W K → ℂ) :
    mass (fun z => ψ (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2)) =
      mass ψ := by
  unfold mass
  exact Equiv.sum_comp (shiftEquiv h slots) (fun z => ‖ψ z‖ ^ 2)

omit [AddCommGroup V] in
theorem mass_zero : mass (0 : Reg C V W K → ℂ) = 0 := by simp [mass]

omit [AddCommGroup V] in
theorem mass_ite (p : Prop) [Decidable p] (ψ : Reg C V W K → ℂ) :
    mass (if p then ψ else 0) = if p then mass ψ else 0 := by
  split_ifs <;> simp [mass_zero]

omit [AddCommGroup V] in
theorem mass_smul (s : ℂ) (ψ : Reg C V W K → ℂ) : mass (s • ψ) = ‖s‖ ^ 2 * mass ψ := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

end Shift

section Moves
variable [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

theorem measuredFrom_true (P : Prog C V W K) : ∀ (q d n : ℕ), P.Caps q d n →
    ∀ (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
      measuredFrom (fun _ _ => True) P Ψ R = ∑ h, mass (Ψ h) := by
  induction P with
  | stop =>
    intro q d n _ Ψ R
    simp only [measuredFrom, if_true]
    exact sum_mass_toDB R Ψ
  | call c next ih =>
    rintro q d n ⟨-, hn⟩ Ψ R
    simp only [measuredFrom]
    rw [Finset.sum_congr rfl fun v _ => ih v q d (n - 1) (hn v) _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [mass_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | layer slots next ih =>
    rintro q d n ⟨-, -, hn⟩ Ψ R
    simp only [measuredFrom]
    rw [ih _ _ _ hn]
    exact Finset.sum_congr rfl fun h _ => mass_shift h slots (Ψ h)
  | act m op next ih =>
    rintro q d n ⟨hop, hn⟩ Ψ R
    simp only [measuredFrom]
    rw [Finset.sum_congr rfl fun o _ => ih o q d n (hn o) _ _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => sum_mass_act op hop (Ψ h)

theorem score_smul (h : C → V) (e : DB C V → ℝ) (a : DB C V → C → ℝ) (s : ℂ) (P : Prog C V W K) :
    ∀ ψ D, P.score h e a (s • ψ) D = ‖s‖ ^ 2 * P.score h e a ψ D := by
  induction P with
  | stop => intro ψ D; simp only [Prog.score, mass_smul]; ring
  | call c next ih => intro ψ D; simp only [Prog.score, mass_smul, ih]; ring
  | layer slots next ih => intro ψ D; exact ih _ D
  | act m op next ih =>
    intro ψ D
    simp only [Prog.score, Matrix.mulVec_smul, ih, Finset.mul_sum]

theorem score_zero_state (h : C → V) (e : DB C V → ℝ) (a : DB C V → C → ℝ) (P : Prog C V W K)
    (D : DB C V) : P.score h e a 0 D = 0 := by
  have := score_smul h e a 0 P 0 D
  simpa using this

theorem measuredFrom_rec (E : DB C V → Prop) (P : Prog C V W K) :
    ∀ (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
      measuredFrom (fun R _ => E R) P Ψ R =
        ∑ h, P.score h (fun D => if E D then 1 else 0) (fun _ _ => 0) (Ψ h) R := by
  induction P with
  | stop =>
    intro Ψ R
    simp only [measuredFrom, Prog.score]
    by_cases hE : E R
    · simp only [hE, if_true, one_mul]; exact sum_mass_toDB R Ψ
    · simp [hE]
  | call c next ih =>
    intro Ψ R
    simp only [measuredFrom, Prog.score, ite_self, zero_mul, zero_add]
    rw [Finset.sum_congr rfl fun v _ => ih v _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e : ∀ v, (next v).score h (fun D => if E D then 1 else 0) (fun _ _ => 0)
        (if h c = v then Ψ h else 0) (R.put c v) =
        if h c = v then (next (h c)).score h (fun D => if E D then 1 else 0) (fun _ _ => 0)
          (Ψ h) (R.put c (h c)) else 0 := by
      intro v
      by_cases hv : h c = v
      · subst hv; simp
      · simp only [hv, if_false]; exact score_zero_state h _ _ (next v) _
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | layer slots next ih => intro Ψ R; exact ih _ R
  | act m op next ih =>
    intro Ψ R
    simp only [measuredFrom, Prog.score]
    rw [Finset.sum_congr rfl fun o _ => ih o _ _, Finset.sum_comm]

theorem measuredFrom_le_add {E E₁ E₂ : DB C V → DB C V → Prop}
    (hE : ∀ R D, E R D → E₁ R D ∨ E₂ R D) (P : Prog C V W K) :
    ∀ (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
      measuredFrom E P Ψ R ≤ measuredFrom E₁ P Ψ R + measuredFrom E₂ P Ψ R := by
  induction P with
  | stop =>
    intro Ψ R
    simp only [measuredFrom]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ => ?_
    have h0 := mass_nonneg (fun z => ∑ h, toDB R D h * Ψ h z)
    by_cases h : E R D
    · rcases hE R D h with h1 | h1
      · simp only [h, h1, if_true]; split_ifs <;> linarith
      · simp only [h, h1, if_true]; split_ifs <;> linarith
    · simp only [h, if_false]; split_ifs <;> linarith
  | call c next ih =>
    intro Ψ R
    simp only [measuredFrom]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => ih v _ _
  | layer slots next ih => intro Ψ R; exact ih _ R
  | act m op next ih =>
    intro Ψ R
    simp only [measuredFrom]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => ih o _ _

def Held (R : DB C V) (Ψ : (C → V) → Reg C V W K → ℂ) : Prop :=
  ∀ h, Ψ h ≠ 0 → ∀ c u, R c = some u → h c = u

theorem measuredFrom_held (P : Prog C V W K) : ∀ (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
    Held R Ψ → measuredFrom (fun R D => ¬ R.Within D) P Ψ R = 0 := by
  induction P with
  | stop =>
    intro Ψ R hH
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun D _ => ?_
    by_cases hD : R.Within D
    · simp [hD]
    · have hz : (fun z => ∑ h, toDB R D h * Ψ h z) = 0 := by
        funext z
        refine Finset.sum_eq_zero fun h _ => ?_
        by_cases hΨ : Ψ h = 0
        · simp [hΨ]
        · simp only [DB.Within, not_forall] at hD
          obtain ⟨c, u, hRc, hDc⟩ := hD
          have hc := hH h hΨ c u hRc
          have : toDB R D h = 0 := by
            unfold toDB
            refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
            rw [hRc]
            simp only [reduceCtorEq, if_false, hc]
            rw [if_neg hDc]
          simp [this]
      simp only [hD, not_false_eq_true, if_true]
      rw [hz, mass_zero]
  | call c next ih =>
    intro Ψ R hH
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun v _ => ih v _ _ ?_
    intro h hΨ c' u hc'
    have hv : h c = v := by by_contra hv; exact hΨ (by simp [hv])
    have hΨ' : Ψ h ≠ 0 := by intro h0; exact hΨ (by simp [hv, h0])
    by_cases e : c' = c
    · subst e; rw [DB.put_self] at hc'; cases hc'; exact hv
    · rw [DB.put_of_ne _ _ e] at hc'; exact hH h hΨ' c' u hc'
  | layer slots next ih =>
    intro Ψ R hH
    refine ih _ R fun h hΨ => hH h fun h0 => hΨ ?_
    funext z; simp [h0]
  | act m op next ih =>
    intro Ψ R hH
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun o _ => ih o _ _ fun h hΨ => hH h fun h0 => hΨ ?_
    simp [h0, Matrix.mulVec_zero]

end Moves

section Flat
variable [Fintype C] [Fintype V] [Nonempty V]

omit [Fintype C] in
theorem sum_entryR_some (w : V) : ∑ v, entryR (some w) v = 0 := by
  have hM : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [entryR, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sum_agree_toDB {R D : DB C V} (hne : R ≠ D) : ∑ h ∈ agree R, toDB R D h = 0 := by
  have hag : agree R = Fintype.piFinset fun c => Finset.univ.filter fun v => ∀ u, R c = some u → v = u := by
    ext h; simp [mem_agree]
  simp only [toDB_eq]
  rw [← Complex.ofReal_sum, hag, ← Finset.prod_univ_sum _ (fun c v => cellR R c (D c) v)]
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  rw [Finset.prod_eq_zero (Finset.mem_univ c), Complex.ofReal_zero]
  cases hR : R c with
  | none =>
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp fun h0 : D c = none => hc (hR.trans h0.symm)
    simp only [cellR, hR, if_true, hw, reduceCtorEq, false_imp_iff, implies_true,
      Finset.filter_true]
    exact sum_entryR_some w
  | some u =>
    refine Finset.sum_eq_zero fun v hv => ?_
    have hvu : v = u := (Finset.mem_filter.mp hv).2 u rfl
    have hD : D c ≠ some v := fun h => hc (by rw [hR, h, hvu])
    simp [cellR, hR, hD]

end Flat

section Law
variable [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

theorem measuredFrom_flat (P : Prog C V W K) : ∀ (d n : ℕ), P.Caps 0 d n →
    ∀ (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
      (∃ φ, ∀ h, Ψ h = if h ∈ agree R then φ else 0) →
      measuredFrom (fun R D => R ≠ D) P Ψ R = 0 := by
  induction P with
  | stop =>
    rintro d n - Ψ R ⟨φ, hφ⟩
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun D _ => ?_
    by_cases hD : R = D
    · simp [hD]
    · have hz : (fun z => ∑ h, toDB R D h * Ψ h z) = 0 := by
        funext z
        have e : ∀ h, toDB R D h * Ψ h z = if h ∈ agree R then toDB R D h * φ z else 0 := by
          intro h; rw [hφ h]; split_ifs <;> simp
        simp only [e, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, sum_agree_toDB hD,
          zero_mul, Pi.zero_apply]
      rw [hz, mass_zero, ite_self]
  | call c next ih =>
    rintro d n ⟨-, hn⟩ Ψ R ⟨φ, hφ⟩
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun v _ => ih v d _ (hn v) _ _ ?_
    cases hR : R c with
    | none =>
      refine ⟨φ, fun h => ?_⟩
      rw [hφ h]
      by_cases h1 : h c = v <;> by_cases h2 : h ∈ agree R <;> simp [mem_agree_put hR, h1, h2]
    | some u =>
      by_cases huv : u = v
      · subst huv
        refine ⟨φ, fun h => ?_⟩
        rw [hφ h, DB.put_of_eq hR]
        by_cases h2 : h ∈ agree R
        · simp [h2, mem_agree.mp h2 c u hR]
        · simp [h2]
      · refine ⟨0, fun h => ?_⟩
        rw [hφ h]
        by_cases h2 : h ∈ agree R
        · simp [mem_agree.mp h2 c u hR, huv]
        · simp [h2]
  | layer slots next ih =>
    rintro d n ⟨hq, -, hn⟩ Ψ R ⟨φ, hφ⟩
    obtain rfl : slots = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hq)
    simp only [measuredFrom, Finset.notMem_empty, if_false]
    exact ih _ n (by simpa using hn) _ R ⟨φ, hφ⟩
  | act m op next ih =>
    rintro d n ⟨-, hn⟩ Ψ R ⟨φ, hφ⟩
    simp only [measuredFrom]
    refine Finset.sum_eq_zero fun o _ => ih o d n (hn o) _ R ⟨(op o).mulVec φ, fun h => ?_⟩
    rw [hφ h]
    split_ifs <;> simp

omit [Fintype W] [AddCommGroup V] in
theorem start_eq (ψ : Reg C V W K → ℂ) :
    (fun z => ψ z / (√(Fintype.card (C → V)) : ℝ)) =
      ((√(Fintype.card (C → V) : ℝ) : ℝ) : ℂ)⁻¹ • ψ := by
  funext z; simp [div_eq_inv_mul]

omit [Fintype W] in
theorem norm_start_sq :
    ‖((√(Fintype.card (C → V) : ℝ) : ℝ) : ℂ)⁻¹‖ ^ 2 = (Fintype.card (C → V) : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by positivity)]

theorem measured_rec (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (E : DB C V → Prop) :
    measured P ψ (fun R _ => E R) = P.prob ψ E := by
  unfold measured Prog.prob Prog.mean
  rw [measuredFrom_rec]
  simp only [start_eq, score_smul, norm_start_sq, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

theorem measured_true {P : Prog C V W K} {q d n : ℕ} (hP : P.Caps q d n) (ψ : Reg C V W K → ℂ) :
    measured P ψ (fun _ _ => True) = mass ψ := by
  have hN : (Fintype.card (C → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold measured
  rw [measuredFrom_true P q d n hP]
  simp only [start_eq, mass_smul, norm_start_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem measured_held (P : Prog C V W K) (ψ : Reg C V W K → ℂ) :
    measured P ψ (fun R D => ¬ R.Within D) = 0 :=
  measuredFrom_held P _ _ fun _ _ _ _ h => by cases h

theorem measured_flat {P : Prog C V W K} {d n : ℕ} (hP : P.Caps 0 d n) (ψ : Reg C V W K → ℂ) :
    measured P ψ (fun R D => R ≠ D) = 0 :=
  measuredFrom_flat P d n hP _ _ ⟨fun z => ψ z / (√(Fintype.card (C → V)) : ℝ), fun h => by
    rw [agree_empty, if_pos (Finset.mem_univ h)]⟩

theorem measured_le_add (P : Prog C V W K) (ψ : Reg C V W K → ℂ)
    {E E₁ E₂ : DB C V → DB C V → Prop} (hE : ∀ R D, E R D → E₁ R D ∨ E₂ R D) :
    measured P ψ E ≤ measured P ψ E₁ + measured P ψ E₂ :=
  measuredFrom_le_add hE P _ _

theorem measured_mono_within (P : Prog C V W K) (ψ : Reg C V W K → ℂ)
    {E E' : DB C V → DB C V → Prop} (hE : ∀ R D, R.Within D → E R D → E' R D) :
    measured P ψ E ≤ measured P ψ E' := by
  have h := measured_le_add P ψ (E := E) (E₁ := E') (E₂ := fun R D => ¬ R.Within D)
    fun R D hRD => (Classical.em (R.Within D)).elim (fun hw => Or.inl (hE R D hw hRD)) Or.inr
  rwa [measured_held, add_zero] at h

theorem prob_all_le_measured (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (A : DB C V → Prop) :
    P.prob ψ (fun D => ∀ D', D.Within D' → A D') ≤ measured P ψ fun _ D => A D := by
  rw [← measured_rec]
  exact measured_mono_within P ψ fun R D hw h => h D hw

end Law

theorem ob_law : ObLawStmt := by
  intro C V W _ _ _ _ K P ψ
  exact ⟨fun q d h hP => measured_true hP ψ, measured_rec P ψ, measured_held P ψ,
    fun d h hP => measured_flat hP ψ⟩

theorem ob_sound : ObSoundStmt := by
  intro hL C V W _ _ _ _ K S N luck P ψ q d h a e hM hN hluck hP hψ ha he
  exact (prob_all_le_measured P ψ S.sys.PP).trans
    (hL C V W K S N luck P ψ q d h a e hM hN hluck hP hψ ha he)

end Aggregate.Iop.Chains
