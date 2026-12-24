import NistP.Scalar.Table
import NistP.Scalar.WindowGroup
import Mathlib.Data.List.Forall2

/-!
# A plan that passes the check has no exceptional step
-/
namespace NistP

variable {G : Type*} [AddCommGroup G]

/-- The step is not exceptional for the point `P`. -/
def TStep.Ok (P : G) : TStep → Prop
  | .dbl a => a • P ≠ 0 ∧ a • P + a • P ≠ 0
  | .add a b => AddOk (a • P) (b • P)
  | .sub a b => AddOk (a • P) (b • P)

theorem TStep.ok_of_small {P : G} {n B : ℕ} (hP : addOrderOf P = n) (hB : B ≤ n) {s : TStep}
    (h : s.small B = true) : s.Ok P := by
  cases s with
  | dbl a =>
    simp only [TStep.small, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    have ha : |a| = (a.natAbs : ℤ) := by simp
    refine ⟨(nzMod_iff hP a).1 (nzMod_of_abs_lt h.1 (by omega)), ?_⟩
    rw [← add_smul]
    refine (nzMod_iff hP _).1 (nzMod_of_abs_lt (by omega) ?_)
    have : |a + a| = ((a + a).natAbs : ℤ) := by simp
    omega
  | add a b =>
    simp only [TStep.small, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have ha : |a| = (a.natAbs : ℤ) := by simp
    have hb : |b| = (b.natAbs : ℤ) := by simp
    exact (addOkZ_iff hP a b).1 (addOkZ_of_small h1 h2 h3 h4 (by omega))
  | sub a b =>
    simp only [TStep.small, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have ha : |a| = (a.natAbs : ℤ) := by simp
    have hb : |b| = (b.natAbs : ℤ) := by simp
    exact (addOkZ_iff hP a b).1 (addOkZ_of_small h1 h2 h3 h4 (by omega))

theorem checkSteps_small {B : ℕ} {outs : List ℤ} :
    ∀ {ss : List TStep} {known : List ℤ}, checkSteps B outs known ss = true →
      ∀ s ∈ ss, s.small B = true
  | [], _, _ => by simp
  | s :: ss, known, h => by
    simp only [checkSteps, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.2
    · exact checkSteps_small h.2 x hx

/-- STATUS: If a plan for a table passes the check with bound `B`, none of its doublings, sums and
differences is exceptional for any point of order at least `B`. -/
theorem TablePlan.steps_ok {t : TablePlan} {B : ℕ} (h : t.check B = true) {P : G} {n : ℕ}
    (hP : addOrderOf P = n) (hB : B ≤ n) : ∀ s ∈ t.steps, s.Ok P :=
  fun s hs => TStep.ok_of_small hP hB (checkSteps_small h s hs)

/-- The step is not exceptional whichever signs its operands are held with. -/
def TStep.OkSigned (P : G) : TStep → Prop
  | .dbl a => ∀ s, (sgn s * a) • P ≠ 0 ∧ (sgn s * a) • P + (sgn s * a) • P ≠ 0
  | .add a b => ∀ s t, AddOk ((sgn s * a) • P) ((sgn t * b) • P)
  | .sub a b => ∀ s t, AddOk ((sgn s * a) • P) ((sgn t * b) • P)

theorem AddOk.sgn_smul_both {P : G} {a b : ℤ} (h : AddOk (a • P) (b • P)) (s t : Bool) :
    AddOk ((sgn s * a) • P) ((sgn t * b) • P) := by
  cases s <;> cases t <;> simp [sgn, h, h.neg_left, h.neg_right, h.neg_left.neg_right]

theorem TStep.Ok.signed {P : G} : ∀ {s : TStep}, s.Ok P → s.OkSigned P
  | .dbl a, h => fun s => by
    cases s
    · simpa [sgn, TStep.Ok] using h
    · refine ⟨by simpa [sgn] using h.1, ?_⟩
      simp only [sgn, ite_true, neg_mul, one_mul, neg_smul]
      rw [← neg_add]; exact neg_ne_zero.2 h.2
  | .add _ _, h => AddOk.sgn_smul_both h
  | .sub _ _, h => AddOk.sgn_smul_both h

/-- STATUS: If a plan for a table passes the check with bound `B`, none of its steps is exceptional for a
point of order at least `B`, whichever signs the operands are held with.  All steps are covered at once,
as code needs it that multiplies the denominators of several sums together. -/
theorem TablePlan.steps_okSigned {t : TablePlan} {B : ℕ} (h : t.check B = true) {P : G} {n : ℕ}
    (hP : addOrderOf P = n) (hB : B ≤ n) : ∀ s ∈ t.steps, s.OkSigned P :=
  fun s hs => (TablePlan.steps_ok h hP hB s hs).signed

/-- STATUS: Along a chain of consecutive doublings of a point `P` of odd order `n > 3`, no point `Q = 2 ^ i P` has `6 Q`
or `8 Q` at infinity (the conditions of doubling in the slope plane and of reading `Q` and `3 Q` off its
states). -/
theorem run_six_eight {P : G} {n : ℕ} (hP : addOrderOf P = n) (hn : n % 2 = 1) (h3 : 3 < n) (i : ℕ) :
    (6 : ℤ) • (2 ^ i : ℤ) • P ≠ 0 ∧ (8 : ℤ) • (2 ^ i : ℤ) • P ≠ 0 := by
  have a : NzMod n 3 := nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)
  have b : NzMod n 1 := nzMod_of_abs_lt (by omega) (by rw [abs_lt]; constructor <;> omega)
  rw [smul_smul, smul_smul, ← nzMod_iff hP, ← nzMod_iff hP,
    show (6 : ℤ) * 2 ^ i = 2 ^ (i + 1) * 3 by ring, show (8 : ℤ) * 2 ^ i = 2 ^ (i + 3) * 1 by ring]
  exact ⟨a.two_pow_mul hn _, b.two_pow_mul hn _⟩

theorem checkSteps_closed {B : ℕ} {outs : List ℤ} {P : G} {n : ℕ} (hP : addOrderOf P = n)
    (hB : B ≤ n) (Q : G → Prop) (hdbl : ∀ A, Q A → A ≠ 0 → A + A ≠ 0 → Q (A + A))
    (hadd : ∀ A C, Q A → Q C → AddOk A C → Q (A + C))
    (hsub : ∀ A C, Q A → Q C → AddOk A C → Q (A - C)) :
    ∀ {ss : List TStep} {known : List ℤ}, checkSteps B outs known ss = true →
      (∀ a ∈ known, Q (a • P)) → ∀ a ∈ outs, Q (a • P)
  | [], known, h, hk => by
    simp only [checkSteps, List.all_eq_true, List.contains_iff_mem] at h
    exact fun a ha => hk a (h a ha)
  | s :: ss, known, h, hk => by
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hs⟩, hrest⟩ := h
    have hok := TStep.ok_of_small hP hB hs
    refine checkSteps_closed hP hB Q hdbl hadd hsub hrest fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · exact hk a ha
    · rw [List.mem_singleton.1 ha]
      cases s with
      | dbl a =>
        simp only [TStep.ready, List.contains_iff_mem] at hr
        rw [TStep.val, two_mul, add_smul]
        exact hdbl _ (hk a hr) hok.1 hok.2
      | add a b =>
        simp only [TStep.ready, Bool.and_eq_true, List.contains_iff_mem] at hr
        rw [TStep.val, add_smul]
        exact hadd _ _ (hk a hr.1) (hk b hr.2) hok
      | sub a b =>
        simp only [TStep.ready, Bool.and_eq_true, List.contains_iff_mem] at hr
        rw [TStep.val, sub_smul]
        exact hsub _ _ (hk a hr.1) (hk b hr.2) hok

/-- STATUS: A property of points that holds of the given multiples and is kept by non-exceptional
doublings, sums and differences holds of all the multiples that a checked plan is to make. -/
theorem TablePlan.closed {t : TablePlan} {B : ℕ} (h : t.check B = true) {P : G} {n : ℕ}
    (hP : addOrderOf P = n) (hB : B ≤ n) (Q : G → Prop)
    (hdbl : ∀ A, Q A → A ≠ 0 → A + A ≠ 0 → Q (A + A))
    (hadd : ∀ A C, Q A → Q C → AddOk A C → Q (A + C))
    (hsub : ∀ A C, Q A → Q C → AddOk A C → Q (A - C))
    (hin : ∀ a ∈ t.ins, Q (a • P)) : ∀ a ∈ t.outs, Q (a • P) :=
  checkSteps_closed hP hB Q hdbl hadd hsub h hin

section Run
variable {S : Type*} [Inhabited S] {Rep : S → G → Prop} {P : G}

theorem regOf_rep : ∀ {known : List ℤ} {regs : List S},
    List.Forall₂ (fun r a => Rep r (a • P)) regs known → ∀ {a : ℤ}, a ∈ known →
      Rep (regOf known regs a) (a • P)
  | _, _, .nil, _, ha => by simp at ha
  | _, _, .cons (b := b) h t, a, ha => by
    by_cases e : b = a
    · subst e; simpa [regOf] using h
    · have ha' := (List.mem_cons.1 ha).resolve_left (Ne.symm e)
      have := regOf_rep t ha'
      simpa [regOf, List.idxOf_cons, e, beq_eq_false_iff_ne.2 e] using this

theorem runSteps_rep {B n : ℕ} {outs : List ℤ} (hP : addOrderOf P = n) (hB : B ≤ n)
    {dbl : S → S} {add sub : S → S → S}
    (hdbl : ∀ r A, Rep r A → A ≠ 0 → A + A ≠ 0 → Rep (dbl r) (A + A))
    (hadd : ∀ r s A C, Rep r A → Rep s C → AddOk A C → Rep (add r s) (A + C))
    (hsub : ∀ r s A C, Rep r A → Rep s C → AddOk A C → Rep (sub r s) (A - C)) :
    ∀ {ss : List TStep} {known : List ℤ} {regs : List S}, checkSteps B outs known ss = true →
      List.Forall₂ (fun r a => Rep r (a • P)) regs known →
      ∀ a ∈ outs, Rep (regOf (runSteps dbl add sub known regs ss).1
        (runSteps dbl add sub known regs ss).2 a) (a • P)
  | [], known, regs, h, hk => by
    simp only [checkSteps, List.all_eq_true, List.contains_iff_mem] at h
    exact fun a ha => regOf_rep hk (h a ha)
  | s :: ss, known, regs, h, hk => by
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hs⟩, hrest⟩ := h
    have hok := TStep.ok_of_small hP hB hs
    rw [runSteps.eq_def]
    refine runSteps_rep hP hB hdbl hadd hsub hrest (List.rel_append hk (.cons ?_ .nil))
    cases s with
    | dbl a =>
      simp only [TStep.ready, List.contains_iff_mem] at hr
      rw [TStep.val, two_mul, add_smul]
      exact hdbl _ _ (regOf_rep hk hr) hok.1 hok.2
    | add a b =>
      simp only [TStep.ready, Bool.and_eq_true, List.contains_iff_mem] at hr
      rw [TStep.val, add_smul]
      exact hadd _ _ _ _ (regOf_rep hk hr.1) (regOf_rep hk hr.2) hok
    | sub a b =>
      simp only [TStep.ready, Bool.and_eq_true, List.contains_iff_mem] at hr
      rw [TStep.val, sub_smul]
      exact hsub _ _ _ _ (regOf_rep hk hr.1) (regOf_rep hk hr.2) hok

/-- STATUS: Run with routines that are right on non-exceptional operands, a checked plan fills the
table with representations of the wanted multiples, in order.  This models one step at a time with one fixed
representation; code that negates or shares denominators between steps rests on `steps_okSigned`. -/
theorem TablePlan.run_rep {t : TablePlan} {B n : ℕ} (h : t.check B = true)
    (hP : addOrderOf P = n) (hB : B ≤ n) {dbl : S → S} {add sub : S → S → S}
    (hdbl : ∀ r A, Rep r A → A ≠ 0 → A + A ≠ 0 → Rep (dbl r) (A + A))
    (hadd : ∀ r s A C, Rep r A → Rep s C → AddOk A C → Rep (add r s) (A + C))
    (hsub : ∀ r s A C, Rep r A → Rep s C → AddOk A C → Rep (sub r s) (A - C))
    {regs : List S} (hin : List.Forall₂ (fun r a => Rep r (a • P)) regs t.ins) :
    List.Forall₂ (fun r a => Rep r (a • P)) (t.run dbl add sub regs) t.outs := by
  rw [TablePlan.run, List.forall₂_map_left_iff, List.forall₂_same]
  exact runSteps_rep hP hB hdbl hadd hsub h hin

end Run

theorem oddMultiples_getD (c : ℤ) {m i : ℕ} (h : i < m) :
    (oddMultiples c m)[i]? = some (c * (2 * i + 1)) := by
  simp [oddMultiples, h]

end NistP
