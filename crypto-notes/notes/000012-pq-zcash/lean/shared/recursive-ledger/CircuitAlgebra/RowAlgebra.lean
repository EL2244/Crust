import CircuitAlgebra.InstructionSet
import BlakeMatrices.Field
/-! Algebra of linear combinations and rows. -/
set_option linter.unusedSimpArgs false
namespace RowChecker
open TowerField
instance : CharP FF 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero f2
theorem iF_kT (a) : iF (kT a) = oF (iK a) := by simp [iF, kT, iK_zero]
theorem iF_one : iF one = 1 := by rw [one, iF_kT, iK_one, map_one]
macro "tf" : tactic => `(tactic| (apply iF_inj; simp only [iF_add, iF_mul, iF_zero, iF_one]))
@[simp] theorem fadd_zero (a) : fadd a T.zero = a := by tf; ring
@[simp] theorem zero_fadd (a) : fadd T.zero a = a := by tf; ring
@[simp] theorem fmul_one (a) : fmul a one = a := by tf; ring
@[simp] theorem one_fmul (a) : fmul one a = a := by tf; ring
@[simp] theorem fmul_zero (a) : fmul a T.zero = T.zero := by tf; ring
@[simp] theorem zero_fmul (a) : fmul T.zero a = T.zero := by tf; ring
theorem fadd_self (a) : fadd a a = T.zero := by tf; exact CharTwo.add_self_eq_zero _
theorem fadd_eq (a b) : T.zero = fadd a b ↔ a = b := by
  rw [← iF_inj.eq_iff, ← iF_inj.eq_iff, iF_add, iF_zero, eq_comm, CharTwo.add_eq_zero]
theorem fadd_mv {a b c} (h : a = fadd b c) : fadd a c = b := by subst h; tf; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
theorem F_frob (a : FF) : a ^ 2 ^ 192 = a := by
  have : iterateFrobenius FF 2 192 = RingHom.id FF := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun k => ?_
      show iterateFrobenius FF 2 192 (oF k) = oF k
      rw [iterateFrobenius_def, ← map_pow, show 2 ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 by norm_num, pow_mul, pow_mul, K_frob, K_frob, K_frob]
    · show iterateFrobenius FF 2 192 yF = yF
      have h7 : yF ^ 7 = 1 := by linear_combination (yF ^ 4 + yF ^ 2 + yF + 1) * yF3 - (yF^5 + yF^4 + yF^3 + yF^2 + yF + 1) * f2
      rw [iterateFrobenius_def, show 2 ^ 192 = 7 * ((2 ^ 192 - 1) / 7) + 1 by norm_num, pow_succ, pow_mul, h7, one_pow, one_mul]
  rw [← iterateFrobenius_def, this]; rfl
theorem invGo_eq (n) : ∀ s r, iF (invGo n s r) * iF s ^ 2 = iF r * iF s ^ 2 ^ (n + 1) := by
  induction n with
  | zero => intro s r; simp [invGo]
  | succ n ih =>
    intro s r
    have := ih (fmul s s) (fmul r (fmul s s))
    simp only [iF_mul] at this
    by_cases h : iF s = 0
    · simp [h]
    · apply mul_right_cancel₀ (pow_ne_zero 2 h)
      rw [invGo, pow_succ' 2 (n+1), pow_mul]
      linear_combination (exp := 1) this + (iF r * iF s ^ 2) * (congrArg (· ^ 2 ^ (n+1)) (sq (iF s)).symm)
theorem div_eq {q a b} (h : fmul q b = a) (hb : b ≠ T.zero) : fmul a (finv b) = q := by
  have n : iF b ≠ 0 := fun e => hb ((iF_eq_zero b).1 e)
  have := invGo_eq 191 b one
  rw [F_frob, iF_one] at this
  subst h; tf; apply mul_right_cancel₀ n; unfold finv
  linear_combination (iF q) * this
theorem idem {a} (h : fmul a a = a) : a = T.zero ∨ a = one := by
  have := congrArg iF h; rw [iF_mul] at this
  rcases mul_eq_zero.1 (show iF a * (iF a - 1) = 0 by linear_combination this) with e | e
  · left; tf; exact e
  · right; tf; linear_combination e
variable (w : Nat → K)
theorem lcv_cons (e l) : lcv w (e :: l) = fadd (fmul e.2 (kT (w e.1))) (lcv w l) := rfl
@[simp] theorem lcv_nil : lcv w [] = T.zero := rfl
theorem lcv_append (a b) : lcv w (a ++ b) = fadd (lcv w a) (lcv w b) := by
  induction a with
  | nil => simp
  | cons e l ih => rw [List.cons_append, lcv_cons, lcv_cons, ih]; tf; ring
theorem lcv_var (c) : lcv w (var c) = kT (w c) := by simp [var, lcv_cons]
theorem lcv_scale (a l) : lcv w (scale a l) = fmul a (lcv w l) := by
  unfold scale; split
  · next h => simp [h]
  · induction l with
    | nil => simp
    | cons e l ih => rw [List.map_cons, lcv_cons, lcv_cons, ih]; tf; ring
theorem lcv_perm {a b} (h : a.Perm b) : lcv w a = lcv w b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [lcv_cons, lcv_cons, ih]
  | swap => simp only [lcv_cons]; tf; ring
  | trans _ _ a b => exact a.trans b
theorem lcv_merge (l) : ∀ e, lcv w (merge e l) = lcv w (e :: l) := by
  induction l with
  | nil => intro e; unfold merge; split <;> simp_all [lcv_cons]
  | cons f l ih =>
    intro e; unfold merge; split
    · next h => rw [ih]; simp only [lcv_cons, h]; tf; ring
    · split
      · next h => rw [ih, lcv_cons w e, h]; simp
      · rw [lcv_cons, ih, ← lcv_cons]
theorem lcv_norm (l) : lcv w (norm l) = lcv w l := by
  rw [← lcv_perm w (List.mergeSort_perm l fun a b => a.1 ≤ b.1)]; unfold norm; split
  · next h => rw [h]
  · next h => rw [h, lcv_merge]
def Row.Holds (r : Row) : Prop := dotv w r.ps = lcv w r.c
theorem holds_norm (r) : (normR r).Holds w ↔ r.Holds w := by
  have : ∀ ps : List (Lc × Lc), dotv w ((ps.map fun p => (norm p.1, norm p.2)).filter fun p => p.1 ≠ [] && p.2 ≠ []) = dotv w ps := by
    intro ps; induction ps with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.filter_cons, dotv, ← lcv_norm w p.1, ← lcv_norm w p.2]; split
      · rw [dotv, ih]
      · next h => rw [ih]; by_cases a : norm p.1 = [] <;> simp_all
  unfold Row.Holds normR; rw [this, lcv_norm]
theorem holds_eq (a b) : (eqR a b).Holds w ↔ lcv w a = lcv w b := by unfold Row.Holds eqR; rw [lcv_append]; exact fadd_eq _ _
theorem holds_mul (a b c) : (mulR a b c).Holds w ↔ fmul (lcv w a) (lcv w b) = lcv w c := by simp [Row.Holds, mulR, dotv]
theorem comps (l : Lc) : lcv w (l.map fun e => (e.1, kT e.2.c0)) = kT (lcv w l).c0 ∧ lcv w (l.map fun e => (e.1, kT e.2.c1)) = kT (lcv w l).c1 ∧
    lcv w (l.map fun e => (e.1, kT e.2.c2)) = kT (lcv w l).c2 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e l ih => simp only [List.map_cons, lcv_cons, ih]; simp [kT, fadd, fmul]
theorem table_holds {g : Glue} (h : g.Sat w) : ∀ r ∈ table g, r.Holds w := by
  intro r hr
  simp only [table, List.mem_toArray, List.mem_map] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  rw [holds_norm]
  simp only [rowsOf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (⟨r, m, rfl⟩ | ⟨r, m, rfl⟩) | ⟨l, m, e⟩
  · rfl
  · exact (holds_mul ..).2 (h.1 r m)
  · exact h.2.2 r m
  · have z := h.2.1 l m; have c := comps w l; rw [z] at c
    rcases e with rfl | rfl | rfl | rfl
    exacts [z.symm, c.1.symm, c.2.1.symm, c.2.2.symm]
end RowChecker
