import NistP.Scalar.CombTest
import NistP.Scalar.CombMeasure
import NistP.Scalar.ExactSpec

/-!
# The exact test does not give up on a comb
-/
namespace NistP.Sched

/-- The form reads the bits of `P` at most once each, with coefficients `± u 2 ^ t`, no other bit but those
of `sp`, and its coefficients have a size of at most `W`. -/
structure Form.Has (u sp : ℕ) (f : Form) (r : ℕ × ℕ) : Prop where
  mult : ∀ v, sp.testBit v = false → total (Group.mult u v) f.groups ≤ if r.1.testBit v then 1 else 0
  span : Groups.span f.groups ≤ r.2

variable {u sp n b : ℕ} {R : Range}

theorem Form.has_zero : Form.zero.Has u sp (0, 0) := ⟨fun _ _ => by simp [Form.zero, total], le_rfl⟩

theorem Form.Has.addMul (hu : u % 2 = 1) {f g : Form} {r s : ℕ × ℕ} (hf : f.Has u sp r) (hg : g.Has u sp s)
    {a : ℤ} (ha : isPow2 a.natAbs = true) (hd : r.1 &&& s.1 = 0) :
    (f.addMul a g).Has u sp (r.1 ||| s.1, a.natAbs * r.2 + s.2) := by
  constructor
  · intro v hv
    have h1 := (measure_mult hu v).total_addMul (mult_mul (by omega) v ha) f.groups g.groups
    have h2 := hf.mult v hv
    have h3 := hg.mult v hv
    have h4 := and_eq_zero_iff.1 hd v
    simp only [Form.addMul, Nat.testBit_or]
    revert h2 h3 h4
    cases r.1.testBit v <;> cases s.1.testBit v <;> simp <;> omega
  · have h1 := measure_size.total_addMul (size_mul a) f.groups g.groups
    have h2 := Nat.mul_le_mul_left a.natAbs hf.span
    have h3 := hg.span
    simp only [Form.addMul, span_eq_total] at *
    omega

theorem Sel.form_groups (R : Range) (c : ℤ) (s : Sel) :
    (s.mask R.fix = 0 ∧ (s.form R c).groups = []) ∨
    ∃ p d, p < R.fix ∧ s.mask R.fix = 2 ^ p ∧ d.natAbs = 2 * c.natAbs ∧ (s.form R c).groups = [⟨d, p, 1⟩] := by
  cases s with
  | bit p =>
    by_cases h : p < R.fix
    · exact .inr ⟨p, 2 * c, h, by simp [Sel.mask, h, Nat.one_shiftLeft], by simp [Int.natAbs_mul],
        by simp [Sel.form, h]⟩
    · exact .inl ⟨by simp [Sel.mask, h], by simp [Sel.form, h]⟩
  | nbit p =>
    by_cases h : p < R.fix
    · exact .inr ⟨p, -2 * c, h, by simp [Sel.mask, h, Nat.one_shiftLeft], by simp [Int.natAbs_mul],
        by simp [Sel.form, h]⟩
    · exact .inl ⟨by simp [Sel.mask, h], by simp [Sel.form, h]⟩
  | one => exact .inl ⟨rfl, rfl⟩
  | zero => exact .inl ⟨rfl, rfl⟩

theorem teethShape_has (hu : u % 2 = 1) {cs : List ℤ} {ss : List Sel} {r : ℕ × ℕ}
    (h : teethShape u R.fix sp cs ss = some r) : (teethForm R cs ss).Has u sp r := by
  induction cs generalizing ss r with
  | nil => cases h; exact Form.has_zero
  | cons c cs ih =>
    cases ss with
    | nil => cases h; exact Form.has_zero
    | cons s ss =>
      simp only [teethShape, cond_eq_ite] at h
      split at h
      · cases h
      rename_i P W e
      have one : isPow2 (1 : ℤ).natAbs = true := rfl
      have key : ∀ {r : ℕ × ℕ}, (s.form R c).Has u sp r → r.1 &&& P = 0 →
          (teethForm R (c :: cs) (s :: ss)).Has u sp (r.1 ||| P, r.2 + W) := fun h1 h2 => by
        simpa [teethForm] using h1.addMul hu (ih e) one h2
      rcases s.form_groups R c with ⟨h1, h2⟩ | ⟨p, d, -, h1, h2, h3⟩
      · simp only [h1, Nat.beq_refl, if_true] at h
        cases h
        simpa using key (r := (0, 0)) ⟨fun _ _ => by simp [h2, total], by simp [h2, Groups.span]⟩ (by simp)
      have span : Groups.span (s.form R c).groups ≤ 2 * c.natAbs := by simp [h3, Groups.span, h2]
      simp only [h1, Nat.beq_eq, Bool.not_eq_true', Bool.and_eq_true] at h
      rw [if_neg (by positivity)] at h
      split at h
      · rename_i hs
        cases h
        have hp : sp.testBit p = true := by
          by_contra hp
          rw [Nat.two_pow_and, Bool.eq_false_iff.2 hp] at hs
          simp at hs
        simpa using key (r := (0, 2 * c.natAbs)) ⟨fun v hv => by
          have : p ≠ v := by rintro rfl; simp [hp] at hv
          simp [h3, total, Group.mult, Nat.one_shiftLeft, this], span⟩ (by simp)
      split at h
      swap
      · cases h
      rename_i hc
      cases h
      have hd : Group.dyadic u ⟨d, p, 1⟩ = true := by
        rw [← hc.2]; simp [Group.dyadic, h2, Int.natAbs_mul]
      exact key (r := (2 ^ p, 2 * c.natAbs))
        ⟨fun v _ => by simp [h3, total, Group.mult, Nat.one_shiftLeft, hd], span⟩ hc.1

theorem shapeAt_cons (env : List (ℕ × ℕ)) (len i : ℕ) (e : ℕ × ℕ) :
    shapeAt (e :: env) (len + 1) i = if i = len then e else shapeAt env len i := by
  unfold shapeAt
  by_cases h : i = len
  · simp [h]
  by_cases h' : i < len
  · have e : len - i = (len - 1 - i) + 1 := by omega
    simp [h, h', Nat.lt_succ_of_lt h', e]
  · have : ¬ i < len + 1 := by omega
    simp [h, h', this]

/-- The forms of the registers have the listed shapes. -/
def Shaped (u sp : ℕ) (env : List (Form × Bool)) (sh : List (ℕ × ℕ)) (len : ℕ) : Prop :=
  ∀ i, (reg env len i).1.Has u sp (shapeAt sh len i)

variable {env : List (Form × Bool)} {sh : List (ℕ × ℕ)} {len : ℕ}

theorem Shaped.lin (hu : u % 2 = 1) (h : Shaped u sp env sh len) {l : Lin} {r : ℕ × ℕ}
    (e : l.shape sh len = some r) : (l.form env len).Has u sp r := by
  induction l generalizing r with
  | nil => cases e; exact Form.has_zero
  | cons t l ih =>
    obtain ⟨c, i⟩ := t
    simp only [Lin.shape, cond_eq_ite, Bool.and_eq_true, Nat.beq_eq] at e
    split at e
    · cases e
    split at e
    · rename_i e' hc
      cases e
      exact (h i).addMul hu (ih e') hc.1 hc.2
    · cases e

theorem Shaped.step (hu : u % 2 = 1) (h : Shaped u sp env sh len) {tables : List Table} {s : Step}
    {r : ℕ × ℕ} (e : s.shape u R.fix sp tables sh len = some r) :
    ∃ f, s.form R tables env len = some f ∧ f.Has u sp r := by
  cases s with
  | look tab top low =>
    simp only [Step.shape] at e
    split at e
    · exact ⟨_, if_pos ‹_›, teethShape_has hu e⟩
    · cases e
  | _ => exact ⟨_, rfl, h.lin hu e⟩

theorem allForms_shapes {α : Type} (hu : u % 2 = 1) {tables : List Table} (fail : α)
    (k : List (Form × Bool) → ℕ → List (List Form) → α) {ss : List Step} {acc : List (List Form)}
    (h : Shaped u sp env sh len) (e : (shapes n u R.fix sp b tables ss sh len).isSome = true)
    (ha : ∀ f ∈ acc.flatten, ∃ r, f.Has u sp r ∧ small n u b r.2 = true) :
    ∃ env' len' acc', allForms R tables fail k ss env len acc = k env' len' acc' ∧
      (∃ sh', Shaped u sp env' sh' len') ∧
      ∀ f ∈ acc'.flatten, ∃ r, f.Has u sp r ∧ small n u b r.2 = true := by
  induction ss generalizing env sh len acc with
  | nil => exact ⟨env, len, acc, rfl, ⟨sh, h⟩, ha⟩
  | cons s ss ih =>
    simp only [shapes] at e
    split at e
    · cases e
    rename_i P W e'
    simp only [forceNat_eq, test_eq] at e
    split at e
    swap
    · cases e
    rename_i hs
    obtain ⟨f, e₁, hf⟩ := h.step hu e'
    simp only [allForms, e₁, Form.force_eq, forceNat_eq]
    refine ih (fun i => ?_) e ?_
    · rw [reg_cons, shapeAt_cons]
      split
      · exact hf
      · exact h i
    · simp only [Step.small, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true,
        Bool.or_eq_true] at hs
      rw [List.flatten_cons, List.forall_mem_append]
      refine ⟨?_, ha⟩
      simp only [Step.relations, List.forall_mem_append, List.forall_mem_map, List.mem_filter]
      refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨r, h1, h2⟩ := hs.1 l hl.1
        exact ⟨r, h.lin hu h1, h2⟩
      · cases hz : s.mayVanish
        · simpa using ⟨_, _, hf, hs.2.resolve_left (by simp [hz])⟩
        · simp

theorem testBit_exempt {l : List ℕ} {v : ℕ} :
    ((l.map (1 <<< ·)).foldr (· ||| ·) 0).testBit v = true ↔ v ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, eq_comm]

theorem solveAll_ne {cap : ℕ} {fs : List Form} (acc : List ℕ)
    (h : ∀ f ∈ fs, ∃ l, f.solve R n u cap = some l) :
    ∃ E, solveAll R n u cap fs acc = .exact E ∨ solveAll R n u cap fs acc = .many E := by
  induction fs generalizing acc with
  | nil => exact ⟨acc, .inl rfl⟩
  | cons f fs ih =>
    obtain ⟨⟨l, hl⟩, h⟩ := List.forall_mem_cons.1 h
    rw [solveAll]
    split
    · simp_all
    · exact ih _ h
    · rw [test_eq]
      split
      · exact ⟨_, .inr rfl⟩
      · exact ih _ h

/-- For a comb the test runs through all steps, and settles every relation. -/
theorem Schedule.isComb_spec {S : Schedule} {exempt : List ℕ} (h : S.isComb n u R.fix exempt = true)
    (hn : 0 < n) (cap : ℕ) {α : Type} (fail : α) (k : List (Form × Bool) → ℕ → List (List Form) → α) :
    ∃ env len acc, allForms R S.tables fail k S.steps [] 0 [] = k env len acc ∧
      ∃ E, solveAll R n u cap acc.flatten [] = .exact E ∨ solveAll R n u cap acc.flatten [] = .many E := by
  simp only [Schedule.isComb, Bool.and_eq_true, Nat.beq_eq, forceNat_eq] at h
  obtain ⟨⟨hu, hc⟩, h⟩ := h
  obtain ⟨env, len, acc, e, -, h1⟩ := allForms_shapes (R := R) (env := []) (acc := []) hu fail k
    (fun i => by simpa [reg, shapeAt] using Form.has_zero) h (by simp)
  refine ⟨env, len, acc, e, solveAll_ne _ fun f hf => ?_⟩
  obtain ⟨r, h2, h3⟩ := h1 f hf
  simp only [small, Bool.and_eq_true, Nat.ble_eq] at h3
  have hb : 2 ^ exempt.toFinset.card ≤ 2 ^ exempt.length :=
    Nat.pow_le_pow_right (by norm_num) (List.toFinset_card_le _)
  refine Form.solve_isSome hn (by omega) hc (s := exempt.toFinset) (fun v hv => ?_)
    (le_trans (Nat.mul_le_mul hb (Nat.succ_le_succ (Nat.div_le_div_right h2.span))) h3.1)
    (le_trans (Nat.mul_le_mul hb (Nat.succ_le_succ (Nat.div_le_div_right h2.span))) h3.2)
  by_contra hv'
  have := h2.mult v (by rw [← Bool.not_eq_true, testBit_exempt]; simpa using hv')
  rw [special_of_mult (le_trans this (by split <;> omega))] at hv
  cases hv

/-- STATUS: On a schedule that is a comb of small weight, but for a few listed bits, the exact test never
answers that a relation is outside its limits. -/
theorem Schedule.decide_ne_outside {S : Schedule} {exempt : List ℕ} {goal : Goal} {cap : ℕ}
    (h : S.isComb n u R.fix exempt = true) : S.decide n u R goal cap ≠ .outside := by
  simp only [Schedule.decide, forceNat_eq, cond_eq_ite, Bool.and_eq_true, Nat.blt_eq]
  split
  swap
  · simp
  rename_i hc
  obtain ⟨env, len, acc, e, E, hE⟩ := S.isComb_spec h hc.1.2 cap _ _
  rw [e]
  split
  · rcases hE with hE | hE <;> simp [hE]
  · simp

/-- STATUS: The same for the test on scalars. -/
theorem Schedule.exceptions_ne_outside {S : Schedule} {r : Recoding} {D k₀ cap : ℕ} {exempt : List ℕ}
    (h : S.isCombFor n r D k₀ exempt = true) : S.exceptions n r D k₀ cap ≠ .outside := by
  have all : ∀ (l : List Range) acc, (∀ R ∈ l, S.isComb n (D / Nat.gcd D (2 ^ 64)) R.fix exempt = true) →
      decideAll S n (D / Nat.gcd D (2 ^ 64)) (r.goal D) cap l acc ≠ .outside := by
    intro l
    induction l with
    | nil => simp [decideAll]
    | cons R l ih =>
      intro acc h
      rw [decideAll]
      split
      · exact ih _ fun R hR => h R (List.mem_cons_of_mem _ hR)
      · simp
      · split
        · simp
        · exact Schedule.decide_ne_outside (h R List.mem_cons_self)
  have := all _ [] (List.all_eq_true.1 h)
  simp only [Schedule.exceptions, cond_eq_ite]
  split
  · split <;> simp_all
  · simp

end NistP.Sched
