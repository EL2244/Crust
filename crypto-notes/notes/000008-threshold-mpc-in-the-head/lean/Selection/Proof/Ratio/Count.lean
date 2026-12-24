import Selection.Proof.Ratio.Mass
/-! Values that recur among independent samples. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {α β : Type}

/-! ## Binomial coefficients -/

attribute [simp] choose.eq_1 choose.eq_2

@[simp] theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose.eq_3, ih, choose.eq_1]; omega

theorem succ_mul_choose (n k : Nat) : choose (n + 1) (k + 1) * (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose.eq_3]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [choose.eq_3 (n + 1) (k + 1)]
      have h3 := choose.eq_3 n k
      grind

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem chooseBound : ChooseBound := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [factorial]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [factorial]
    | succ k =>
      have e : choose (n + 1) (k + 1) * factorial (k + 1) = (n + 1) * (choose n k * factorial k) := by
        rw [factorial, ← Nat.mul_assoc, succ_mul_choose, Nat.mul_assoc]
      rw [e]
      refine ⟨?_, fun h => ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm _ (n + 1)]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (ih k).1 (Nat.pow_le_pow_left (by omega) _))
      · rw [Nat.add_sub_add_right, Nat.mul_assoc, (ih k).2 (by omega), factorial]

theorem choose_le (n k : Nat) : (choose n k : Rat) ≤ (n : Rat) ^ k / factorial k := by
  have h : ((choose n k * factorial k : Nat) : Rat) ≤ ((n ^ k : Nat) : Rat) := Rat.natCast_le_natCast.2 (chooseBound n k).1
  have hf : (0 : Rat) < factorial k := Rat.natCast_pos.2 (factorial_pos k)
  rw [Rat.natCast_mul, Rat.natCast_pow] at h
  have := div_le_div_right' (Rat.le_of_lt hf) h
  rwa [Rat.mul_div_cancel (Rat.ne_of_gt hf)] at this

theorem choose_two_le (q : Nat) : (choose q 2 : Rat) ≤ (q : Rat) ^ 2 / 2 := choose_le q 2

/-! ## Events -/

theorem pr_nonneg (p : P0 α) (P : α → Prop) : 0 ≤ pr p P := expect_nonneg _ fun _ => ind_nonneg _
theorem pr_le_one (p : P0 α) (P : α → Prop) : pr p P ≤ 1 := expect_le _ fun _ => ind_le_one _
theorem pr_mono_on {p : P0 α} {P Q : α → Prop} (h : All (fun x => P x → Q x) p) : pr p P ≤ pr p Q :=
  expect_mono_on h fun _ h => ind_mono h
theorem pr_mono (p : P0 α) {P Q : α → Prop} (h : ∀ x, P x → Q x) : pr p P ≤ pr p Q := pr_mono_on (all_of_forall h p)
theorem pr_or_le (p : P0 α) (P Q : α → Prop) : pr p (fun x => P x ∨ Q x) ≤ pr p P + pr p Q := by
  rw [pr_eq, pr_eq, pr_eq, ← expect_add]
  exact expect_mono _ fun _ => ind_or_le ..
theorem pr_bind (p : P0 α) (k : α → P0 β) (P : β → Prop) : pr (p.bind k) P = p.expect fun x => pr (k x) P :=
  expect_bind ..
theorem pr_exists_le (p : P0 α) (l : List β) (P : β → α → Prop) :
    pr p (fun x => ∃ b ∈ l, P b x) ≤ lsum l fun b => pr p (P b) := by
  simp only [pr_eq, ← expect_lsum]
  exact expect_mono _ fun x => ind_exists_le l (P · x)

theorem expect_vec_succ (p : P0 α) (q : Nat) (g : List α → Rat) :
    (vec p (q + 1)).expect (fun v => g v.toList) =
      (vec p q).expect fun v => p.expect fun a => g (v.toList ++ [a]) := by
  simp only [vec, expect_bind, expect_pure, Vector.toList_push]

theorem expect_vec_lsum (p : P0 α) (q : Nat) (g : α → Rat) :
    (vec p q).expect (fun v => lsum v.toList g) = q * p.expect g := by
  induction q with
  | zero => simp [vec]
  | succ q ih =>
    rw [expect_vec_succ p q (lsum · g)]
    simp only [lsum_append, expect_add, expect_const, ih, lsum_cons, lsum_nil, Rat.add_zero, Rat.natCast_add]
    grind

/-! ## Samples with labels -/

theorem pr_countP {p : P0 α} {P : α → Bool} {δ : Rat} (hδ : pr p (P · = true) ≤ δ) (q ν : Nat) :
    pr (vec p q) (fun xs => ν ≤ xs.toList.countP P) ≤ choose q ν * δ ^ ν := by
  induction q generalizing ν with
  | zero =>
    cases ν with
    | zero => simpa using pr_le_one ..
    | succ ν => simp [vec, pr_eq, ind_false]
  | succ q ih =>
    cases ν with
    | zero => simpa using pr_le_one ..
    | succ ν =>
      have h0 : 0 ≤ δ := Rat.le_trans (pr_nonneg ..) hδ
      rw [pr_eq, expect_vec_succ p q fun l => ind (ν + 1 ≤ l.countP P)]
      calc _ ≤ (vec p q).expect fun v => ind (ν + 1 ≤ v.toList.countP P) + ind (ν ≤ v.toList.countP P) * δ := by
            refine expect_mono _ fun v => ?_
            refine Rat.le_trans (expect_mono p (g := fun a => ind (ν + 1 ≤ v.toList.countP P) +
              ind (ν ≤ v.toList.countP P) * ind (P a = true)) fun a => ?_) ?_
            · rw [← ind_and]
              refine Rat.le_trans (ind_mono fun h => ?_) (ind_or_le ..)
              rw [List.countP_append, List.countP_singleton] at h
              grind
            · rw [expect_add, expect_const, expect_mul_left]
              exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left hδ (ind_nonneg _))
        _ ≤ _ := by
          rw [expect_add, expect_mul_right]
          have h1 := ih (ν + 1)
          have h2 := Rat.mul_le_mul_of_nonneg_right (ih ν) h0
          rw [pr_eq] at h1 h2
          rw [choose.eq_3, Rat.natCast_add, Rat.pow_succ] at *
          grind

theorem sharedLabels_all {L : Type} [DecidableEq L] {p : P0 α} {labels : α → List L} {m : Nat} {δ : Rat}
    (h0 : 0 ≤ δ) (hm : All (fun x => (labels x).length ≤ m) p) (hδ : ∀ a, pr p (a ∈ labels ·) ≤ δ) (q ν : Nat) :
    pr (vec p q) (fun xs => ∃ a, ν < xs.toList.countP (a ∈ labels ·)) ≤ m * choose q (ν + 1) * δ ^ ν := by
  induction q with
  | zero => simp [vec, pr_eq, ind_false]
  | succ q ih =>
    rw [pr_eq, expect_vec_succ p q fun l => ind (∃ a, ν < l.countP (a ∈ labels ·)), expect_comm]
    refine expect_le_on hm fun x hx => ?_
    have hB : 0 ≤ (choose q ν : Rat) * δ ^ ν := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg h0)
    calc _ ≤ pr (vec p q) fun v => (∃ a, ν < v.toList.countP (a ∈ labels ·)) ∨
              ∃ a ∈ labels x, ν ≤ v.toList.countP (a ∈ labels ·) := by
          refine expect_mono _ fun v => ind_mono fun ⟨a, h⟩ => ?_
          rw [List.countP_append, List.countP_singleton] at h
          by_cases ha : a ∈ labels x
          · exact .inr ⟨a, ha, by grind⟩
          · exact .inl ⟨a, by simpa [ha] using h⟩
      _ ≤ _ := pr_or_le ..
      _ ≤ m * choose q (ν + 1) * δ ^ ν + m * (choose q ν * δ ^ ν) := by
          have h1 := pr_exists_le (vec p q) (labels x) fun a v => ν ≤ v.toList.countP (a ∈ labels ·)
          have h2 := lsum_le_length_mul (l := labels x) fun a _ =>
            pr_countP (p := p) (P := (a ∈ labels ·)) (by simpa using hδ a) q ν
          have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hx) hB
          grind
      _ = _ := by rw [choose.eq_3, Rat.natCast_add]; grind

theorem sharedLabels : SharedLabels := fun _ _ _ _ _ _ _ h0 hm hδ =>
  sharedLabels_all h0 (all_iff_mass.2 hm) hδ

theorem pow_div (n ν : Nat) : ((1 : Rat) / 2 ^ n) ^ ν = 1 / 2 ^ (n * ν) := by
  induction ν with
  | zero => simp; decide +kernel
  | succ ν ih => rw [Rat.pow_succ, ih, Nat.mul_succ, Lean.Grind.Semiring.pow_add]; simp [Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm]

theorem inv_two_pow_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := mass_bits n 0 ▸ mass_nonneg ..

theorem repeatedBlocks : RepeatedBlocks := fun n M ν => by
  have := sharedLabels_all (p := bits n) (labels := fun x => [x]) (m := 1) (inv_two_pow_nonneg n)
    (all_of_forall (fun _ => Nat.le_refl _) _)
    (fun a => by simp only [List.mem_singleton, eq_comm (a := a)]; exact mass_bits n a ▸ Rat.le_refl) M ν
  rw [pow_div] at this
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.div_def, Rat.one_mul] at this
  refine Rat.le_trans (pr_mono _ fun v ⟨a, h⟩ => ⟨a, ?_⟩) this
  rw [List.count_eq_countP] at h
  refine Nat.lt_of_lt_of_eq h (List.countP_congr fun x _ => ?_)
  simp [eq_comm (a := a)]

theorem countingTight : CountingTight := fun n => by
  have hm (a : BitVec n) : (bits n : P0 _).expect (fun x => ind (x = a)) = 1 / 2 ^ n := mass_bits n a
  constructor
  · have (x y : BitVec n) : ind (∃ a, 1 < [x, y].count a) = ind (y = x) := ind_congr
      ⟨fun ⟨a, h⟩ => by simp only [List.count_cons, List.count_nil] at h; grind, fun h => ⟨x, by simp [h]⟩⟩
    simp only [pr_eq, vec, expect_bind, expect_pure, Vector.toList_push, Vector.toList_empty, List.nil_append,
      List.cons_append, this, hm, expect_const]
  · have (x y z : BitVec n) : ind (∃ a, 2 < [x, y, z].countP (a ∈ [·])) = ind (y = x) * ind (z = x) := by
      rw [← ind_and]
      exact ind_congr ⟨fun ⟨a, h⟩ => by simp only [List.countP_cons, List.countP_nil] at h; grind,
        fun h => ⟨x, by simp [h.1, h.2]⟩⟩
    simp only [pr_eq, vec, expect_bind, expect_pure, Vector.toList_push, Vector.toList_empty, List.nil_append,
      List.cons_append, this, expect_mul_left, expect_mul_right, hm, expect_const]
    grind

/-! ## Pairs -/

theorem pr_vec_exists (p : P0 α) (G : α → Prop) (q : Nat) :
    pr (vec p q) (fun xs => ∃ x ∈ xs.toList, G x) ≤ q * pr p G := by
  rw [pr_eq, pr_eq, ← expect_vec_lsum]
  exact expect_mono _ fun v => ind_exists_le ..

theorem pr_vec_pair {p : P0 α} {F : α → α → Prop} {b : Rat}
    (h : p.expect (fun x => p.expect fun y => ind (F x y)) ≤ b) (q : Nat) :
    pr (vec p q) (fun xs => ¬ xs.toList.Pairwise fun x y => ¬ F x y) ≤ choose q 2 * b := by
  induction q with
  | zero => simp [vec, pr_eq, ind_false]
  | succ q ih =>
    rw [pr_eq, expect_vec_succ p q fun l => ind (¬ l.Pairwise fun x y => ¬ F x y)]
    calc _ ≤ (vec p q).expect fun v => ind (¬ v.toList.Pairwise fun x y => ¬ F x y) +
              lsum v.toList fun x => p.expect fun y => ind (F x y) := by
          refine expect_mono _ fun v => ?_
          rw [← expect_lsum p v.toList fun y x => ind (F x y), ← expect_const p (ind _), ← expect_add]
          refine expect_mono _ fun y => ?_
          refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (ind_exists_le v.toList (F · y)))
          refine Rat.le_trans (ind_mono fun h => ?_) (ind_or_le ..)
          simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton] at h
          grind
      _ ≤ _ := by
        rw [expect_add, expect_vec_lsum, choose.eq_3, choose_one, Rat.natCast_add]
        have := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := q))
        rw [pr_eq] at ih
        grind

theorem pow_le_pow {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih h0)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans h0 h)))

end Selection.Ratio
