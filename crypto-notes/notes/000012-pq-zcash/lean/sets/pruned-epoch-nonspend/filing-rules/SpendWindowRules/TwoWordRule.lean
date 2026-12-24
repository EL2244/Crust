import SpendWindowRules.OneWordRule
/-! The two-word rule. The position of a filing is the version's epoch. -/
set_option linter.unusedSectionVars false
namespace SpendWindowRules

/-- The two-word rule with epochs of E blocks and lag L. -/
def twoWord (E L : Nat) : Rule where
  idx h := h / E
  exp x := (x+2)*E - 1 - L
  hold x _ b := (x + b.toNat + 2)*E - 1 - L
  pos x _ := x
  born t := t / E
  need x := x - 1
  low k := k - 1
  high k := k + 1
  cl k := (k+2)*E - 1 - L
  req x := (List.range (x-1)).filter fun f => f % 2 == 1 || decide (f + 2 = x)

variable {E L : Nat}

/-- Theorem 1(v): every owed set was closed more than L blocks below the anchor. -/
theorem twoWord_lag (h : L < E) {a k : Nat} (hk : k ∈ (twoWord E L).req ((twoWord E L).idx a)) : (twoWord E L).cl k + L < a := by
  have l : k < a / E - 1 := by simp [twoWord] at hk; exact hk.1
  have := div_bounds (E := E) (by omega) a
  have : (k+2)*E ≤ a / E * E := Nat.mul_le_mul_right _ (by omega)
  simp only [twoWord, Nat.add_mul] at *; omega

/-- Theorem 1(v): a version lives for E - L to 2E - 1 - L blocks. -/
theorem twoWord_life (h : L < E) (a : Nat) : let x := (twoWord E L).exp ((twoWord E L).idx a)
    a + (E - L) ≤ x ∧ x ≤ a + (2*E - 1 - L) := by
  have := div_bounds (E := E) (by omega) a
  simp only [twoWord, Nat.add_mul]; omega

theorem twoWord_near (h : L < E) {a x : Nat} (l : a ≤ (x+2)*E - 1 - L) : a / E ≤ x + 1 :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by simp only [Nat.succ_eq_add_one, Nat.add_mul] at *; omega))

theorem twoWord_ok (h : L < E) : (twoWord E L).OK where
  born_le h _ _ := Nat.div_le_div_right h
  file := by
    intro x t k _ h1 h2
    simp only [twoWord] at *
    have : k = x ∨ k = x + 1 := by omega
    rcases this with rfl | rfl <;> simp
  shut := by
    intro x t k v l
    have := Nat.mul_le_mul_right E (show x + 2 ≤ k + 2 by simp only [twoWord] at l; omega)
    have := v.2
    simp only [twoWord] at *; omega
  win := by
    rintro x t x' t' ⟨⟨a, l, e⟩, _⟩ ⟨_, v⟩ lt n
    simp only [twoWord] at *
    have := twoWord_near h (a := a) (x := x') (by omega)
    have : x + 1 = x' ∨ x = x' ∨ x = x' + 1 := by omega
    rcases this with rfl | rfl | rfl
    · right; exact ⟨.inl rfl, v⟩
    · left; exact ⟨.inl rfl, v⟩
    · left; refine ⟨.inr rfl, ?_⟩; simp only [Bool.toNat_false, Nat.add_mul] at *; omega
  cl_lt k := by simp only [twoWord, Nat.add_mul]; omega
  cover := by
    intro x j l
    simp only [twoWord, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    by_cases c : j % 2 = 1 ∨ j + 2 = x
    · exact ⟨j, ⟨l, c⟩, by omega⟩
    · exact ⟨j+1, by omega⟩
  avail hk := by have := twoWord_lag h hk; omega

variable {W Rec : Type} [DecidableEq W] {mk : Nat → List W → Rec} {s : St W Rec}

/-- F_k holds all the words dated k. -/
theorem twoWord_file {st : List (Ent W)} {k : Nat} {g : W} : g ∈ file (twoWord E L) st k ↔ ∃ e ∈ st, e.v = g ∧ e.w = k := by
  simp only [file, List.mem_map, List.mem_filter, inFile, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun e => ⟨fun ⟨⟨m, ⟨a, b⟩, c⟩, d⟩ => ⟨m, d, a⟩, fun ⟨m, d, a⟩ => ⟨⟨m, ⟨a, ?_⟩, ?_⟩, d⟩⟩ <;>
    simp only [twoWord, Ent.w] at * <;> split at a <;> omega

/-- The machine is the page's rule: a version is accepted exactly within its life, with its first word outside F_e
and its second outside F_(e+1). -/
theorem twoWord_step (h : L < E) (a : Act W) : let e := a.h / E
    (step (twoWord E L) mk s (.act a)).isSome = true ↔ a.h < s.ht ∧ s.ht < (e+2)*E - L ∧
      a.g0 ∉ file (twoWord E L) s.store e ∧ a.g1 ∉ file (twoWord E L) s.store (e+1) := by
  intro e
  have w : ∀ y : Ent W, y.x + y.fwd.toNat = y.w := fun y => by unfold Ent.w; cases y.fwd <;> rfl
  have m' : E ≤ (e+2)*E := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [step_isSome, twoWord_file, twoWord_file]
  show _ ∧ s.ht ≤ (e+2)*E - 1 - L ∧ (∀ y ∈ s.store, s.ht ≤ (y.x + y.fwd.toNat + 2)*E - 1 - L → ¬ (y.w = e ∧ _) ∧ ¬ (y.w = e + 1 ∧ _)) ↔ _
  simp only [w]
  refine and_congr_right fun l => ⟨fun ⟨b, c⟩ => ⟨by omega, ?_, ?_⟩, fun ⟨b, c, d⟩ => ⟨by omega, fun y m _ => ?_⟩⟩
  · rintro ⟨y, m, p, q⟩; exact (c y m (by rw [q]; exact b)).1 ⟨q, p⟩
  · rintro ⟨y, m, p, q⟩; exact (c y m (by rw [q]; exact Nat.le_trans b (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) _))).2 ⟨q, p⟩
  · exact ⟨fun z => c ⟨y, m, z.2, z.1⟩, fun z => d ⟨y, m, z.2, z.1⟩⟩

end SpendWindowRules
