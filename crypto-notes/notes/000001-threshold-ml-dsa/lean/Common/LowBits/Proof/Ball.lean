import Common.LowBits.Proof.SignsPlan
import Common.LowBits.Proof.Chance
import Common.Regularity.Proof.CellsBall
/-! # The signs of a challenge are independent, and a challenge is seldom zero

The places of the nonzero coefficients depend on the bytes from the ninth on. Each placed coefficient takes its sign from a
bit of its own among the first eight bytes. -/
noncomputable section
namespace Common.LowBits
open Classical Finset Function Regularity
open scoped BigOperators

/-- The sign that step `i` places. -/
def sgn (o : Out) (i : ℕ) : ℤ := if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1
/-- The loop of SampleInBall with the number of the step in place of each sign. -/
def markStep : (ℕ → Option ℕ) × ℕ → Fin 256 → (ℕ → Option ℕ) × ℕ := fun s j =>
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j (some s.2), s.2 + 1) else s
def marks (o : Out) : (ℕ → Option ℕ) × ℕ := ((List.ofFn o).drop 8).foldl markStep (fun _ => none, 207)

theorem fold_marks (o : Out) (l : List (Fin 256)) (s : (ℕ → Option ℕ) × ℕ) :
    l.foldl (ballStep o) (fun k => (s.1 k).elim 0 (sgn o), s.2) =
      (fun k => ((l.foldl markStep s).1 k).elim 0 (sgn o), (l.foldl markStep s).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    simp only [ballStep, markStep]
    by_cases h1 : s.2 < 256 ∧ j.val ≤ s.2
    · rw [if_pos h1, if_pos h1]
      refine Prod.ext (funext fun k => ?_) rfl
      simp only [update_apply, apply_ite (fun x : Option ℕ => x.elim 0 (sgn o))]
      rfl
    · rw [if_neg h1, if_neg h1]
theorem ball_marks (o : Out) (k : Fin 256) : sampleInBall o k = ((marks o).1 k).elim 0 (sgn o) := by
  rw [sampleInBall_eq]
  unfold ball marks
  generalize (List.ofFn o).drop 8 = l
  exact congrFun (congrArg Prod.fst (fold_marks o l (fun _ => none, 207))) k

/-- Marks are numbers of earlier steps, each at one place below the count. -/
def MarkInv (s : (ℕ → Option ℕ) × ℕ) : Prop :=
  207 ≤ s.2 ∧ s.2 ≤ 256 ∧ (∀ k i, s.1 k = some i → k < s.2 ∧ 207 ≤ i ∧ i < s.2) ∧
    ∀ k k' i, s.1 k = some i → s.1 k' = some i → k = k'
theorem marks_inv (o : Out) : MarkInv (marks o) := by
  refine foldl_inv MarkInv markStep (fun s j hs => ?_) _ _ ⟨le_rfl, by simp, by simp, by simp⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold markStep
  split_ifs with h
  · refine ⟨by simp only; omega, by simp only; omega, fun k i => ?_, fun k k' i => ?_⟩
    · simp only [update_apply]
      split_ifs with a b
      · rintro ⟨⟩; omega
      · intro e; have := h3 _ _ e; omega
      · intro e; have := h3 _ _ e; omega
    · simp only [update_apply]
      intro e e'
      split_ifs at e e' with a a' b b' c c' d d' <;> first
        | omega
        | (cases e; have := h3 _ _ e'; omega)
        | (cases e'; have := h3 _ _ e; omega)
        | (have := h4 _ _ _ e e'; omega)
  · exact ⟨h1, h2, h3, h4⟩

/-- Flips the bit that gives the sign of step `i`. -/
def flip (i : ℕ) (o : Out) : Out :=
  update o (.ofNat _ ((i - 207) / 8)) (.ofNat _ ((o (.ofNat _ ((i - 207) / 8))).val ^^^ 2 ^ ((i - 207) % 8)))
theorem xor_val (b : Fin 256) {r : ℕ} (hr : r < 8) : (Fin.ofNat 256 (b.val ^^^ 2 ^ r)).val = b.val ^^^ 2 ^ r :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) b.2 (Nat.pow_lt_pow_right (by norm_num) hr))
theorem flip_flip (i : ℕ) (o : Out) : flip i (flip i o) = o := by
  have hr : (i - 207) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold flip
  rw [update_idem, update_self, xor_val _ hr, Nat.xor_xor_cancel_right, Fin.ofNat_val_eq_self, update_eq_self]
theorem marks_flip {i : ℕ} (hi : i < 256) (o : Out) : marks (flip i o) = marks o := by
  unfold marks
  congr 1
  refine List.ext_getElem (by rw [List.length_drop, List.length_drop, List.length_ofFn, List.length_ofFn])
    fun n h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  refine update_of_ne (fun e => ?_) _ _
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  omega
theorem sgn_flip {i j : ℕ} (i0 : 207 ≤ i) (i1 : i < 256) (j0 : 207 ≤ j) (j1 : j < 256) (o : Out) :
    sgn (flip i o) j = if j = i then -sgn o j else sgn o j := by
  have hr : (i - 207) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold sgn flip
  by_cases c : (j - 207) / 8 = (i - 207) / 8
  · rw [c, update_self, xor_val _ hr, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases e : j = i
    · subst e
      cases (o (Fin.ofNat 256 ((j - 207) / 8))).val.testBit ((j - 207) % 8) <;> simp
    · rw [if_neg e, decide_eq_false (by omega), Bool.xor_false]
  · rw [update_of_ne, if_neg (show ¬ j = i from fun e => c (by rw [e]))]
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this
    omega

/-- Two coefficients of a challenge are uncorrelated. -/
theorem cross {a b : Fin 256} (ne : a ≠ b) : ∑ o : Out, sampleInBall o a * sampleInBall o b = 0 := by
  let φ : Out → Out := fun o => ((marks o).1 a).elim o (flip · o)
  have same (o : Out) : marks (φ o) = marks o := by
    obtain ⟨-, h2, h3, -⟩ := marks_inv o
    simp only [φ]
    cases e : (marks o).1 a with
    | none => rfl
    | some i => exact marks_flip (by have := h3 _ _ e; omega) o
  have inv : Involutive φ := fun o => by
    show ((marks (φ o)).1 a).elim (φ o) (flip · (φ o)) = o
    rw [same]
    simp only [φ]
    cases (marks o).1 a with
    | none => rfl
    | some i => exact flip_flip i o
  have odd (o : Out) : sampleInBall (φ o) a * sampleInBall (φ o) b = -(sampleInBall o a * sampleInBall o b) := by
    obtain ⟨-, h2, h3, h4⟩ := marks_inv o
    simp only [ball_marks, same]
    simp only [φ]
    cases e : (marks o).1 a with
    | none => simp
    | some i =>
      have hi := h3 _ _ e
      cases e' : (marks o).1 b with
      | none => simp
      | some j =>
        have hj := h3 _ _ e'
        have : j ≠ i := fun x => ne (Fin.ext (h4 _ _ _ e (x ▸ e')))
        simp only [Option.elim]
        rw [sgn_flip hi.2.1 (by omega) hi.2.1 (by omega), sgn_flip hi.2.1 (by omega) hj.2.1 (by omega), if_pos rfl,
          if_neg this, neg_mul]
  have := Equiv.sum_comp inv.toPerm fun o => sampleInBall o a * sampleInBall o b
  simp only [Involutive.coe_toPerm, odd, sum_neg_distrib] at this
  omega
end Common.LowBits
