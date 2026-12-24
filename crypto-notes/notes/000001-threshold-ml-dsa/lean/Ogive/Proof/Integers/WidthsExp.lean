import Ogive.Statement.Widths
import Ogive.Proof.Integers.ExpSeries
/-! # The words of Exp and of a side -/
namespace Ogive.Ints.Fx
variable {a b v v' x s n : ℕ}

theorem one_lt : ONE < 2 ^ 128 := by decide
theorem fits_left (ha : a ≤ ONE) (hb : b < 2 ^ 128) : MulFits a b :=
  ⟨ha.trans_lt one_lt, hb, (Nat.mul_le_mul_right b ha).trans_lt (((Nat.mul_lt_mul_left (by decide)).2 hb).trans_eq (by decide))⟩
theorem fits_right (ha : a < 2 ^ 128) (hb : b ≤ ONE) : MulFits a b := ⟨ha, hb.trans_lt one_lt, Nat.mul_comm a b ▸ (fits_left hb ha).2.2⟩
theorem fits_one (ha : a ≤ ONE) (hb : b ≤ ONE) : MulFits a b := fits_left ha (hb.trans_lt one_lt)
theorem mul_le_one (ha : a ≤ ONE) (hb : b ≤ ONE) : mul a b ≤ ONE := (mul_le_left hb).trans ha
theorem squares_mono (h : v ≤ v') (j : ℕ) : (fun p => mul p p)^[j] v ≤ (fun p => mul p p)^[j] v' :=
  Monotone.iterate (fun _ _ h => mul_mono h h) j h
theorem squares_le (h : v ≤ ONE) (j : ℕ) : (fun p => mul p p)^[j] v ≤ ONE :=
  (squares_mono h j).trans_eq (Function.iterate_fixed (f := fun p => mul p p) (one_mul' ONE) j)
theorem exp_down (h : x ≤ 2 ^ 126) (s n : ℕ) : (Exp x s n).2 ≤ ONE := by
  rw [exp_eq]; exact squares_le (starts h n).2.2.2 s
/-- The start of the squarings for e^y. -/
def upper (x n : ℕ) : ℕ := (ser (mul x x) n n).1 + mul (ser (mul x x) n n).2 x
theorem exp_fits {both : Prop} (h : x ≤ 2 ^ 126)
    (up : both → ∀ j < s, MulFits ((fun p => mul p p)^[j] (upper x n)) ((fun p => mul p p)^[j] (upper x n))) : ExpFits x s n both := by
  have e (k : ℕ) (hk : k ≤ n) := ser_eq (mul x x) n (n - k) (Nat.sub_le _ _)
  obtain ⟨s1, -⟩ := square_small h
  obtain ⟨l1, l2, l3, l4⟩ := ser_last s1 n
  obtain ⟨-, t2, t3, t4⟩ := starts h n
  have x1 : x ≤ ONE := h.trans (by decide)
  have x2 : mul x x ≤ ONE := s1.trans (by decide)
  have size (j : ℕ) (hj : j ≤ n) : (ser (mul x x) n j).1 < 2 ^ 128 ∧ (ser (mul x x) n j).2 < 2 ^ 128 := by
    rcases hj.eq_or_lt with rfl | c
    · simp only [ONE] at *; omega
    · exact ⟨(ser_small s1 j (.inl c)).1.trans_lt one_lt, (ser_small s1 j (.inl c)).2.trans_lt one_lt⟩
  have e0 := e 0 (Nat.zero_le n)
  rw [Nat.sub_sub_self (Nat.zero_le n)] at e0
  unfold ExpFits
  dsimp only
  rw [e0, Nat.sub_zero]
  refine ⟨fits_one x1 x1, fun k hk => ?_, fits_right (size n le_rfl).2 x1, t2, t3,
    fun j hj => ⟨fits_one (squares_le t4 j) (squares_le t4 j), fun b => up b j hj⟩⟩
  have ek := e k hk
  rw [Nat.sub_sub_self hk] at ek
  rw [ek]
  exact ⟨fits_right (size _ (Nat.sub_le _ _)).1 x2, fits_right (size _ (Nat.sub_le _ _)).2 x2⟩
theorem exp_fits_down (h : x ≤ 2 ^ 126) (s n : ℕ) : ExpFits x s n False := exp_fits h nofun
/-- With no squarings both halves fit. -/
theorem exp_fits_plain (h : x ≤ 2 ^ 126) (n : ℕ) : ExpFits x 0 n True ∧ (Exp x 0 n).1 < 2 ^ 128 :=
  ⟨exp_fits h fun _ => nofun, by rw [exp_eq]; exact (starts h n).2.2.1⟩
/-- Four squarings from an argument of at most 41/1024 stay under 2. -/
theorem exp_fits_four (h : x ≤ 41 * 2 ^ 117) (n : ℕ) : ExpFits x 4 n True ∧ (Exp x 4 n).1 < 2 ^ 128 := by
  have h' : x ≤ 2 ^ 126 := h.trans (by decide)
  obtain ⟨-, l2, -, l4⟩ := ser_last (square_small h').1 n
  have sq : mul x x ≤ 1681 * 2 ^ 107 := (mul_mono h h).trans (by decide)
  have od : mul (ser (mul x x) n n).2 x ≤ 411 * 2 ^ 117 / 10 :=
    (mul_mono (l4.trans (Nat.add_le_add_left sq _)) h).trans (by decide)
  have up : upper x n ≤ 1067 * 2 ^ 117 := by unfold upper; simp only [ONE] at *; omega
  have top : ∀ j < 5, (fun p => mul p p)^[j] (1067 * 2 ^ 117) < 2 ^ 128 ∧
      (j < 4 → (fun p => mul p p)^[j] (1067 * 2 ^ 117) * (fun p => mul p p)^[j] (1067 * 2 ^ 117) < 2 ^ 255) := by decide +kernel
  refine ⟨exp_fits h' fun _ j hj => ?_, by rw [exp_eq]; exact (squares_mono up 4).trans_lt (top 4 (by omega)).1⟩
  have m := squares_mono up j
  obtain ⟨u, w⟩ := top j (by omega)
  exact ⟨m.trans_lt u, m.trans_lt u, (Nat.mul_le_mul m m).trans_lt (w hj)⟩

/-- All values of a side lie at or under 1. -/
theorem side_fits {γ : Grid} {Tm g1 g2 w cx : ℕ} (hT : Tm ≤ ONE) (h1 : g1 ≤ ONE) (h2 : g2 ≤ ONE) (hw : w ≤ ONE) (ha : a ≤ ONE)
    (hg : γ.gam ≤ ONE) (hl : γ.lam ≤ ONE) : γ.SideFits Tm g1 g2 w a cx := by
  unfold Grid.SideFits
  intro start next
  have nx (i : ℕ) : next i ≤ ONE := by simp only [next]; split_ifs <;> assumption
  have st : start.1 ≤ ONE ∧ start.2 ≤ ONE := by
    simp only [start]
    split_ifs
    exacts [⟨mul_le_one hw hT, mul_le_one ha hl⟩, ⟨hw, mul_le_one ha hT⟩, ⟨hw, ha⟩]
  have all (i : ℕ) : let y := (List.range i).foldl (fun y i => (mul y.1 y.2, mul y.2 (next i))) start; y.1 ≤ ONE ∧ y.2 ≤ ONE := by
    induction i with
    | zero => exact st
    | succ i ih =>
      rw [List.range_succ, List.foldl_concat]
      exact ⟨mul_le_one ih.1 ih.2, mul_le_one ih.2 (nx i)⟩
  exact ⟨fits_one hw hT, fits_one ha hl, fits_one ha hT, fun i _ => ⟨fits_one (all i).1 (all i).2, fits_one (all i).2 (nx i)⟩⟩
end Ogive.Ints.Fx
