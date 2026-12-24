import Graupel.Adaptive.Keygen.Proof.Made.Faults
import Graupel.Adaptive.Keygen.Proof.Made.Join
import Graupel.Adaptive.Keygen.Proof.Whole.Runs
/-! # Keys from the KEM in many sessions: the steps joined, the counts and the figures -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat Base)
open Rounds (Joint)
open Made (Slot Drawn drawn Marks repeats marks_le silent)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}

omit [Fintype K₀] [Inhabited K₀] in
/-- The verdict and the marks have a law. -/
theorem worth_law (A : Adversary T J F n κ) (d : Drawn n κ N) : ∃ μ : PMF (Prop × Marks N n), ∀ φ,
    worth T J loads F c n Q κ A d φ = mean μ fun r => φ r.1 r.2 :=
  ⟨(unif _).bind fun _ => PMF.bind _ fun _ => PMF.map Prod.fst _, fun _ => Eq.symm <|
    (mean_bind ..).trans (mean_congr _ fun _ _ => (mean_bind ..).trans (mean_congr _ fun _ _ => mean_map ..))⟩
attribute [local irreducible] toKem Env.Pr in
theorem cca_eq (q s) (A : Adversary T J F n κ) : κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n Q κ q s A) =
    accepts T J loads F n Q κ q s A true - accepts T J loads F n Q κ q s A false := by
  unfold Kem.cca accepts
  refine congrArg₂ (· - ·) ?_ ?_ <;> refine congrArg (Env.Pr _) (congrArg (_ >>= ·) (funext fun k => congrArg (_ >>= ·) (funext fun x =>
    congrArg (_ >>= ·) (funext fun u => congrArg (Prog.via · _) (funext ?_))))) <;> rintro (y | y) <;> rfl
attribute [local irreducible] worth forge SessionsKeyed.forge toKem Kem.cca in
theorem makes_of (unmade : Unmade) (couples : Couples) (faults : Made.Faults) (runs : Runs) (guesses : Guesses) (tallies : Tallies) : Makes :=
  fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' most few u => by
  beta_reduce
  choose law e using worth_law (loads := loads) (c := c) (Q := Q) A
  let μ := (drawn n κ).bind law
  have e' (φ) : mean (drawn n κ) (fun d => worth T J loads F c n Q κ A d φ) = mean μ fun r => φ r.1 r.2 := by
    simp only [e]; exact (mean_bind ..).symm
  have pos : (0 : ℝ) < Fintype.card K₀ := by exact_mod_cast Fintype.card_pos
  have fin (p : Prop × Marks N n → Prop) : mean μ (fun r => ind (p r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind_le_one ..)
  set X : ℝ := ∑ s, (mean μ fun r => ind (r.2 s).2).toReal with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have Xe : ∑ s, mean μ (fun r => ind (r.2 s).2) = .ofReal X := by
    rw [hX, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact sum_congr rfl fun s _ => (ENNReal.ofReal_toReal (fin _)).symm
  have a0 (s b) : 0 ≤ accepts T J loads F n Q κ qK s A b := Env.pr_nonneg ..
  have η0 : (0 : ℝ) ≤ qK / Fintype.card K₀ := by positivity
  have η1 : (qK : ℝ) / Fintype.card K₀ < 1 := (div_lt_one pos).2 (by exact_mod_cast few)
  have ηe : (qK / Fintype.card K₀ : ℝ≥0∞) = .ofReal (qK / Fintype.card K₀) := by
    rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have key := marks_le (C := Fintype.card K₀) μ ((e' fun _ u => ind ¬ ∑ s, (u s).1 ≤ qK).symm.trans
    ((mean_congr _ fun d _ => tallies T N J loads E F c n Q K₀ κ A most qK d u.halves).trans (mean_const ..)))
  have acc (s) := ((runs T N J loads E F c n Q K₀ κ A most qK s few.le).trans (e' _)).symm
  simp only [acc] at key
  rw [Xe, ηe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul η0, ← ENNReal.ofReal_add X0 (by positivity),
    ← ENNReal.ofReal_sum_of_nonneg fun s _ => a0 s true, ← ENNReal.ofReal_add (sum_nonneg fun s _ => a0 s true) η0,
    ← ENNReal.ofReal_add (add_nonneg (sum_nonneg fun s _ => a0 s true) η0) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (sum_nonneg fun s _ => a0 s true) η0) (by positivity))] at key
  have low := sum_le_card_nsmul univ _ _ fun s _ => guesses T N J loads E F c n Q K₀ κ A most qK s u.halves
  rw [card_univ, nsmul_eq_mul] at low
  have marks : X ≤ (∑ s : Slot N n, κ.kem.cca (Env.random fun e : Empty => e.elim) (toKem T J loads F n Q κ qK s A) + qK / Fintype.card K₀) /
      (1 - qK / Fintype.card K₀) := by
    simp only [cca_eq]
    rw [le_div_iff₀ (sub_pos.2 η1), sum_sub_distrib]
    linarith
  have f0 : 0 ≤ (N ^ 2 * n : ℝ) * κ.failure + (N ^ 2 * n : ℝ) ^ 2 * repeats κ := by unfold Capsule.failure repeats; positivity
  have r0 : 0 ≤ SessionsKeyed.forge T J (2 * n) loads F c n Q (Entire.unmade T J F n κ A) := by unfold SessionsKeyed.forge; exact Env.pr_nonneg ..
  refine le_trans ?_ (add_le_add_right (add_le_add_right marks _) _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add r0 (by positivity), ENNReal.ofReal_add f0 X0, ← Xe,
    unmade T N J loads E F c n Q K₀ κ A most, e', add_comm (ENNReal.ofReal _), ← add_assoc]
  refine (couples T N J loads E F c n Q K₀ κ A most).trans ((mean_mono _ fun d _ => show _ ≤ worth T J loads F c n Q κ A d
    (fun ok u => ind (ok ∨ ∃ s, (u s).2)) + ind ¬ Made.Good d from ?_).trans ?_)
  · split_ifs with g
    exacts [le_self_add, le_add_left (ind_pos g).ge]
  · rw [mean_add, e']
    refine add_le_add ((mean_ind_or_le ..).trans (add_le_add_right ?_ _)) (faults N n K₀ κ)
    exact (mean_mono _ fun r _ => ind_mono fun ⟨s, h⟩ => ⟨s, mem_univ s, h⟩).trans (mean_ind_exists_le ..)

/-! ## Counts -/
omit [Fintype K₀] [Inhabited K₀] in
theorem unmade_calls {A : Adversary T J F n κ} {o : Call T J F n κ → Bool} {o' : SessionsKeyed.Call T J (2 * n) F → Bool} {m : ℕ}
    (u : ∀ s, Law.Calls o (A s) m) (move : ∀ x, o' (.move x) = o (.move x))
    (reply : ∀ j i r x t a a', o' (.move (.early (.reply j i r x t a))) = o (.move (.early (.reply j i r x t a')))) (fall : ∀ j : Seat N, o' (.fall j.party) = o (.fall j))
    (pair : ∀ k x, o' (.pair k x) = o (.pair k x)) (own : ∀ k x, o' (.own k x) = o (.own k x)) (tag : ∀ k x, o' (.tag k x) = o (.tag k x)) (s) :
    Law.Calls o' (unmade T J F n κ A s) m := fun d _ => by
  refine (congrArg (Law.Calls o' · m) ((via_map ..).trans (congrArg _ (via_serve ..)))).mpr
    (Law.calls_map.2 (Keygen.Whole.Counting.serve_one (fun x k => ?_) (u _) _))
  have read {Q} {R : Q → Type} (k : Made.Desk n κ N) (z) : Keyed.Keeps (R := R) (fun _ => False) (fun _ => True) (k.read z) := by
    simp only [Made.Desk.read, Suite.lookup]
    split
    exacts [trivial, fun _ => trivial]
  cases x with
  | move x =>
    simp only [serving]
    unfold named
    split
    · cases k.holds _ _
      exacts [trivial, ⟨(congrArg Bool.toNat (reply ..)).le, fun _ => trivial⟩]
    · exact ⟨(congrArg Bool.toNat (move _)).le, fun _ => trivial⟩
  | fall j => exact ⟨(congrArg Bool.toNat (fall j)).le, fun _ => trivial⟩
  | pair a x => exact ⟨(congrArg Bool.toNat (pair ..)).le, fun _ => trivial⟩
  | own a x => exact ⟨(congrArg Bool.toNat (own ..)).le, fun _ => trivial⟩
  | tag a x => exact ⟨(congrArg Bool.toNat (tag ..)).le, fun _ => trivial⟩
  | half a l => exact silent _ (read ..) _
  | hand j i w =>
    refine silent _ ?_ _
    refine .ite (fun _ => trivial) fun _ => Keyed.Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial
    generalize (List.finRange N) = l
    generalize ((default : Seat N → RoundsKeyed.Naming (2 * n)), k) = v
    induction l generalizing v with
    | nil => trivial
    | cons p l ih =>
      refine Keyed.Keeps.bind (P := fun _ => True) (.ite (fun _ => by exact trivial) fun _ => Keyed.Keeps.map (P := fun _ => True) ?_ fun _ _ => trivial)
        fun v _ => ih v
      have other : Keyed.Keeps (Q := SessionsKeyed.Call T J (2 * n) F ⊕ Empty) (R := Two (SessionsKeyed.Call.Ans T J _ F) Nothing) (fun _ => False)
          (fun _ : Key × Made.Desk n κ N => True) (((Made.slotOf d.2 j (w p)).elim (pure (κ.decaps (d.1 j).2 (w p))) fun s => pure (d.2 s).2) >>= fun a =>
            v.2.read (a, p, j, w p, (d.2 (j, i, p)).1)) := by
        cases Made.slotOf d.2 j (w p) <;> exact read ..
      unfold Made.Desk.name
      refine .ite (fun _ => other.bind fun a _ => (read ..).bind fun _ _ => trivial) fun _ => ?_
      cases v.2.numbers _
      exacts [other.bind fun _ _ => trivial, trivial]
theorem costs : Costs := fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' _ _ u =>
  ⟨fun k => unmade_calls (u.moves k) (fun _ => rfl) (fun _ _ _ _ _ _ _ => by fin_cases k <;> rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl, unmade_calls u.keyed (fun _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl⟩
omit [Fintype K₀] [Inhabited K₀] in
theorem tally_le (cap : Slot N n → κ.CT × K₀) (C) (u : Marks N n) (x : Call T J F n κ) :
    ∑ s, (mark cap C s (u s) x).1 ≤ ∑ s, (u s).1 + (match x with | .half .. => true | _ => false : Bool).toNat := by
  cases x with
  | half a l =>
    by_cases e : ∃ s : Slot N n, ∀ y : Slot N n, y.2.2 = l.2.1 ∧ (cap y).1 = l.2.2.1 ↔ y = s
    · obtain ⟨s, e⟩ := e
      refine (sum_le_sum (g := fun y => (u y).1 + if y = s then 1 else 0) fun y _ => ?_).trans (by simp [sum_add_distrib])
      simp only [mark]
      split_ifs with a b
      exacts [le_rfl, absurd ((e y).1 ((a.1 y).2 rfl)) b, Nat.le_succ _, le_rfl]
    · exact (sum_congr rfl fun s _ => congrArg Prod.fst (if_neg fun a => e ⟨s, a.1⟩)).trans_le (Nat.le_succ _)
  | _ => exact le_rfl
theorem tallies : Tallies := fun T N J loads E F c n Q K₀ _ _ κ A _ q d h => by
  refine le_antisymm (mean_le _ fun K _ => mean_le _ fun s _ => mean_le _ fun r hr => (ind_neg (not_not.2 ?_)).le) zero_le
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨m, e⟩ := lawWith_inv_calls (Inv := fun m (u : Laid T J F n κ × _) => ∑ s, (u.1.1.2 s).1 + m ≤ q) (fun x u m l i y hy => by
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hv
    have := tally_le d.2 u.1.1.1.fallen u.1.1.2 x
    cases x <;> simp only [Bool.toNat_true, Bool.toNat_false] at this l ⊢ <;> omega) (h _) (by simp) w hw
  exact le_self_add.trans e

/-! ## The joined bounds and the figures -/
attribute [local irreducible] forge SessionsKeyed.forge ManyRounds.forge kemTerms SessionsKeyed.keyTerms in
theorem holds_of (makes : Makes) (hides : SessionsKeyed.Hides) (kept : SessionsKeyed.Costs) {b : Net.Bound} (many : ManyRounds.Holds b) : Holds b :=
  fun T N J loads E F c n Q K₀ _ _ κ A qH q qF qK M m' most few u ε two room ε0 blind right => by
  have v := costs T N J loads E F c n Q K₀ κ A qH q qF qK M m' most few u
  have a : ManyRounds.forge T _ loads F c n Q _ ≤ SessionsKeyed.total T (RoundsKeyed.joint J (2 * n)) loads F c n Q b ε _ qH q M m' :=
    many T N _ loads E F c n Q _ qH q M m' two room most (kept T N J _ loads E F c n Q _ qH q qF M m' most v) ε ε0 blind right
  have := hides T N J _ loads E F c n Q _ qH q qF M m' most v
  have := makes T N J loads E F c n Q K₀ κ A qH q qF qK M m' most few u
  dsimp only at *
  linarith
theorem fromStandard_of (makes : Makes) (hides : SessionsKeyed.Hides) (kept : SessionsKeyed.Costs) (many : ManyRounds.FromStandard) :
    FromStandard := fun x m => ⟨fun y n => holds_of makes hides kept ((many x m).1 y n),
  fun p pre S a b => holds_of makes hides kept ((many x m).2 p pre S a b)⟩
/-- The terms for keys are at most 4.1 k 2 ^ (-256) for each session. -/
theorem keys_le {Q k : ℕ} (a : 1 ≤ Q) (b : Q ≤ 2 ^ 20) (l : 2 ^ 84 ≤ k) (h : k ≤ 2 ^ 128) :
    (k / 2 ^ 256 : ℝ) / (1 - k / 2 ^ 256) + RoundsKeyed.searches (2 * Q) k ≤ Q * (4.1 * k / 2 ^ 256) := by
  have a' : (1 : ℝ) ≤ Q := by exact_mod_cast a
  have b' : (Q : ℝ) ≤ 2 ^ 20 := by exact_mod_cast b
  have l' : (2 : ℝ) ^ 84 ≤ k := by exact_mod_cast l
  have h' : (k : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have η : (k / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 128 := (div_le_div_of_nonneg_right h' (by positivity)).trans (by norm_num)
  have one : (k / 2 ^ 256 : ℝ) / (1 - k / 2 ^ 256) ≤ 1.05 * k / 2 ^ 256 := by
    rw [div_le_iff₀ (by linarith [show (1 : ℝ) / 2 ^ 128 < 1 by norm_num]), mul_div_assoc, mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (sub_le_sub_left η 1) (by norm_num)))
  refine (add_le_add_left one _).trans ?_
  rw [RoundsKeyed.searches, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  have sq : (2 * (Q : ℝ) + 1) ^ 2 ≤ 2 ^ 44 := le_trans (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) ^ 22 by linarith) 2) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right a' (k.cast_nonneg : (0 : ℝ) ≤ k)]
theorem step_up {x d e : ℝ} (m : ℕ) (r : ℝ) (p : (1 + r) ^ m ≤ 2) (q : 1 / m ≤ d) (small : e ≤ r * 2 ^ x) (m0 : m ≠ 0) :
    e + 2 ^ x ≤ (2 : ℝ) ^ (x + d) := by
  have : 1 + r ≤ (2 : ℝ) ^ d := le_trans (le_of_pow_le_pow_left₀ m0 (by positivity) (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by exact_mod_cast m0), Real.rpow_one]
    exact p)) (Real.rpow_le_rpow_of_exponent_le one_le_two q)
  rw [Real.rpow_add two_pos, mul_comm]
  nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ x by positivity)]
theorem figures (many : ManyRounds.Figures) : Figures := by
  have low (x : ℝ) (k : ℕ) (h : -(k : ℝ) ≤ x) : (1 : ℝ) / 2 ^ k ≤ 2 ^ x := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h
  have one {T Q q k : ℕ} {x y d : ℝ} (i j m : ℕ) (r : ℝ) (a : 1 ≤ Q) (b : Q ≤ 2 ^ 20) (l : 2 ^ 84 ≤ k) (h : k ≤ 2 ^ 128)
      (old : ManyRounds.size T T Q Q k q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ Q * 2 ^ x) (hi : -(i : ℝ) ≤ x) (hj : -173.8 ≤ x - j)
      (fit : 4.1 * (k : ℝ) / 2 ^ 256 * 2 ^ i + (T ^ 2 + T ^ 4 * 2 ^ 20) / 2 ^ j ≤ r) (p : (1 + r) ^ m ≤ 2) (e : 1 / m ≤ d) (m0 : m ≠ 0)
      (sum : x + d = y) : size T T Q Q k q k (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (2 ^ (-173.8 : ℝ)) ≤ Q * 2 ^ y := by
    have ψ : (2 : ℝ) ^ (-173.8 : ℝ) ≤ 2 ^ x / 2 ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hj
    have φ : (2 : ℝ) ^ (-174.8 : ℝ) ≤ 2 ^ x / 2 ^ j := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans ψ
    have b' : (Q : ℝ) ≤ 2 ^ 20 := by exact_mod_cast b
    have kem : (T : ℝ) ^ 2 * Q * 2 ^ (-174.8 : ℝ) + (T ^ 2 * Q) ^ 2 * 2 ^ (-173.8 : ℝ) ≤ Q * ((T ^ 2 + T ^ 4 * 2 ^ 20) / 2 ^ j * 2 ^ x) :=
      calc _ = (Q : ℝ) * (T ^ 2 * 2 ^ (-174.8 : ℝ) + T ^ 4 * Q * 2 ^ (-173.8 : ℝ)) := by ring
        _ ≤ Q * (T ^ 2 * (2 ^ x / 2 ^ j) + T ^ 4 * 2 ^ 20 * (2 ^ x / 2 ^ j)) := by gcongr
        _ = _ := by ring
    have keys : 4.1 * (k : ℝ) / 2 ^ 256 ≤ 4.1 * (k : ℝ) / 2 ^ 256 * 2 ^ i * 2 ^ x :=
      calc _ = 4.1 * (k : ℝ) / 2 ^ 256 * 2 ^ i * (1 / 2 ^ i) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (low x i hi) (by positivity)
    have new := step_up (x := x) (e := (T ^ 2 + T ^ 4 * 2 ^ 20) / 2 ^ j * 2 ^ x + 4.1 * (k : ℝ) / 2 ^ 256) m r p e
      (le_trans (by linarith) (mul_le_mul_of_nonneg_right fit (by positivity))) m0
    refine (add_le_add kem (add_le_add (keys_le a b l h) old)).trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (sum ▸ new) Q.cast_nonneg))
  simp only [ManyRounds.Figures, Figures, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at many ⊢
  refine ⟨fun Q a b q l => ⟨?_, ?_⟩, fun Q a b q l => ⟨?_, ?_⟩, fun Q a b q l => ⟨?_, ?_⟩, fun Q a b q l => ⟨?_, ?_⟩⟩
  · exact one (d := 0.1) 128 46 10 0.07 a b le_rfl (by norm_num) (many.1 Q a b q l).1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.4) 124 50 3 0.2599 a b (by norm_num) le_rfl (many.1 Q a b q l).2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 128 49 10 0.07 a b le_rfl (by norm_num) (many.2.1 Q a b q l).1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 121 53 10 0.07 a b (by norm_num) le_rfl (many.2.1 Q a b q l).2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 128 51 10 0.07 a b le_rfl (by norm_num) (many.2.2.1 Q a b q l).1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 121 55 10 0.07 a b (by norm_num) le_rfl (many.2.2.1 Q a b q l).2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 128 52 10 0.07 a b le_rfl (by norm_num) (many.2.2.2 Q a b q l).1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact one (d := 0.1) 121 56 10 0.07 a b (by norm_num) le_rfl (many.2.2.2 Q a b q l).2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Graupel.Adaptive.Keygen.Entire
