import DepthBound.Main
import DepthBound.Deutsch
/-! The bounds at the note's parameters, a system that meets the hypotheses there, and runs of the two-symbol proof. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

set_option exponentiation.threshold 400 in
theorem boundA_pd {N h D T : ℕ} (hN : N ^ 2 ≤ 2 ^ 51) (hh : h ≤ 2 ^ 10) (hD : D ≤ 2 ^ 62) (hT : T ≤ 2 ^ 128) :
    boundA N h D T (1 / 2 ^ 193) (1 / 2 ^ 352) ≤ 0.991 * (T / 2 ^ 128) := by
  have n : (N : ℝ) ≤ 47453133 := by
    have : N ≤ 47453133 := by nlinarith
    exact_mod_cast this
  have k : (h : ℝ) ≤ 1024 := by exact_mod_cast hh
  have d : (D : ℝ) ≤ 2 ^ 62 := by exact_mod_cast hD
  have t : (T : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hT
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ T / 2 ^ 128 by positivity)
  have a : √(6 * D * T * (1 / 2 ^ 193) : ℝ) ≤ 0.8661 * √(T / 2 ^ 128) := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := mul_le_mul_of_nonneg_right d t0
    rw [mul_pow, s]; linarith⟩
  have b : √((6.03 * N + 27 * h) * D * T ^ 2 * (1 / 2 ^ 352) : ℝ) ≤ 0.1291 * √(T / 2 ^ 128) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (6.03 * N + 27 * h : ℝ) * D * T * T ≤ (6.03 * 47453133 + 27 * 1024) * 2 ^ 62 * 2 ^ 128 * T := by gcongr
      rw [mul_pow, s]; linarith⟩
  have c := pow_le_pow_left₀ (by positivity) (add_le_add a b) 2
  rw [← add_mul, mul_pow, s] at c
  unfold boundA
  linarith
set_option exponentiation.threshold 400 in
theorem boundB_any : boundB (2 ^ 128) (1 / 2 ^ 259) (1 / 2 ^ 392) ≤ 0.774 := by unfold boundB; norm_num

theorem node_card (d : ℕ) : Fintype.card (Node d) ≤ (d + 1) * 2 ^ d := by
  have := Fintype.card_le_of_injective (fun l : Node d =>
    ((⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i => l.1.getD i false) : Fin (d + 1) × (Fin d → Bool))) fun l l' e => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at e
      refine Subtype.ext (List.ext_getElem e.1 fun i a b => ?_)
      simpa [a, b] using congrFun e.2 ⟨i, a.trans_le l.2⟩
  simpa using this
theorem merkle_below {Sym : Type} (R d : ℕ) {σ w : ℕ} (k : σ ≤ w) (s0 : Sym) (r : Fin (R + 1)) :
    ∀ (l : List Bool) (hl : l.length ≤ d), (merkle R d k s0).Below (r, ⟨l, hl⟩) ((merkle R d k s0).e r)
  | [], _ => .refl
  | b :: l, hl => .head ⟨by simp [merkle], by simp [merkle]⟩ (merkle_below R d k s0 r l (by simp at hl; omega))

/-- The leaves of the first tree. -/
def leaf (R d : ℕ) (l : Fin d → Bool) : Fin (R + 1) × Node d := (0, ⟨List.ofFn l, by simp⟩)
/-- A value of td + z bits read as t leaves and a rest. -/
def index (t d z : ℕ) : Bits (t * d + z) ≃ (Fin t → Fin d → Bool) × Bits z :=
  Fintype.equivOfCardEq (by simp [← pow_mul, pow_add, mul_comm])
/-- Sixteen rounds with trees of height 16, the inputs of Section A.2, digests of 352 bits, and a spot check of 193
leaves of the first tree. -/
abbrev pdTree {Sym : Type} (s0 : Sym) := merkle 15 16 (show 352 ≤ 193 * 16 + 0 by norm_num) s0
abbrev pdFormat {Sym : Type} (s0 : Sym) := (pdTree s0).tagged 0
/-- Off the chain, the hash returns the digest alone. -/
def pdCut (a : Fin (15 + 1) × Node 16) (y : Bits (193 * 16 + 0)) : Bits (193 * 16 + 0) :=
  if a.2.1 = [] then y else keepBits 352 y
def pdIop {Sym : Type} (s0 : Sym) (ok : ((pdFormat s0).stmt → Sym) → (Fin 16 → Bool) → Sym → Prop) :=
  spot (F := pdFormat s0) (leaf 15 16) ok (index 193 16 0)
theorem pd_errors {Sym : Type} (s0 : Sym) (ok) : (pdIop s0 ok).RoundErrors (1 / 2 ^ 193) :=
  spot_errors (F := pdFormat s0) (fun _ => merkle_below 15 16 (show 352 ≤ 3088 by norm_num) s0 0 _ _)
    (fun b k => by obtain rfl := mem_singleton.1 k; exact merkle_below 15 16 (show 352 ≤ 3088 by norm_num) s0 0 _ _) _ _
theorem pd_flat {Sym : Type} (s0 : Sym) : (pdFormat s0).Flat (1 / 2 ^ 352) := merkle_flat 15 16 (show 352 ≤ 3088 by norm_num) s0
theorem pd_keeps {Sym : Type} (s0 : Sym) (a y) : (pdFormat s0).dig (pdCut a y) = (pdFormat s0).dig y := by
  unfold pdCut
  split_ifs
  exacts [rfl, first_keepBits _ le_rfl y]
theorem pd_card : Fintype.card (Fin (15 + 1) × Node 16) ^ 2 ≤ 2 ^ 51 := by
  have := node_card 16
  rw [Fintype.card_prod, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ this) 2).trans (by norm_num)

set_option exponentiation.threshold 400 in
theorem pd_small {T : ℕ} (k : T ≤ 2 ^ 128) : (T : ℝ) * (1 / 2 ^ 352) ≤ 1 / 2 ^ 20 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (by positivity)).trans (by norm_num)

set_option exponentiation.threshold 400 in
theorem boundA_p1 {N h D T : ℕ} (hN : N ^ 2 ≤ 2 ^ 51) (hh : h ≤ 2 ^ 10) (hD : 1 ≤ D) (hT : T ≤ 2 ^ 102) :
    boundA N h D T (1 / 2 ^ 128) (1 / 2 ^ 256) ≤ 25 * D * T / 2 ^ 128 := by
  have n : (N : ℝ) ≤ 47453133 := by
    have : N ≤ 47453133 := by nlinarith
    exact_mod_cast this
  have k : (h : ℝ) ≤ 1024 := by exact_mod_cast hh
  have t : (T : ℝ) ≤ 2 ^ 102 := by exact_mod_cast hT
  have d : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have c : (6.03 * N + 27 * h : ℝ) * T ≤ 6 * 2 ^ 128 :=
    (mul_le_mul (show (6.03 * N + 27 * h : ℝ) ≤ 6.03 * 47453133 + 27 * 1024 by linarith) t t0 (by norm_num)).trans (by norm_num)
  have a : √((6.03 * N + 27 * h) * D * T ^ 2 * (1 / 2 ^ 256)) ≤ √(6 * D * T * (1 / 2 ^ 128)) := Real.sqrt_le_sqrt (by
    have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ D * T * (1 / 2 ^ 256) by positivity)
    linarith)
  have b := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl √(6 * D * T * (1 / 2 ^ 128) : ℝ)) a) 2
  rw [← two_mul, mul_pow, Real.sq_sqrt (by positivity)] at b
  have e := mul_le_mul_of_nonneg_right d t0
  unfold boundA
  linarith

theorem real_mono {W X Y : Type} [Fintype W] [Fintype X] [Fintype Y] (ψ : (X → Y) → W → ℂ) {E E' : (X → Y) → W → Prop}
    (k : ∀ H w, E H w → E' H w) : real ψ E ≤ real ψ E' := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun w _ => ?_) (Nat.cast_nonneg _)
  split_ifs with a b
  exacts [le_rfl, absurd (k H w a) b, by positivity, le_rfl]
theorem point_thin {Y : Type} [Fintype Y] [Nonempty Y] (c : Y) :
    ((univ.filter fun y => id y = c).card : ℝ) ≤ 1 / Fintype.card Y * Fintype.card Y := by
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  exact Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)

variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] [Fintype Dg] (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s u : Y)
  {ε p : ℝ} (fl : (two dig).Flat p) (small : (4 : ℕ) * p ≤ 1 / 2 ^ 20)
include fl small
theorem prover_reads : compressed (prover dig s u).final (fun w Γ =>
    ¬ (two dig).Complete (two dig).Names Γ ((proof dig s u w.1).x none) ∨
      (twoIop dig rel t).extract (two dig).Names (proof dig s u w.1) Γ ≠ u) ≤ boundB 4 (1 / Fintype.card Y) p :=
  (compressed_mono _ fun w _ n => ⟨_, (proof_acc dig (fun _ v => v = u) id s u w.1).2 (Or.inl rfl),
    fun _ ha => mem_image_of_mem _ ha, n⟩).trans (logged_b (prover dig s u) (fun m => (proof dig s u m).pairs)
      (twoIop_errors dig (fun _ v => v = u) point_thin) fl (twoStep_budget _ _).1 small (prover_logged dig s u)
      fun m => card_image_le.trans (by simp [proof, twoRec]))
theorem prover_lost (k : ¬ rel s u) (ft : ((univ.filter fun y => t y = t u).card : ℝ) = ε * Fintype.card Y) :
    ε - boundB 4 (1 / Fintype.card Y) p ≤
      compressed (prover dig s u).final fun w Γ => (twoIop dig rel t).Lost (proof dig s u w.1).pairs Γ := by
  have a := real_mono (prover dig s u).final (E' := fun _ w => (twoIop dig rel t).Accepting (proof dig s u w.1))
    fun H w (v : (twoIop dig rel t).Verifies H (proof dig s u w.1)) => v.1
  rw [prover_false dig rel t s u k ft, ← compressed_view] at a
  refine sub_le_iff_le_add.2 (a.trans ((compressed_or _ fun w Γ c => ?_).trans
    (add_le_add le_rfl (prover_reads dig rel t s u fl small))))
  by_cases e : (twoIop dig rel t).extract (two dig).Names (proof dig s u w.1) Γ = u
  · exact Or.inl ⟨_, c, fun _ ha => mem_image_of_mem _ ha, Or.inr (by rw [e]; exact k)⟩
  · exact Or.inr (Or.inr e)
omit fl small

theorem deutsch_pr : real deutsch.final (fun H w => w.2.1 0 = H 0 + H 1) = 1 := by
  unfold real
  rw [Finset.sum_congr rfl (g := fun _ => 1) fun H _ => by
    rw [Finset.sum_eq_single ((), fun _ => H 0 + H 1, fun _ => 1) (fun w _ k => by simp [deutsch_final, k]) (by simp)]
    simp [deutsch_final]]
  simp

end DepthBound
