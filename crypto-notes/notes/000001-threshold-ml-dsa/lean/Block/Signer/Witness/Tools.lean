import Block.Signer.Witness.Statement
import Moulin.IdealSigner.Witness.Proof
import Common.Tools.Ring
import Common.Tools.Prog
/-! # Facts on picks, keys and the accept bit for the witnesses -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin Classical Function
open Moulin.Witness (key challenge)
open IdealSigner (Oracle)
open IdealSigner.Witness (key_bits)
open Common.Hop (fixed_bind fixed_eval noDraw_each noDraw_map noDraw_call eval_each)
open scoped ENNReal

/-! ## Picks -/
theorem ranked_injective (p : Fin 8192 → Digits) : Injective (ranked p) :=
  Moulin.Proof.Chain.Dither.sorted_injective (List.nodup_finRange 8192) ((by decide : 16 ≤ 8192).trans_eq List.length_finRange.symm) _ 0
theorem exists_apart : ∃ A : Mat, ∀ w k k', k ≠ k' → bucket (offsetBy A w k) ≠ bucket (offsetBy A w k') := by
  by_contra h
  have all (A : Mat) : ¬ Moulin.Proof.Chain.Apart A := fun a => h ⟨A, a⟩
  have := Moulin.Proof.Test.apart
  simp only [all, not_false_eq_true, Shared.Gauss.Numbers.chance, Set.setOf_true] at this
  rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)] at this
  exact absurd this (not_le.2 (ENNReal.ofReal_lt_one.2 (by
    rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by decide))))
def mat : Mat := exists_apart.choose
theorem spread_moved {R : Rule} (h : Spread .four R) (file A w) :
    moved .four R file A w = offsetBy A (w + phase (scale (R.centre file A (rowZero w)) (column A 0))) := by
  funext k
  simp only [moved, if_true, Rule.moved, offsetBy, (h rfl).1, (h rfl).2, one_scale, zero_scale, zero_add]
theorem no_repeat {D R} (h : Spread D R) (file w) : ¬ Repeats D (moved D R file mat w) := by
  rintro ⟨rfl, n⟩
  rw [spread_moved h] at n
  exact n fun j j' e => ranked_injective _ (by_contra fun c => exists_apart.choose_spec _ _ _ c e)
theorem first_two {p : Fin 8192 → Digits} (h : ∀ k k' : Fin 8192, k.val / 512 = k'.val / 512 → p k = p k') :
    p (ranked p 0) = p (ranked p 1) := by
  have ne : ranked p 0 ≠ ranked p 1 := fun e => absurd (ranked_injective p e) (by decide)
  unfold ranked at ne ⊢
  generalize hl : (List.finRange 8192).mergeSort _ = l at ne ⊢
  have sorted : l.Pairwise fun k k' => score (p k) < score (p k') ∨ score (p k) = score (p k') ∧ k ≤ k' := by
    rw [← hl]
    refine (List.pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) _).imp of_decide_eq_true
    · simp only [decide_eq_true_eq, Fin.le_def] at x y ⊢; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.le_def]; omega
  have all (k) : k ∈ l := hl ▸ List.mem_mergeSort.2 (List.mem_finRange k)
  have len : l.length = 8192 := by rw [← hl, List.length_mergeSort, List.length_finRange]
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · cases len
  · cases len
  change a ≠ b at ne
  change p a = p b
  clear hl len
  obtain ⟨ha, hb⟩ := List.pairwise_cons.1 sorted
  have ab := ha b List.mem_cons_self
  have near (c : Fin 8192) (e : a.val / 512 = c.val / 512) (n : c ≠ a) : a.val < c.val ∧ b.val ≤ c.val ∧ a.val < b.val := by
    have s := congrArg score (h a c e)
    have m := (List.mem_cons.1 (all c)).resolve_left n
    have ac := ha c m
    have n' : c.val ≠ a.val := fun z => n (Fin.ext z)
    have ne' : a.val ≠ b.val := fun z => ne (Fin.ext z)
    rcases List.mem_cons.1 m with rfl | m
    · simp only [Fin.le_def] at ac; omega
    · have bc := (List.pairwise_cons.1 hb).1 c m
      simp only [Fin.le_def] at ac bc ab; omega
  have lt := a.2
  by_cases c : a.val % 512 = 511
  · have := near ⟨a.val - 1, by omega⟩ (by dsimp only; omega) fun z => by have := congrArg Fin.val z; dsimp only at this; omega
    dsimp only at this; omega
  · have := near ⟨a.val + 1, by omega⟩ (by dsimp only; omega) fun z => by have := congrArg Fin.val z; dsimp only at this; omega
    dsimp only at this
    exact h a b (by omega)
theorem repeats {R : Rule} (h : R.v₀ = fun _ => 0) (file A w) : Repeats .four (moved .four R file A w) := by
  refine ⟨rfl, fun inj => absurd (inj (a₁ := 0) (a₂ := 1) (congrArg bucket (first_two fun k k' e => ?_))) (by decide)⟩
  simp only [moved, if_true, Rule.moved, h, zero_scale, rot, scale_zero, e]
def table : (z : Oracle) → z.Answer | .hash _ => Moulin.Witness.answer | .expandA _ => mat | .weights .. => 0
attribute [local irreducible] sampleInBall ranked in
theorem pick_full {D p} (h : ¬ Repeats D p) (mu) : fixed table (pick D p (call <| Oracle.hash ·) mu) =
    .pure (some ⟨ranked p 0, take 48 Moulin.Witness.answer, challenge.1⟩) := by
  have e {β : Type} (f : Out → β) (x : Fin 16 → Bytes) : fixed table (each 16 fun j =>
      f <$> (call (Oracle.hash (x j)) : Prog Oracle Oracle.Answer Out)) = .pure fun _ => f Moulin.Witness.answer :=
    (fixed_eval table (noDraw_each fun _ => noDraw_map _ (noDraw_call _))).trans (congrArg _ (eval_each ..))
  have first : firstPassing (fun _ => challenge.1) = some 0 := by
    rw [firstPassing, List.finRange_succ, List.find?_cons, decide_eq_true challenge.2.2]
  simp only [pick, if_neg h, fixed_bind, e, PMF.pure_bind, show sampleInBall Moulin.Witness.answer = challenge.1 from rfl, first]
  rfl

/-! ## The key is kept -/
def half : QuotientMask := fun _ => ⟨2 ^ 19, by decide⟩
theorem kept (A : Mat) : Kept (testBits key) (maskedImage A key half) := ⟨key_bits, fun c => by
  have one (j : Fin 5) : |ringMul (fun k => (A c.divNat j k).valMinAbs) key.1 j c.modNat| ≤ 256 * (4190208 * 4) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (4190208 * 4) fun e _ => ?_).trans (by simp))
    have a (x : Fq) : |x.valMinAbs| ≤ 4190208 := by
      have := ZMod.natAbs_valMinAbs_le x
      rw [← Int.natCast_natAbs]; exact_mod_cast this
    rw [abs_mul]
    refine mul_le_mul ?_ (Moulin.Witness.key_range.1 _) (abs_nonneg _) (by norm_num)
    split_ifs
    exacts [a _, (abs_neg _).trans_le (a _)]
  have all := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => one j))
  have two := abs_le.1 (Moulin.Witness.key_range.2 c)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at all
  replace all := abs_le.1 all
  have v : ((maskedImage A key half c).val : ℤ) = _ % (Moulin.P : ℕ) := ZMod.val_intCast _
  generalize ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) key.1 j c.modNat = X at v all
  simp only [half, q, Moulin.P] at v ⊢
  omega⟩

/-! ## The hidden test can accept and reject -/
def coinOn (l : List ℕ) : Coin := (fun i => if i.val ∈ l then 0 else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
theorem noises : noise (coinOn []) = 0 ∧ noise (coinOn [10]) = 2 ^ 41 ∧ noise (coinOn [11]) = 2 ^ 43 ∧
    noise (coinOn [10, 11]) = 2 ^ 43 + 2 ^ 41 ∧ noise (coinOn [8, 9, 10]) = 2 ^ 41 + 2 ^ 40 + 2 ^ 39 := by decide +kernel
theorem window (k : Params) : 10 ^ 12 ≤ k.row.lo ∧ k.row.lo + 2 ^ 37 ≤ 2 ^ 41 ∧ 10 ^ 13 ≤ k.row.hi ∧ k.row.hi ≤ 112 * 10 ^ 11 := by
  cases k <;> decide
theorem first_cell : min (2 ^ 37 * 0 + 2 ^ 37) Moulin.P - 1 = 2 ^ 37 - 1 := by decide +kernel
theorem accepts_at (k : Params) {y : ℕ} (h1 : 2 ^ 41 ≤ y) (h2 : y < 10 ^ 13) : Accepts k.row y 0 := by
  have := window k
  have v (a : ℕ) (ha : a ≤ y) : ((y : Fp) - a).val = y - a := by
    rw [← Nat.cast_sub ha, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [Moulin.P]; omega)]
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, first_cell, v _ (show 2 ^ 37 - 1 ≤ y by omega),
    v _ (show 2 ^ 37 * 0 ≤ y by omega)]
  omega
theorem rejects_at (k : Params) {y : ℕ} (h : y < 10 ^ 12 ∨ 112 * 10 ^ 11 ≤ y) (h' : y < 16476570255361) : ¬ Accepts k.row y 0 := fun a => by
  have := window k
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, Nat.cast_zero, sub_zero] at a
  have v : (y : Fp).val = y := ZMod.val_cast_of_lt h'
  have := a.1.trans a.2.1; have := a.2.2
  omega
theorem verdict (k : Params) (b : Bool) (F : Fp) : ∃ u : Coin, Accepts k.row (F + noise u) 0 ↔ b := by
  obtain ⟨a, b₁, c, d, e⟩ := noises
  have lt : F.val < 16476570255361 := ZMod.val_lt F
  rw [← ZMod.natCast_zmod_val F]
  generalize F.val = n at lt
  cases b
  · simp only [Bool.false_eq_true, iff_false]
    by_cases x : n < 10 ^ 12 ∨ 12 * 10 ^ 12 ≤ n
    · exact ⟨_, by rw [a, ← Nat.cast_add]; exact rejects_at k (by omega) (by omega)⟩
    by_cases y : n < 3 * 10 ^ 12
    · exact ⟨_, by rw [d, ← Nat.cast_add]; exact rejects_at k (by omega) (by omega)⟩
    by_cases z : n < 76 * 10 ^ 11
    · exact ⟨_, by rw [c, ← Nat.cast_add]; exact rejects_at k (by omega) (by omega)⟩
    exact ⟨_, by rw [e, ← Nat.cast_add]; exact rejects_at k (by omega) (by omega)⟩
  simp only [iff_true]
  by_cases x : n < 2 ^ 41
  · exact ⟨_, by rw [b₁, ← Nat.cast_add]; exact accepts_at k (by omega) (by omega)⟩
  by_cases y : n < 10 ^ 13
  · exact ⟨_, by rw [a, ← Nat.cast_add]; exact accepts_at k (by omega) (by omega)⟩
  refine ⟨coinOn [11], ?_⟩
  have : ((n + 2 ^ 43 : ℕ) : Fp) = (n + 2 ^ 43 - 16476570255361 : ℕ) := by
    rw [Nat.cast_sub (by omega), show ((16476570255361 : ℕ) : Fp) = 0 from ZMod.natCast_self _, sub_zero]
  rw [c, ← Nat.cast_add, this]; exact accepts_at k (by omega) (by omega)
end BlockSigner.Witness
