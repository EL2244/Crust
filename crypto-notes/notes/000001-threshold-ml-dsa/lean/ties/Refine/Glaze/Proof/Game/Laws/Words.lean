import Refine.Glaze.Proof.Game.Laws.Loops
import Refine.Glaze.Proof.Tables.Ends
import Refine.Glaze.Proof.Tables.Masses
import Refine.Glaze.Proof.Game.Precise
import JointTest.Proof.NonceRound
/-! # The laws of the normal value, the indices, the radius and the rounder -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem read_opening (b : Bytes) {n : ℕ} (h : b.length = n) : read (opening b) 0 n = b :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun j _ h2 => by
    rw [← getElem!_pos b j h2]
    simp only [Mldsa.read, List.getElem_ofFn, zero_add, opening]
theorem number_word {n k : ℕ} (h : k < 256 ^ n) : number (le n k) = k := by rw [number_le, Nat.mod_eq_of_lt h]
theorem round_up (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : round ((x : ℝ) / 2 ^ s) = roundedUp x s := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [round_eq, show (x : ℝ) / 2 ^ (s + 1) + 1 / 2 = ((x + 2 ^ s : ℤ) : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ) by push_cast; field_simp; ring,
    Int.floor_div_natCast, Int.floor_intCast, roundedUp, Nat.add_sub_cancel]
  push_cast; rfl

/-! ## The normal value and the indices -/
theorem law_normal (σ) : Law Normal.standard (normalWord.map (series σ).normal) := by
  have n (x : Word 192) : number (le 24 x) = x := number_word (x.isLt.trans_eq (by norm_num))
  refine Law.first (g := fun x : Word 192 => le 24 x) (bytes_word _ (fun b => Fin.ofNat _ (number b)) (fun x => ?_) (by simp)
    (by rw [Fintype.card_fin]; norm_num)) _ _ _ (fun x => ?_) ⟨opening (le 24 (2 ^ 96)), 0, ?_⟩
  · rw [n]; exact Fin.ofNat_val_eq_self x
  · by_cases c : x.Kept
    · have c' : ¬ number (le 24 x) % 2 ^ 191 < 2 ^ 96 := by rw [n]; exact not_lt.2 c
      have := firstKept_first (f := opening (le 24 x)) (i := 0) (w := 24) (keep := fun b =>
        let x := number b % 2 ^ 191
        let z := roundedUp (Normal.invert glaze.tables.NORMAL (x + 1)) 32
        if x < 2 ^ 96 then none else some (if number b < 2 ^ 191 then z else -z)) (by
          rw [read_opening _ (by simp)]; exact if_neg c')
      rw [if_pos c]
      refine (if_neg c').trans (congrArg some ?_)
      simp only [series, Normal.standard, this, Option.map_some, Option.getD_some]
    · rw [if_neg c]
      exact if_pos (by rw [n]; exact not_le.1 c)
  · obtain ⟨z, e⟩ := (ends (opening (le 24 (2 ^ 96))) 0).1 (by rw [read_opening _ (by simp), number_word (by norm_num)]; norm_num)
    exact Option.isSome_iff_exists.2 ⟨_, e⟩
theorem index_law : (bytesLaw 8).map (fun b => ((number b % 32 : ℕ) : ZMod 32)) = unif (ZMod 32) := by
  have n (x : ZMod 32 × Fin (2 ^ 59)) : number (le 8 (x.1.val + 32 * x.2)) = x.1.val + 32 * x.2 :=
    number_word (by have := ZMod.val_lt x.1; have := x.2.isLt; omega)
  have m (x : ZMod 32 × Fin (2 ^ 59)) : (((x.1.val + 32 * x.2) % 32 : ℕ) : ZMod 32) = x.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]
  rw [bytes_word (fun x : ZMod 32 × Fin (2 ^ 59) => le 8 (x.1.val + 32 * x.2))
    (fun b => (((number b % 32 : ℕ) : ZMod 32), Fin.ofNat _ (number b / 32))) (fun x => ?_) (fun _ => by simp [le])
    (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; norm_num), PMF.map_comp, ← Common.Ladder.unif_fst (α := ZMod 32) (β := Fin (2 ^ 59))]
  · exact congrArg (PMF.map · _) (funext fun x => by simp only [Function.comp, n, m])
  · rw [n, m, show (x.1.val + 32 * x.2) / 32 = x.2 by have := ZMod.val_lt x.1; omega, Fin.ofNat_val_eq_self]

/-! ## The radius -/
def wideBytes (u : ℕ) : Bytes := le 8 (u / 2 ^ 64) ++ le 8 (u % 2 ^ 64)
theorem wide_bytes {u : ℕ} (h : u < 2 ^ 128) (more : Bytes) : Normal.wide (wideBytes u ++ more) = u := by
  rw [Normal.wide, wideBytes, List.append_assoc, List.take_left' (by simp), List.drop_left' (by simp), List.take_left' (by simp),
    number_word (by omega), number_word (by omega)]
  omega
theorem wide_law : bytesLaw 16 = (unif (Word 128)).map fun u : Word 128 => wideBytes u.val :=
  bytes_word (n := 16) (fun u : Word 128 => wideBytes u) (fun b => Fin.ofNat _ (Normal.wide b)) (fun x => by
    have := wide_bytes x.isLt []
    rw [List.append_nil] at this
    rw [this]; exact Fin.ofNat_val_eq_self x) (by simp [wideBytes]) (by rw [Fintype.card_fin]; norm_num)

/-! ## The rounder -/
theorem find_count (S : ℕ → ℕ) (h : Monotone S) (x n : ℕ) : (List.range n).find? (fun j => x < S j) =
    if (List.range n).countP (S · ≤ x) < n then some ((List.range n).countP (S · ≤ x)) else none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have le := List.countP_le_length (p := (S · ≤ x)) (l := List.range n)
    rw [List.length_range] at le
    rw [List.range_succ, List.find?_append, List.countP_append, ih]
    by_cases c : S n ≤ x
    · have : (List.range n).countP (S · ≤ x) = n := by
        rw [List.countP_eq_length.2 fun j hj => decide_eq_true ((h (List.mem_range.1 hj).le).trans c), List.length_range]
      simp [this, c]
    · rcases le.lt_or_eq with l | l
      · simp [c, l, l.le]
      · simp [c, l, not_le.1 c]
theorem mass_eq (j : ℕ) (hj : j < 449) : ∑ i ∈ Finset.range (j + 1), JointTest.tableMass ((i : ℤ) - 224) = Normal.mass j :=
  Finset.sum_congr rfl fun i hi => by
    have : |(i : ℤ) - 224| ≤ 224 := by have := Finset.mem_range.1 hi; rw [abs_le]; omega
    rw [JointTest.tableMass, if_pos this, masses _ this]
theorem table_eq (x : Fin (2 ^ 128)) : JointTest.table x = let place := (List.range 449).countP (Normal.mass · ≤ x.val)
    if place < 449 then some ((place : ℤ) - 224) else none := by
  have mono : Monotone Normal.mass := fun a b h => Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have e : (List.range 449).find? (fun j => x.val < ∑ i ∈ Finset.range (j + 1), JointTest.tableMass ((i : ℤ) - 224)) =
      (List.range 449).find? fun j => x.val < Normal.mass j := List.find?_congr fun j hj => by rw [mass_eq j (List.mem_range.1 hj)]
  rw [JointTest.table, e, find_count _ mono]
  dsimp only
  split <;> rfl
theorem flip_word (N : ℕ) [NeZero N] (k : ℤ) : JointTest.flip (k / N) = (unif (Fin N)).map fun w => decide ((w.val : ℤ) < k) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have t : JointTest.flip (k / N) true = (unif (Fin N)).map (fun w => decide ((w.val : ℤ) < k)) true := by
    rw [JointTest.Proof.flip_true, ← Common.mean_ind_eq, Common.mean_map, Common.mean_unif_ind, Fintype.card_fin]
    have (i : DecidablePred fun w : Fin N => decide ((w.val : ℤ) < k) = true) :
        (@Finset.filter _ (fun w : Fin N => decide ((w.val : ℤ) < k) = true) i Finset.univ).card = min k.toNat N := by
      rw [← Finset.card_range (min _ _), ← Finset.card_map Fin.valEmbedding]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Fin.valEmbedding_apply, Finset.mem_range]
      exact ⟨fun ⟨y, a, b⟩ => by have := y.isLt; omega, fun h => ⟨⟨x, by omega⟩, by dsimp only; omega, rfl⟩⟩
    rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos N0]
    rcases le_total k 0 with c | c
    · rw [Int.toNat_eq_zero.2 c, ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c) N0.le))]
      simp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le c
      rw [Int.toNat_natCast, Nat.cast_min, ← min_div_div_right N0.le, div_self N0.ne', Int.cast_natCast]
  have s (p : PMF Bool) : p false = 1 - p true := by
    have := p.tsum_coe
    rw [tsum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) this
  ext b
  cases b
  · rw [s, s, t]
  · exact t
theorem law_round (σ) (c : ℤ) : Law (Normal.round c) (JointTest.rounded (c / 2 ^ 64) fun v => (series σ).keep c v / 2 ^ 64) := by
  let g (x : Fin (2 ^ 128) × Fin (2 ^ 64)) : Bytes := wideBytes x.1 ++ le 8 x.2
  have w (x) : Normal.wide (g x) = x.1 := wide_bytes x.1.isLt _
  have n (x) : number ((g x).drop 16) = x.2 := by
    rw [List.drop_left' (by simp [wideBytes]), number_word (x.2.isLt.trans_eq (by norm_num))]
  let K (v : Option ℤ) : ℤ := v.elim 0 ((series σ).keep c)
  let φ (x : Fin (2 ^ 128) × Fin (2 ^ 64)) := (JointTest.table x.1, decide ((x.2.val : ℤ) < K (JointTest.table x.1)))
  have inner : (do let v ← JointTest.table <$> unif _; pure (v, ← JointTest.flip (v.elim 0 fun v => (series σ).keep c v / 2 ^ 64)) :
      PMF (Option ℤ × Bool)) = (unif _).map φ := by
    rw [Common.unif_prod, PMF.map_bind, Common.Ladder.pmf_map, Common.Ladder.pmf_bind, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    have : ((JointTest.table a).elim 0 fun v => ((series σ).keep c v : ℝ) / 2 ^ 64) = (K (JointTest.table a) : ℝ) / (2 ^ 64 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      cases JointTest.table a <;> simp [K]
    simp only [Function.comp, this, flip_word, PMF.map_comp, Common.Ladder.pmf_bind, PMF.bind_map]
    rfl
  rw [JointTest.rounded, inner, given_map, PMF.map_comp, floor_up]
  refine Law.first (g := g) (bytes_word _ (fun b => (Fin.ofNat _ (Normal.wide b), Fin.ofNat _ (number (b.drop 16)))) (fun x => ?_)
    (by simp [g, wideBytes]) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num)) _ _ _ (fun x => ?_) ⟨fun _ => 0, 0, ?_⟩
  · rw [w, n, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]
  · simp only [w, n, φ, K, table_eq, Function.comp]
    by_cases l : (List.range 449).countP (Normal.mass · ≤ x.1.val) < 449
    · simp only [l, true_and, if_true, Option.elim, decide_eq_true_eq, Option.getD_some, series]
    · simp only [l, false_and, if_false, Option.elim, decide_eq_true_eq]
      rw [if_neg (by omega)]
  · obtain ⟨y, e⟩ := (ends (fun _ => 0) 0).2 c (by decide +kernel) (by decide +kernel)
    exact Option.isSome_iff_exists.2 ⟨_, e⟩

end Refine.Glaze.Play
