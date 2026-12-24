-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpTagAlg`.
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpTag
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {K σ : Vals} {c : Twin} {o γ : OutputShares} {r : Kp × Kq}

theorem tagKey_sub (x y : Vals) : tagKey (x - y) = tagKey x - tagKey y := eq_sub_of_add_eq (by rw [← tagKey_add, sub_add_cancel])
theorem recordAt_sub (x y : Vals) (b : ℕ) : shareBlock (x - y) b = shareBlock x b - shareBlock y b :=
  eq_sub_of_add_eq (by rw [← recordAt_add, sub_add_cancel])
theorem tagAt_sub (x y : Vals) (b : ℕ) : tagAt (x - y) b = tagAt x b - tagAt y b :=
  eq_sub_of_add_eq (by rw [← tagAt_add, sub_add_cancel])
theorem past_share (hK : cut (2944, 1280) K = K) {k k' : ℕ} (h : 2944 ≤ k) (h' : 1280 ≤ k') : (K k).1 = 0 ∧ (K k').2 = 0 := by
  rw [← hK]; exact ⟨if_neg (by omega), if_neg (by omega)⟩
theorem tagKey_share (hK : cut (2944, 1280) K = K) : tagKey K = 0 := by
  have : skip (2952, 1296) K = 0 := funext fun k => Prod.ext (past_share hK (k' := 1280) (by omega) le_rfl).1
    (past_share hK (k := 2944) le_rfl (by omega)).2
  rw [tagKey, this, wide_zero]
theorem tagAt_share (hK : cut (2944, 1280) K = K) (b : ℕ) : tagAt K b = 0 := by
  have : (fun c => ((K (2960 + 369 * c + b)).1, (K (1312 + 81 * c + b)).2) : Vals) = 0 := funext fun k =>
    Prod.ext (past_share hK (k' := 1280) (by omega) le_rfl).1 (past_share hK (k := 2944) le_rfl (by omega)).2
  rw [tagAt, this, wide_zero]

section
variable (ht : γ .tagTest = c • σ) {x : OutputShares → Vals}
include ht
theorem test_less (k : ℕ) : element ((o - γ) .tagTest) k = element (o .tagTest) k - up c * element σ k := by
  rw [Pi.sub_apply, element_sub, ht, element_smul]
theorem test_same {k : ℕ} (h : element σ k = 0) : element ((o - γ) .tagTest) k = element (o .tagTest) k := by
  rw [test_less ht, h, mul_zero, sub_zero]
theorem coin_less {n : ℕ} (h : element σ n = 0) : entryCoin n (o - γ) = entryCoin n o := by rw [entryCoin, test_same ht h]; rfl
theorem triples_less (h : ∀ k < 6, element σ k = 0) : triples (o - γ) = triples o := by
  simp only [triples, test_same ht (h 0 (by decide)), test_same ht (h 1 (by decide)), test_same ht (h 2 (by decide)),
    test_same ht (h 3 (by decide)), test_same ht (h 4 (by decide)), test_same ht (h 5 (by decide))]
theorem last_less {s : Vals} {y : Kp × Kq} (h3 : element σ 3 = 0) (h5 : element σ 5 = 0) : entryTest s y (o - γ) = entryTest s y o := by
  simp only [entryTest, test_same ht h3, test_same ht h5]
variable (hK : cut (2944, 1280) K = K) (hx : x (o - γ) = x o - c • K)
include hK hx
theorem key_less {mo : Kp × Kq → OutputShares → Vals} (h0 : element σ 0 = 0) (h1 : element σ 1 = combineBy r (shareBlock K))
    (hm : mo r (o - γ) = mo r o) : entryKey x mo r (o - γ) = entryKey x mo r o := by
  have e : combineBy r (shareBlock (x o - c • K)) = combineBy r (shareBlock (x o)) - up c * combineBy r (shareBlock K) := by
    rw [← weighedBy_mul, ← weighedBy_sub]; exact congrArg _ (funext fun b => by rw [recordAt_sub, recordAt_smul])
  rw [entryKey, entryKey, hx, hm, test_same ht h0, test_less ht, h1, e, tagKey_sub, tagKey_smul, tagKey_share hK, mul_zero, sub_zero,
    sub_sub_sub_cancel_right]
theorem gap_less {s l : Vals} (h0 : element σ 0 = 0) (h2 : element σ 2 = 0) (h4 : element σ 4 = element l 0 * element σ 1) :
    entryGap x s r l (o - γ) = entryGap x s r l o := by
  have e : tagAt (x o - c • K) = tagAt (x o) := funext fun b => by rw [tagAt_sub, tagAt_smul, tagAt_share hK, mul_zero, sub_zero]
  simp only [entryGap, hx, e, test_same ht h0, test_same ht h2, test_less ht 1, test_less ht 4, h4]
  exact congrArg narrow (by ring)
end
theorem cat_cut (n : ℕ × ℕ) (x y : Vals) : cat n (cut n x) y = cat n x y := by
  funext k; simp only [cat, cut]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
theorem fit_less (ht : γ .tagTest = c • σ) (hm : cut (5912, 2608) (γ .keyMask) = c • K)
    (h : fitSum (5960, 2704) r (cat (5912, 2608) K σ) = 0) : fitSum (5960, 2704) r (cat (5912, 2608) ((o - γ) .keyMask) ((o - γ) .tagTest)) =
      fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest)) := by
  rw [(lin_handFit r).map_sub, ← cat_cut _ (γ .keyMask), hm, ht, cat_smul, ← fitSumL_apply _ _ (c • _), map_smul, fitSumL_apply, h, smul_zero, sub_zero]
theorem keyLin_gap (s : Vals) (hg : γ .macKeys = 0) :
    keyTaggedLin s γ = cut (2944, 1280) fun n => ((γ .key n).1, (γ .tieMask n).2) := by
  have e : keyWithMasks γ = cut (2944, 1280) fun n => ((γ .key n).1, (γ .tieMask n).2) := by
    rw [keyWithMasks, hg]; funext k; simp only [cat, cut]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
  have k : tagKey (keyWithMasks γ) = 0 := tagKey_share (by rw [e, cut_cut]; rfl)
  simp only [keyTaggedLin, k, mul_zero, byCoef_zero, cat_zero, add_zero]
  rw [e, cut_cut]; rfl

def spot (k : ℕ) (x : Kp × Kq) : Vals := cat (8 * k, 16 * k) 0 (narrow x)
theorem spot_fst (k : ℕ) (x : Kp × Kq) {i : ℕ} (h : i / 8 ≠ k) : (spot k x i).1 = 0 := by
  simp only [spot, cat, narrow]; split_ifs
  · rfl
  · exact dif_neg (by omega)
theorem spot_snd (k : ℕ) (x : Kp × Kq) {i : ℕ} (h : i / 16 ≠ k) : (spot k x i).2 = 0 := by
  simp only [spot, cat, narrow]; split_ifs
  · rfl
  · exact dif_neg (by omega)
theorem element_spot (k j : ℕ) (x : Kp × Kq) : element (spot k x) j = if j = k then x else 0 := by
  split_ifs with e
  · rw [e, element, spot, skip_cat, wide_narrow]
  · rw [element, ← wide_cut (n := (8, 16)) le_rfl le_rfl, ← wide_zero]
    refine congrArg _ (funext fun i => Prod.ext ?_ ?_) <;> simp only [cut, skip] <;> split_ifs
    exacts [spot_fst _ _ (by omega), rfl, spot_snd _ _ (by omega), rfl]
theorem only_add (p : ℕ → Prop × Prop) (u v : Vals) : only p (u + v) = only p u + only p v := by
  funext i; refine Prod.ext ?_ ?_ <;> simp only [only, cut, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp
theorem only_spot {p : ℕ → Prop × Prop} {k : ℕ} (hk : k < 8) (h : (p k).1 ∧ (p k).2) (x : Kp × Kq) : only p (spot k x) = spot k x := by
  funext i; refine Prod.ext ?_ ?_ <;> simp only [only, cut] <;> split_ifs with a b
  · rfl
  · exact (spot_fst _ _ fun e => b (e ▸ h.1)).symm
  · exact (spot_fst _ _ (by omega)).symm
  · rfl
  · exact (spot_snd _ _ fun e => b (e ▸ h.2)).symm
  · exact (spot_snd _ _ (by omega)).symm
theorem only_nth (p : ℕ → Prop × Prop) (u : Fin 128 → Twin) (δ : Vals) :
    only p (nth (u + fun k : Fin 128 => δ k)) = only p (nth u) + only p δ := by
  rw [← only_add]
  funext i; refine Prod.ext ?_ ?_ <;> simp only [only, cut] <;> split_ifs with a b <;> first
    | rfl
    | (have : i < 128 := by omega
       rw [Pi.add_apply, nth_eq, nth_eq, dif_pos this, dif_pos this]; rfl)
theorem cat_cat (n m : ℕ × ℕ) (y : Vals) : cat n 0 (cat m 0 y) = cat (n.1 + m.1, n.2 + m.2) 0 y := by
  funext i; refine Prod.ext ?_ ?_ <;> simp only [cat, Nat.sub_sub] <;> split_ifs <;> first | rfl | omega
theorem fit_spot (β : Kp × Kq) : fitSum (5960, 2704) r (cat (5912, 2608) 0 (spot 6 β)) = narrow β := by
  have e : cat (5912, 2608) 0 (spot 6 β) = cat (5960, 2704) 0 (narrow β) := cat_cat (5912, 2608) (48, 96) _
  have z (n : ℕ × ℕ) : fitSum n r (cat n 0 (narrow β)) = narrow β := by
    rw [fitSum, skip_cat, wide_narrow, sum_eq_zero fun k hk => by simp [cat, mem_range.1 hk],
      sum_eq_zero fun k hk => by simp [cat, mem_range.1 hk]]
    exact congrArg narrow (add_zero _)
  rw [e, z]
theorem fit_add (x y y' : Vals) : fitSum (5960, 2704) r (cat (5912, 2608) x (y + y')) =
    fitSum (5960, 2704) r (cat (5912, 2608) x y) + fitSum (5960, 2704) r (cat (5912, 2608) 0 y') := by
  rw [← fitSumL_apply, ← fitSumL_apply, ← fitSumL_apply, ← map_add, ← cat_add, add_zero]

def picks (hand : Prop) (k : ℕ) (d : Prop × Prop) : Vals → Vals := let p (n : ℕ) := if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k
  only fun n => (p n ∧ (k = 5 → d.1), p n ∧ (k = 5 → d.2))
def kept (hand : Prop) (k : ℕ) (r : Kp × Kq) (u : Vals) : Vals :=
  if hand ∧ k ≠ 3 then u - cat (48, 96) 0 (fitSum (5960, 2704) r (cat (5912, 2608) 0 u)) else u
theorem kept_add (hand : Prop) (k : ℕ) (u v : Vals) : kept hand k r (u + v) = kept hand k r u + kept hand k r v := by
  unfold kept; split_ifs
  · rw [fit_add, ← zero_add (0 : Vals), cat_add, zero_add]; abel
  · rfl
theorem element_kept (hand : Prop) (k : ℕ) (u : Vals) {n : ℕ} (h : hand → n ≠ 6) : element (kept hand k r u) n = element u n := by
  unfold kept; split_ifs with e
  · rw [element_sub, fitSum]
    exact (congrArg _ ((element_spot 6 n _).trans (if_neg (h e.1)))).trans (sub_zero _)
  · rfl
theorem mean_shift (hand : Prop) (k : ℕ) (d : Prop × Prop) (δ : Vals) (F : Vals → ℝ≥0∞) :
    avg (unif (Fin 128 → Twin)) (fun u => F (kept hand k r (picks hand k d (nth u)))) =
      avg (unif (Fin 128 → Twin)) fun u => F (kept hand k r (picks hand k d (nth u)) + kept hand k r (picks hand k d δ)) := by
  rw [← Up.mean_unif_add (fun k : Fin 128 => δ k)]
  exact congrArg _ (funext fun u => by rw [picks, only_nth, kept_add])
end MoulinHelped.Adaptive.UpTag
