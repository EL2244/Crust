import Ml87.Glaze.Joined.Proof.Check.Listing
import Ml87.Glaze.Common.Tools.GaussMass
-- A copy of `Glaze.Joined.Proof.Check.Met` at the constants of ML-DSA-87.
/-! # A deal that passes all tests of the specification -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
open Centred (waves_cancel wave_zero)
variable {L : Line} {ρ : Row}

/-- A rest with one entry in each part. -/
def spike (a b : ℤ) : Pair := (Pi.single 0 a, Pi.single 0 b)
theorem poly_spike (a b : ℤ) (j : Fin 15) : polyOf (spike a b) j = Pi.single 0 (if j = 0 then a else if j = 7 then b else 0) := by
  funext k
  have := j.2
  simp only [polyOf, spike, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero]
  split_ifs <;> first | rfl | (exfalso; simp at *; omega)
theorem square_single (v : ℤ) : polyMul (Pi.single 0 v) (conjugate (Pi.single 0 v)) = (Pi.single 0 (v ^ 2) : Fin 256 → ℤ) := by
  rw [show conjugate (Pi.single 0 v) = Pi.single 0 v from funext fun k => by by_cases h : k = 0 <;> simp [conjugate, h]]
  exact funext fun t => by simp [polyMul, Pi.single_apply, sq]
/-- Step 1 on such a rest, and the one target of step 3. -/
def level (L : Line) (a b : ℤ) : ℤ :=
  (a ^ 2 * ((L.reduced 0).2 * 2 ^ 64)).tdiv ((L.reduced 0).1 * L.D ^ 2) + (b ^ 2 * ((L.reduced 1).2 * 2 ^ 64)).tdiv ((L.reduced 1).1 * L.D ^ 2)
def aim (L : Line) (g : ℤ) : ℤ := L.follow.scale / 2 ^ 20 * (max ((g * L.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
theorem gamma_spike (a b : ℤ) : L.gamma (spike a b) = Pi.single 0 (level L a b) := by
  funext t
  simp only [gamma, poly_spike, square_single, sum_filter, Fin.sum_univ_three]
  by_cases h : t = 0
  · subst h; simp [Fin.sum_univ_succ, Row.sort, level]
  · have : Fin.castLE (show 128 ≤ 256 by norm_num) t ≠ 0 := fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
    simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]
theorem spike_passes {a b : ℤ} (r : 0 ≤ room L (Pi.single 0 (level L a b))) (c0 : 0 ≤ aim L (level L a b) ∧ aim L (level L a b) ≤ 2 ^ 46)
    (fit : 60 * (aim L (level L a b) / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2) : (L.keyCheck (spike a b)).isSome := by
  rw [check_eq, gamma_spike]
  generalize level L a b = g at *
  have tg (z) : target L (Pi.single 0 g) z = aim L g := by
    rw [target, show atRoot (Pi.single 0 g) z = 2 ^ 48 * g by
      rw [atRoot, sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2, zero_mul]]; simp, Int.mul_ediv_cancel_left _ (by norm_num), aim]
  have z0 : ∑ t : Fin 128 with t ≠ 0, (Pi.single 0 g : Fin 128 → ℤ) t ^ 2 = 0 := sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2]; rfl
  generalize aim L g = c at tg c0 fit
  generalize (Pi.single 0 g : Fin 128 → ℤ) = G at *
  have ct {t} (z : t ≠ 0) : clipped L G t = 0 := by
    have a := waves_cancel z
    have b : |c * ∑ z, cosine t z| ≤ 2 ^ 46 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [clipped, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : clipped L G 0 = (128 * (c * 2 ^ 48) + 2 ^ 86) / 2 ^ 87 := by simp [clipped, tg, wave_zero]
  have ar (z) : atRoot (clipped L G) z = 2 ^ 48 * clipped L G 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by rw [ct (mem_filter.1 ht).2, zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ kappa L.toRow L.follow.scale G 0 ∧ kappa L.toRow L.follow.scale G 0 ≤ c / 2 ^ 32 + 2 := by
    simp only [kappa_eq, if_true, ar, tg, inf'_const, cz]; omega
  have kg : selfAdjoint (kappa L.toRow L.follow.scale G) = Pi.single 0 (kappa L.toRow L.follow.scale G 0) := funext fun i => by
    have z {t} (z : t ≠ 0) : kappa L.toRow L.follow.scale G t = 0 := by rw [kappa_eq, if_neg z, ct z]
    by_cases e : i = 0
    · subst e; rfl
    · have e' : i.val ≠ 0 := fun e' => e (Fin.ext e')
      rw [Pi.single_eq_of_ne e, selfAdjoint]
      split_ifs
      exacts [z fun h => e' (congrArg Fin.val h), rfl, neg_eq_zero.2 (z fun h => by have : 256 - i.val = 0 := congrArg Fin.val h; omega)]
  rw [kg, if_pos]
  · rfl
  generalize kappa L.toRow L.follow.scale G 0 = k at k0
  have kk := pow_le_pow_left₀ k0.1 k0.2 2
  have one (v : ℤ) : ∑ t : Fin 256, (Pi.single 0 v : Fin 256 → ℤ) t ^ 2 = v ^ 2 := by simp [Pi.single_apply]
  have two : polyMul (Pi.single 0 k) (Pi.single 0 k) = (Pi.single 0 (k ^ 2) : Fin 256 → ℤ) := funext fun t => by
    simp [polyMul, Pi.single_apply, sq]
  refine ⟨⟨r, by rw [z0]; simpa using r⟩, by rw [abs_le]; omega, ?_⟩
  rw [K3, two, one, one, sub_self, mul_zero]
  exact ⟨by omega, sq_nonneg _⟩

/-- The estimates of single parties in the deal, or its pieces at `T = N`, and the rest that they give. -/
def sizes (ρ : Row) : ℤ × ℤ := if ρ.T = ρ.N then (30, 22) else if ρ.width.1 < 1 then (if ρ.T = 7 then (-211, -145) else if ρ.T = 13 then (-444, -305) else (-606, -417))
  else if ρ.T = 7 then (-301, -213) else if ρ.T = 13 then (-634, -449) else (-866, -614)
def left (L : Line) (v : ℤ) : ℤ := if L.T = L.N then v else -((L.D * (beta L.toRow L.T' 1 0 * v) + 2 ^ 29) / 2 ^ 30)
def witness (ρ : Row) : Deal ρ := if ρ.T = ρ.N then ⟨fun _ => spike 30 22, 0⟩ else ⟨0, fun G => if #G = 1 then spike (sizes ρ).1 (sizes ρ).2 else 0⟩
theorem numbers : ∀ L ∈ lines, let a := left L (sizes L.toRow).1; let b := left L (sizes L.toRow).2; let g := level L a b
    0 ≤ 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * g ∧ (0 ≤ aim L g ∧ aim L g ≤ 2 ^ 46) ∧ 60 * (aim L g / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2 ∧
    (let v : ℤ := (List.lookup (L.T, L.N, L.T') [((7, 10, 7), 1856), ((13, 19, 13), 2246), ((13, 19, 19), 389), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000;
      256 * 7 * (⌊1000 * L.width.1⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ a ^ 2 ∧ 256 * 8 * (⌊1000 * L.width.2⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ b ^ 2) ∧
    if L.T = L.N then L.T' = L.N ∧ 0 < L.N ∧ L.N ≤ 17 ∧ L.D = 1 ∧ L.α₀ = none ∧ L.groups = [] ∧ 0 < L.piece L.width.1 ∧ 0 < L.piece L.width.2
    else 1 < L.m ∧ ∃ a ∈ L.groups[0]?, 0 < L.variance L.width.1 a ∧ 0 < L.variance L.width.2 a := by decide +kernel
theorem rest_witness (ne : ρ.T ≠ ρ.N) (m : 1 < ρ.m) (S : Finset (Party ρ)) {i} (r) (s : #S = (lineAt ρ r).T') (h : i ∈ S) :
    ((witness ρ).heldBy i).share S i - madeCut ρ S i ((witness ρ).heldBy i).estimate = spike (left (lineAt ρ r) (sizes ρ).1) (left (lineAt ρ r) (sizes ρ).2) := by
  have acc : ∑ G with i ∈ G ∧ #G < ρ.m, beta ρ #S #G (#(G ∩ S) - 1) • ((witness ρ).heldBy i).estimate G = beta ρ #S 1 0 • spike (sizes ρ).1 (sizes ρ).2 := by
    rw [sum_eq_single_of_mem {i} (by simpa using m)]
    · simp [Deal.heldBy, witness, h, ne]
    · intro G hG no
      have : #G ≠ 1 := fun e => by
        obtain ⟨j, rfl⟩ := card_eq_one.1 e
        exact no (by rw [mem_singleton.1 (mem_filter.1 hG).2.1])
      simp [Deal.heldBy, witness, this, ne]
  have ne' : (lineAt ρ r).T ≠ (lineAt ρ r).N := ne
  rw [show ((witness ρ).heldBy i).share S i = 0 by simp [Deal.share, Deal.heldBy, witness, ne], zero_sub, madeCut, acc, s]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [spike, left, e, ne'] <;> rfl
/-- At `T = N` a party misses exactly one set of `T - 1` parties. -/
theorem share_full (e : ρ.T = ρ.N) (D : ρ.D = 1) (x : Pair) (d : Deal ρ) (i : Party ρ) (hd : ∀ U : PieceSet ρ, i ∉ U.1 → d.piece U = x) : d.share univ i = x := by
  have c : #(univ.erase i) = ρ.T - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, e]
  rw [Deal.share, sum_eq_single_of_mem ⟨univ.erase i, c⟩ (by simp)]
  · rw [hd _ (by simp), D, show univ \ univ.erase i = {i} by ext j; simp]; simp
  · intro U hU no
    refine absurd (Subtype.ext (eq_of_subset_of_card_le (fun j hj => mem_erase.2 ⟨fun q : j = i => (mem_filter.1 hU).2 (by rwa [q] at hj), mem_univ _⟩) ?_)) no
    rw [U.2, c]
theorem wide_pos' {v : ℚ → ℚ} (v1 : 0 < v ρ.width.1) (v2 : 0 < v ρ.width.2) (x : Pair) : Game.wide ρ v x ≠ 0 := by
  rw [Game.wide, Gauss.gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast v1)).ne' ..).ne')
    (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast v2)).ne' ..).ne')
theorem witness_mem (ne : ρ.T ≠ ρ.N) (g : ∃ a ∈ ρ.groups[0]?, 0 < ρ.variance ρ.width.1 a ∧ 0 < ρ.variance ρ.width.2 a) : witness ρ ∈ (deal ρ).support := by
  obtain ⟨a, ha, v1, v2⟩ := g
  rw [witness, if_neg ne]
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_bind_iff ..).2 ⟨_, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => Centred.wide_zero ρ _
  · refine prod_ne_zero_iff.2 fun G _ => ?_
    by_cases e : #G = 1
    · have ne : G ≠ ∅ := fun z => by simp [z] at e
      have n : ρ.noise G = some a := by rw [Row.noise, if_neg ne, e]; exact ha
      rw [n, if_pos e]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, wide_pos' (by simpa [Row.var, n, ne] using v1) (by simpa [Row.var, n, ne] using v2) _, by simp; rfl⟩
    · rw [if_neg e]
      cases ρ.noise G with
      | none => exact (PMF.mem_support_pure_iff ..).2 rfl
      | some a => exact (PMF.mem_support_map_iff ..).2 ⟨0, Centred.wide_zero ρ _, by simp⟩
theorem witness_full (e : ρ.T = ρ.N) (a : ρ.α₀ = none) (g : ρ.groups = []) (v1 : 0 < ρ.piece ρ.width.1) (v2 : 0 < ρ.piece ρ.width.2) : witness ρ ∈ (deal ρ).support := by
  rw [witness, if_pos e]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, ?_, (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => wide_pos' v1 v2 _
  · refine prod_ne_zero_iff.2 fun G _ => ?_
    rw [show ρ.noise G = none by simp [Row.noise, a, g]]
    exact (PMF.mem_support_pure_iff ..).2 rfl
theorem spike_below {a b lo hi : ℤ} (h : lo ≤ 0 ∧ 0 < hi) (ha : a ∈ Set.Ico lo hi) (hb : b ∈ Set.Ico lo hi) :
    (∀ i, (spike a b).1 i ∈ Set.Ico lo hi) ∧ ∀ i, (spike a b).2 i ∈ Set.Ico lo hi := by
  constructor <;> intro i <;> by_cases e : i = 0 <;> simp_all [spike]
theorem testsMet : TestsMet := by
  intro ρ h L c heavy
  have n (r) := numbers _ (lineAt_mem h c r)
  suffices witness ρ ∈ (deal ρ).support ∧ (L.setting (madeCut ρ) (L.tests (madeCut ρ)) heavy).Δ.pass (witness ρ) from
    ⟨_, sound_of h c (mul_inv_cancel₀ (ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e) this.1 this.2)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))).ne')⟩
  have long {r x} (e : x = spike (left (lineAt ρ r) (sizes ρ).1) (left (lineAt ρ r) (sizes ρ).2)) : ((lineAt ρ r).keyCheck x).isSome ∧ (lineAt ρ r).Long x := by
    subst e
    exact ⟨spike_passes (n r).1 (n r).2.1 (n r).2.2.1, by
      have := (n r).2.2.2.1
      rw [show sizes (lineAt ρ r).toRow = sizes ρ from rfl] at this
      simpa [Line.Long, spike, Pi.single_apply] using this⟩
  by_cases e : ρ.T = ρ.N
  · have f (r) : (lineAt ρ r).T' = ρ.N ∧ 0 < ρ.N ∧ ρ.N ≤ 17 ∧ ρ.D = 1 ∧ ρ.α₀ = none ∧ ρ.groups = [] ∧ 0 < ρ.piece ρ.width.1 ∧ 0 < ρ.piece ρ.width.2 :=
      (if_pos (show (lineAt ρ r).T = (lineAt ρ r).N from e)).mp (n r).2.2.2.2
    obtain ⟨-, n0, n1, D, a, g, v1, v2⟩ := f 0
    have all {S : Finset (Party ρ)} {r} (s : #S = (lineAt ρ r).T') : S = univ := eq_univ_of_card _ (by rw [s, (f r).1, Fintype.card_fin])
    have rest (S r) (s : #S = (lineAt ρ r).T') (i) : ((witness ρ).heldBy i).share S i - madeCut ρ S i ((witness ρ).heldBy i).estimate =
        spike (left (lineAt ρ r) (sizes ρ).1) (left (lineAt ρ r) (sizes ρ).2) := by
      have e' : (lineAt ρ r).T = (lineAt ρ r).N := e
      rw [all s, share_full e D (spike 30 22) _ i fun U hU => by simp [Deal.heldBy, witness, e, hU],
        show ((witness ρ).heldBy i).estimate = 0 from funext fun G => by simp [Deal.heldBy, witness, e], left, left, if_pos e', if_pos e', sizes, if_pos e]
      exact sub_eq_self.2 (Prod.ext (funext fun k => by simp [madeCut]) (funext fun k => by simp [madeCut]))
    refine ⟨witness_full e a g v1 v2, fun S r s _ i _ => (long (rest S r s i)).1, fun S r s _ i _ => (long (rest S r s i)).2, fun S r s _ i _ => ?_, ?_, by simp [witness, e]⟩
    · rw [all s, share_full e D (spike 30 22) _ i fun U _ => by simp [witness, e]]
      exact spike_below (by norm_num) (by norm_num) (by norm_num)
    · have c : Fintype.card (PieceSet ρ) = ρ.N := by
        rw [Fintype.card_finset_len, Fintype.card_fin, e, ← Nat.choose_symm (Nat.sub_le ..), Nat.sub_sub_self n0, Nat.choose_one_right]
      rw [show (witness ρ).secret = spike (ρ.N * 30) (ρ.N * 22) by
        rw [Deal.secret, witness, if_pos e, sum_const, card_univ, c]
        exact Prod.ext (funext fun k => by by_cases z : k = 0 <;> simp [spike, z]) (funext fun k => by by_cases z : k = 0 <;> simp [spike, z])]
      exact spike_below (by norm_num) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · obtain ⟨m, g⟩ : 1 < ρ.m ∧ ∃ a ∈ ρ.groups[0]?, 0 < ρ.variance ρ.width.1 a ∧ 0 < ρ.variance ρ.width.2 a :=
      (if_neg (show ¬ (lineAt ρ 0).T = (lineAt ρ 0).N from e)).mp (n 0).2.2.2.2
    refine ⟨witness_mem e g, fun S r s _ i m' => (long (rest_witness e m S r s m')).1, fun S r s _ i m' => (long (rest_witness e m S r s m')).2, fun S r _ _ i _ => ?_, ?_, ?_⟩
    all_goals simp [Deal.share, Deal.secret, witness, e]

end Glaze.Game.Joined.Check
