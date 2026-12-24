import Pingo.Robust.Witness.LateRun
/-! # The design releases in the game with a late turn -/
noncomputable section
namespace Pingo.Robust.Witness.LateRun
open Common Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Honest.Toy (challenge)
open Witness.Design
open scoped ENNReal
variable {T : Test} {a : Turn T} {P : Naming a} {μ : PMF (T.Member → ZMod 512)} {N : Test.Counts} {κ : T.Known} {k : Key}
/-- In a design that meets the premises, the late run releases. -/
theorem late_of_meets (ha : 0 < N.a) (hs : 0 < N.s) {good n} (m : T.Meets good n) (g : good κ k) {B : P.Named} {ex e ω π v l} (hex : ex ∈ μ.support)
    (tw : T.Member → T.Twist) (hl : l ∈ T.crew (P.team B ex)) (hω : ω ∈ (T.toss (P.team B 0)).support) (pass : T.passes (P.team B ex) e ω challenge v π)
    (room : .ofReal n.k ^ #(T.crew (P.team B ex)) * (1 - (T.total (P.team B ex)).map (·.1) v) < 1) : ∃ y : T.Member → Pair,
    law (Prod.fst <$> (lateRun P B e tw l challenge π).serve (lateGame P μ N κ k) (((fun _ => none, 0), fun _ => none), [])) (fun _ => none)
      (some ex, some (∑ i ∈ T.crew (P.team B ex), turned (ex i) (y i) + shifted challenge k.2)) ≠ 0 := by
  let A := P.team B ex
  let c (i : T.crew A) := back (ex i) challenge
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (T.joint κ k A (tw ·) c).support, x.2.1 = v := by
    by_contra! no
    refine room.not_ge ((le_mean _ fun x hx => (ind_pos (no x hx)).ge).trans ?_)
    let ν : PMF ((T.crew A → Vec 6 Fq) × ℤ × Bool) := (indep fun _ => inside).bind fun w => (T.total A).map (w, ·)
    have le (x : _ × _) : (T.joint κ k A (tw ·) c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) x ≤ .ofReal n.k ^ #(T.crew A) * ν x := by
      refine (m.shown κ k g A _ c (fun i => (Proof.turns _).2.1 _ Honest.Toy.fit) x.1 x.2).trans_eq ?_
      rw [mul_assoc, ← indep_apply (fun _ : T.crew A => inside), ← mean_ind_eq ν, mean_bind]
      obtain ⟨w, b⟩ := x
      simp only [mean_map, Prod.mk.injEq, ind_and, mean_mul]
      rw [mean_mul_const, mean_ind_eq, mean_ind_eq]
    refine ((mean_map _ _ fun x => ind (x.2.1 ≠ v)).symm.trans_le (mean_law_le le _)).trans_eq (congrArg _ ?_)
    simp only [ν, mean_bind, mean_map, mean_const]
    rw [← mean_ind_eq, mean_map]
    exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm _ _).trans (mean_ind_add_not _ _))
  obtain ⟨u, hu, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain ⟨E, hE, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  have one (i : T.crew A) : ∃ x : (T.Latent × Pair) × ℤ × Bool, x.1 ∈ (T.draw κ k A i (tw i)).support ∧
      x.2 ∈ (T.score κ k A i x.1.1 (c i)).support ∧ (u i).2 = x.2.1 := by
    rw [PMF.mem_support_iff, indep_apply] at hu
    obtain ⟨d, hd, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 (prod_ne_zero_iff.1 hu i (mem_univ _))
    obtain ⟨n, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(d, n), hd, hn, congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)⟩
  choose x h1 h2 h3 using one
  let x' (i : T.Member) := x (if h : i ∈ T.crew A then ⟨i, h⟩ else ⟨l, hl⟩)
  have e' (i) (h : i ∈ T.crew A) : x' i = x ⟨i, h⟩ := congrArg x (dif_pos h)
  refine ⟨_, late_release (P := P) (d := fun i => (x' i).1) (n := fun i => (x' i).2) ha hs hex hl hω (fun i h => e' i h ▸ h1 ⟨i, h⟩)
    (fun i h => e' i h ▸ h2 ⟨i, h⟩) hE ?_⟩
  rwa [← sum_coe_sort, sum_congr rfl fun (i : T.crew A) _ => show (x' i).2.1 = (u i).2 by rw [e' i i.2, h3]]

/-- Witness: on the three rows with no corrupt party, the design releases in the game with a late turn, at each exponent vector that can occur. -/
theorem design_releases_late (Γ : Family) (h : Handed Γ) (some' : 0 < Γ.row.active) (hr : Γ.row ∈ rows)
    (R : Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))) {κ k} (g : Scores.Good Γ ∅ h κ k) {N : Test.Counts} (ha : 0 < N.a)
    (hs : 0 < N.s) {j n} (deep : Looped.Deep Γ.row j) (hn : 0 < n) (B : Team Γ) (μ : PMF (Party Γ → ZMod 512)) {xs} (hex : xs ∈ μ.support) (e tw) {l} (hl : l ∈ B.1) : ∃ y : Party Γ → Pair,
    law (Prod.fst <$> (lateRun (sets Γ ∅ h some' j n) B e tw l challenge 0).serve (lateGame (sets Γ ∅ h some' j n) μ N κ k) (((fun _ => none, 0), fun _ => none), [])) (fun _ => none)
      (some xs, some (∑ i ∈ B.1, turned (xs i) (y i) + shifted challenge k.2)) ≠ 0 := by
  obtain ⟨row, a17, v1, v2, x, hx, ex, l196⟩ := first_value _ hr
  obtain ⟨lacks, tails⟩ := Proof.Design.fromRotations Γ ∅ row (Nat.zero_le _) R
  obtain ⟨z1, z2⟩ := Bound.rowLack x hx
  have l196 : (x.2.lack3 : ℝ) ≤ 196 := by exact_mod_cast l196
  rw [ex] at z1 z2
  rw [Glaze.Proof.bits_lit, one_div, ← inv_pow] at z2
  have mt := Proof.Design.met Γ ∅ h some' _ 2 _ j n row (Nat.zero_le _) (z1.trans (le_add_of_nonneg_right (by positivity))) le_rfl (by norm_num)
    (by rw [Scores.rowTail]; positivity) lacks tails R.own deep hn
  let A : (test Γ ∅ h some' j n).Team := (B, xs)
  have crew : (test Γ ∅ h some' j n).crew ((sets Γ ∅ h some' j n).team B xs) = B.1 := sdiff_empty
  rw [← crew] at hl ⊢
  refine late_of_meets (P := sets Γ ∅ h some' j n) (π := 0) (ω := Classical.arbitrary _) (v := Γ.row.v0) ha hs mt.toMeets g hex tw hl (PMF.mem_support_uniformOfFintype _)
    ⟨by simp, ?_⟩ ?_
  · simp only [inter_empty, sum_empty, add_zero, Int.cast_natCast, Coin.Row.InWindow, ZMod.val_natCast_of_lt (show Γ.row.v0 < 2 ^ 13 by omega)]
    exact ⟨le_rfl, v2⟩
  have lack := lacks A.1 e (fun _ => challenge) fun _ => Honest.Toy.fit
  simp only [lackAt, Able, roof, ground, inter_empty, sum_empty, notMem_empty, false_imp_iff, imp_true_iff, if_true, mean_const] at lack
  have up := (ENNReal.ofReal_le_ofReal (geometric_ge v1)).trans ((Game.Looped.le_upsilonInf _ _ _).trans
    ((((Coin.Proof.lack Γ.row (honest ∅ A.1)).1 0 0).1 Γ.row.v0 (by simp) (by simpa using v2)).trans
      (add_le_add_right ((ENNReal.le_tsum _).trans (lack.trans (ENNReal.ofReal_le_ofReal (q := 1 / 10 ^ 5) (by linarith)))) _)))
  erw [show (test Γ ∅ h some' j n).total ((sets Γ ∅ h some' j n).team B xs) = _ from Scores.Proof.total_eq h some' A.1, Scores.Proof.map_fst_flaggedTotal]
  have low : 1 - Γ.row.upsilon (honest ∅ A.1) Γ.row.v0 ≤ .ofReal (1 - 9 / 10 ^ 5) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    refine tsub_le_tsub_left ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) up)) _
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have k2 : ENNReal.ofReal (figures Γ.row ((Scores.rowZ Γ.row + 2⁻¹ ^ 118) * Looped.price j n) 2 (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))).k ≤
      .ofReal (1 + 1 / 10 ^ 7) := ENNReal.ofReal_le_ofReal (by norm_num [figures, cutFactor, smoothFactor])
  refine (mul_le_mul' ((pow_le_pow_left' k2 _).trans (pow_le_pow_right' (ENNReal.one_le_ofReal.2 (by norm_num))
    (((mt.crews A).2).trans a17))) low).trans_lt ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  norm_num

end Pingo.Robust.Witness.LateRun
