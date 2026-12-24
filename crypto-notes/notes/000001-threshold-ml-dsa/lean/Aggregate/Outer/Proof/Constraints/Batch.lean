import Aggregate.Outer.Proof.Constraints.Rows
import Aggregate.Outer.Proof.Opening.Complete
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
  [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4)

theorem pass_nonneg (gv : ℕ) : 0 ≤ pass gv := by unfold pass; positivity

theorem powG_three : powG 3 = 16 := by decide
theorem powG_four : powG 4 = 16 := by decide

omit [CharP E 2] in
theorem div_le_line {a b : ℕ} (hab : a ≤ b) {gv : ℕ} {κ : ℚ}
    (h : (b : ℚ) / Fintype.card E * pass gv ≤ κ) : (a : ℚ) / Fintype.card E * pass gv ≤ κ :=
  le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) card_pos.le) (pass_nonneg gv)) h

def RowBad (W : ℕ → K) (τ : ℕ → E) (ρ : E) (k : ℕ) (st : E × (ℕ → E)) : Prop :=
  st.1 ≠ S.rowSum W τ ρ k st.2 ∨ ∃ u < 2 ^ k, S.ext W 3 (Sys.mixPt k u st.2) ≠ 0

omit [Algebra K E] [IsScalarTower K E E4] [CharP E 2] in
theorem round_bad {W : ℕ → K} {τ : ℕ → E} {ρ : E} {k d : ℕ} (hd : 1 ≤ d) {st : E × (ℕ → E)}
    (h : RowBad S W τ ρ (k + 1) st) {H : E → E} (hH : IsPoly d H)
    (hT : IsPoly d fun r => S.rowSum W τ ρ k (Function.update st.2 k r))
    (hne : (∀ r, H r = S.rowSum W τ ρ k (Function.update st.2 k r)) →
      st.1 = S.rowSum W τ ρ (k + 1) st.2) :
    chance {r : E | ¬ RowBad S W τ ρ k (H r, Function.update st.2 k r)} ≤
      (d : ℚ) / Fintype.card E := by
  rcases h with h | h
  · obtain ⟨p, hp, e⟩ := hH
    obtain ⟨p', hp', e'⟩ := hT
    have h0 : p - p' ≠ 0 := fun h0 => h (hne fun r => by
      have := congrArg (eval r) h0
      rwa [eval_sub, e, e', eval_zero, sub_eq_zero] at this)
    refine le_trans (chance_mono fun r hr => ?_)
      (chance_roots _ h0 ((natDegree_sub_le _ _).trans (max_le hp hp')))
    simp only [Set.mem_ofPred_eq, RowBad, not_or, not_not] at hr
    simp only [Set.mem_ofPred_eq, eval_sub, e, e', hr.1, sub_self]
  · refine le_trans (chance_mono fun r hr => ?_)
      (chance_of_ncard _ ((ext_zero_subsingleton S W k st.2 h).trans hd))
    simp only [Set.mem_ofPred_eq, RowBad, not_or, not_exists, not_and, not_not] at hr
    exact hr.2

omit [Fintype E] [CharP E 2] in
theorem isPoly_hi (a b c t : E) : IsPoly 2 fun r => a + r * (r + 1) * c + (r + t) * b := by
  convert IsPoly.quad (a + t * b) (c + b) c using 2 with r
  ring

omit [Fintype E] [CharP E 2] in
theorem isPoly_lo (a b c d : E) : IsPoly 3 fun r => a + r * b + r ^ 2 * c + r ^ 3 * d :=
  ⟨C a + C b * X + C c * X ^ 2 + C d * X ^ 3, by compute_degree, fun r => by simp; ring⟩

omit [Algebra K E] [IsScalarTower K E E4] in
theorem rows_doomed {κ : ℚ} (hL : S.Lines (Fintype.card E) κ) (W : ℕ → K) (τ : ℕ → E) (ρ : E) :
    ∀ (k : ℕ) (st : E × (ℕ → E)), RowBad S W τ ρ k st →
      Doomed (ENNReal.ofReal κ) (fun st' => ¬ RowBad S W τ ρ 0 st') (rowRounds τ k st)
  | 0, st, h => by simpa [rowRounds] using h
  | k + 1, st, h => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum S W τ ρ k st.2
    have hs := rowSum_succ S W τ ρ k st.2
    unfold rowRounds
    split_ifs at hT hs ⊢ with hk
    · intro c
      refine doomed_ground_of (by rw [powG_three]; norm_num) _
        (round_bad S (by norm_num) h (isPoly_hi st.1 c.1 c.2 (τ k)) hT fun e => ?_)
        (div_le_line (b := 3) (by norm_num) (by exact_mod_cast hL.2.1))
        fun r hr => rows_doomed hL W τ ρ k _ (not_not.1 hr)
      rw [hs, ← e, ← e]
      linear_combination (-(τ k * st.1 + τ k * c.2 + τ k * (1 + τ k) * c.1)) * h2
    · intro c
      refine doomed_ground_of (by rw [powG_four]; norm_num) _
        (round_bad S (by norm_num) h (isPoly_lo c.1 (st.1 + c.2.1 + c.2.2) c.2.1 c.2.2) hT
          fun e => ?_)
        (div_le_line (b := 4) (by norm_num) (by exact_mod_cast hL.2.2.1))
        fun r hr => rows_doomed hL W τ ρ k _ (not_not.1 hr)
      rw [hs, ← e, ← e]
      linear_combination (-(c.1 + c.2.1 + c.2.2)) * h2

noncomputable def gap6 (g₁ : E) (g : Fin 4 → E4) (g₃ : ℕ → E) (p : ℕ → E) : E :=
  g₁ + p (3 + S.ly.sl) * ∑ j : Fin 4, eqv 2 p j * S.lam (p 2) (g j) +
    p (3 + (S.ly.sl + 1)) * ∑ i ∈ range (2 ^ S.ly.sl), eqv S.ly.sl (drop 3 p) i * g₃ i

omit [Fintype E] [CharP E 2] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] in
theorem aff_gap6 (g₁ : E) (g : Fin 4 → E4) (g₃ : ℕ → E) :
    AffOn (Set.Iio (S.ly.sl + 5)) (gap6 S g₁ g g₃) := by
  refine ((AffOn.const _ g₁).add (((AffOn.coord _).mul (aff_gapSum S g) ?_).mono ?_)).add
    (((AffOn.coord _).mul (AffOn.sum _ fun i _ =>
      ((AffOn.eqv S.ly.sl i).drop 3).mul_const (g₃ i)) ?_).mono ?_)
  · refine Set.disjoint_singleton_left.2 ?_
    simp only [Set.mem_Iio]; omega
  · intro b
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]; omega
  · refine Set.disjoint_singleton_left.2 ?_
    simp only [Set.mem_Ico]; omega
  · intro b
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico, Set.mem_singleton_iff]; omega

omit [Fintype E] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] in
theorem exists_gap6_ne (hS : S.Ok) {g₁ : E} {g : Fin 4 → E4} {g₃ : ℕ → E}
    (h : g₁ ≠ 0 ∨ (∃ j, g j ≠ 0) ∨ ∃ i < 2 ^ S.ly.sl, g₃ i ≠ 0) : ∃ p, gap6 S g₁ g g₃ p ≠ 0 := by
  by_cases h1 : g₁ = 0
  swap
  · exact ⟨0, by simpa [gap6] using h1⟩
  rcases h.resolve_left (not_not.2 h1) with h | ⟨i, hi, h⟩
  · obtain ⟨p, hp⟩ := exists_gapSum_ne S hS h
    refine ⟨fun b => if b < 3 then p b else if b = 3 + S.ly.sl then 1 else 0, ?_⟩
    have e := (aff_gapSum S g).reads
      (fun b => if b < 3 then p b else if b = 3 + S.ly.sl then 1 else 0) p
      fun b hb => if_pos hb
    unfold gap6
    rw [e, h1]
    simpa using hp
  · refine ⟨fun b => if b = 3 + (S.ly.sl + 1) then 1 else bitsOf i (b - 3), ?_⟩
    have e : ∀ y, eqv S.ly.sl (drop 3 fun b => if b = 3 + (S.ly.sl + 1) then (1 : E)
        else bitsOf i (b - 3)) y = eqv S.ly.sl (bitsOf i) y :=
      eqv_congr fun b hb => by
        simp only [drop]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
    unfold gap6
    simp only [e, sum_eqv_bits hi, h1]
    simpa [bitsOf, testBit_low hi] using h

omit [Fintype E] in
theorem gap6_eq (hS : Lay S) (W : ℕ → K) (δ rp rx : ℕ → E) (s : Fin 64 → E) (v : E4 × E4 × E4)
    (p : ℕ → E) :
    S.valueOf W (S.om0 δ rp rx p (p 2) (drop 3 p) (drop 3 p S.ly.sl) (drop 3 p (S.ly.sl + 1))) +
      (S.switchClaim δ s + drop 3 p S.ly.sl * S.rowClaim p (p 2) v +
        drop 3 p (S.ly.sl + 1) * S.stClaim (drop 3 p)) =
      gap6 S (S.switchClaim δ s + S.valueOf W (S.switchWeight δ rp)) (S.gaps W rx v)
        (stGap S W) p := by
  unfold gap6
  rw [← row_gap S hS, ← st_gap S hS]
  simp only [Sys.valueOf, Sys.om0, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, drop]
  ring

omit [Fintype E] [Algebra K E4] [IsScalarTower K E E4] in
theorem stGap_eq_zero {W : ℕ → K} {i : ℕ} : stGap S W i = 0 ↔
    W (S.ly.phys (S.ly.top - 2 ^ S.ly.sl + i)) = S.stmt.getD i 0 := by
  rw [stGap, CharTwo.add_eq_zero, (algebraMap K E).injective.eq_iff, eq_comm]

noncomputable def tail (δ τ rp : ℕ → E) (ρ : E) (s : Fin 64 → E) (st : E × (ℕ → E)) :
    Prot (E × ((ℕ → E) → E)) :=
  send (E4 × E4 × E4) fun v =>
  check (wl τ st.2 * S.lam ρ (v.1 * v.2.1 + v.2.2) = st.1) <|
  ground S.gm (Fin (S.ly.sl + 5) → E) fun d' =>
  ret (S.switchClaim δ s + drop 3 (pt0 d') S.ly.sl * S.rowClaim (pt0 d') (pt0 d' 2) v +
      drop 3 (pt0 d') (S.ly.sl + 1) * S.stClaim (drop 3 (pt0 d')),
    S.om0 δ rp st.2 (pt0 d') (pt0 d' 2) (drop 3 (pt0 d')) (drop 3 (pt0 d') S.ly.sl)
      (drop 3 (pt0 d') (S.ly.sl + 1)))

omit [CharP E 2] [Algebra K E4] [IsScalarTower K E E4] in
theorem steps456_eq (rp : ℕ → E) (s : Fin 64 → E) : S.steps456 rp s =
    ground (powG (S.ly.m + 7)) (Fin (S.ly.m + 7) → E) fun d =>
      (rowRounds (drop 6 (pt0 d)) S.ly.m (0, drop 6 (pt0 d))).bind
        (tail S (pt0 d) (drop 6 (pt0 d)) rp (drop 6 (pt0 d) S.ly.m) s) := rfl

theorem tail_doomed (hS : S.Ok) {κ : ℚ} (hL : S.Lines (Fintype.card E) κ) (W : ℕ → K)
    (δ τ rp : ℕ → E) (ρ : E) (s : Fin 64 → E) (st : E × (ℕ → E))
    (h : S.switchClaim δ s + S.valueOf W (S.switchWeight δ rp) ≠ 0 ∨
      (∃ i < 2 ^ S.ly.sl, stGap S W i ≠ 0) ∨ RowBad S W τ ρ 0 st) :
    Doomed (ENNReal.ofReal κ) (fun o => S.valueOf W o.2 = o.1) (tail S δ τ rp ρ s st) := by
  have : CharP E4 2 := charP_of_injective_algebraMap (algebraMap E E4).injective 2
  intro v
  refine doomed_check.2 fun hc => ?_
  have hne : S.switchClaim δ s + S.valueOf W (S.switchWeight δ rp) ≠ 0 ∨
      (∃ j, S.gaps W st.2 v j ≠ 0) ∨ ∃ i < 2 ^ S.ly.sl, stGap S W i ≠ 0 := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_)
      by_contra hg
      push Not at hg
      have h0 : v.1 = S.ext W 0 st.2 := CharTwo.add_eq_zero.1 (hg 0)
      have h1 : v.2.1 = S.ext W 1 st.2 := CharTwo.add_eq_zero.1 (hg 1)
      have h2 : v.2.2 = S.ext W 2 st.2 := CharTwo.add_eq_zero.1 (hg 2)
      have h3 : S.ext W 3 st.2 = 0 := by simpa [Sys.gaps] using hg 3
      rcases h with h | ⟨u, -, h⟩
      · exact h (by rw [rowSum_zero, ← h0, ← h1, ← h2, hc])
      · exact h (by rw [mixPt_zero, h3])
  refine doomed_ground_of hS.2.2.2.2.2.2.2.2.2.1 _
    (chance_zero (aff_gap6 S _ _ _) (exists_gap6_ne S hS hne)) hL.2.2.2 fun d hd => ?_
  refine doomed_ret.2 fun ht => hd ?_
  simp only [Set.mem_ofPred_eq]
  rw [← gap6_eq S (lay_of_ok hS)]
  exact CharTwo.add_eq_zero.2 ht

theorem batch (hS : S.Ok) {κ : ℚ} (hL : S.Lines (Fintype.card E) κ) (W : ℕ → K) (rp : ℕ → E)
    (s : Fin 64 → E) (h : ¬ Slices S.β S.ly.mu W rp s ∨ ¬ S.Items1to4 W) :
    Doomed (ENNReal.ofReal κ) (fun o => S.valueOf W o.2 = o.1) (S.steps456 rp s) := by
  have hg : powG (S.ly.m + 7) % 64 ≤ 56 :=
    (Nat.mod_le _ _).trans hS.2.2.2.2.2.2.2.2.2.2
  have hempty : chance (∅ : Set (Fin (S.ly.m + 7) → E)) ≤
      ((S.ly.m + 7 : ℕ) : ℚ) / Fintype.card E := by
    simp only [chance, Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
  rw [steps456_eq]
  rcases h with h | h
  · refine doomed_ground_of hg _ (chance_zero (n := S.ly.m + 7)
      ((aff_switchClaim S (fun z => s z + slice S W rp z)).mono (Set.Iio_subset_Iio (by omega)))
      (exists_switchClaim_ne S (gap_ne_of_not_slices S h))) hL.1 fun d hd => ?_
    refine Doomed.bind (fun st _ => tail_doomed S hS hL W _ _ _ _ _ _ (Or.inl ?_))
      (doomed_of_false _ _)
    rw [switch_gap]; exact hd
  by_cases h12 : S.Items12 W
  swap
  · obtain ⟨p, hp⟩ := exists_rowTotal_ne' S hS h12
    refine doomed_ground_of hg _ (chance_zero (n := S.ly.m + 7)
      (((aff_rowTotal S W).drop 6).mono fun b hb => ?_) ⟨fun k => p (k - 6), ?_⟩) hL.1
      fun d hd => ?_
    · have := hb.2; simp only [Set.mem_Iio]; omega
    · have e : drop 6 (fun k => p (k - 6)) = p := by funext k; simp [drop]
      rwa [e]
    · refine Doomed.bind (fun st hst => tail_doomed S hS hL W _ _ _ _ _ _
        (Or.inr (Or.inr (not_not.1 hst)))) (rows_doomed S hL W _ _ _ _ (Or.inl ?_))
      rw [rowSum_top]; exact fun e => hd e.symm
  by_cases h3 : ∀ x < 2 ^ S.ly.m, S.MW W 3 x = 0
  swap
  · push Not at h3
    obtain ⟨x, hx, h3⟩ := h3
    refine doomed_ground_of hg ∅ hempty hL.1 fun d _ => ?_
    refine Doomed.bind (fun st hst => tail_doomed S hS hL W _ _ _ _ _ _
      (Or.inr (Or.inr (not_not.1 hst)))) (rows_doomed S hL W _ _ _ _ (Or.inr ⟨x, hx, ?_⟩))
    rwa [ext_bits S W 3 hx fun b hb => by simp [Sys.mixPt, hb]]
  · have h4 : ∃ i < 2 ^ S.ly.sl, stGap S W i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h ⟨h12, h3, fun i hi => (stGap_eq_zero S).1 (hc i hi)⟩
    refine doomed_ground_of hg ∅ hempty hL.1 fun d _ => ?_
    exact Doomed.bind (fun st _ => tail_doomed S hS hL W _ _ _ _ _ _ (Or.inr (Or.inl h4)))
      (doomed_of_false _ _)

theorem pass_anti {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 56) : pass b ≤ pass a := by
  unfold pass
  rw [Nat.div_eq_of_lt (show a < 64 by omega), Nat.div_eq_of_lt (show b < 64 by omega),
    Nat.mod_eq_of_lt (show a < 64 by omega), Nat.mod_eq_of_lt (show b < 64 by omega)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

omit [Fintype E] [CharP E 2] in
theorem IsPoly.coeffs {d : ℕ} {g : E → E} (h : IsPoly d g) :
    ∃ a : ℕ → E, ∀ r, g r = ∑ i ∈ range (d + 1), a i * r ^ i := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p.coeff, fun r => by rw [← e, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]⟩

omit [Algebra K E] [IsScalarTower K E E4] in
theorem rows_nd {ε : ℚ} (h0 : 0 ≤ ε) (hε : ε < pass 16) (W : ℕ → K) (τ : ℕ → E) (ρ : E) :
    ∀ (k : ℕ) (st : E × (ℕ → E)), st.1 = S.rowSum W τ ρ k st.2 →
      ¬ Doomed (ENNReal.ofReal ε) (fun st' => st'.1 = S.rowSum W τ ρ 0 st'.2) (rowRounds τ k st)
  | 0, st, h => by simpa [rowRounds] using h
  | k + 1, st, h => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum S W τ ρ k st.2
    have hs := rowSum_succ S W τ ρ k st.2
    unfold rowRounds
    split_ifs at hT hs ⊢ with hk
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine Complete.nd_send (a 1 + a 2, a 2) (Complete.nd_ground (by rw [powG_three]; norm_num)
        Set.univ h0 (by rw [powG_three, Complete.chance_univ, mul_one]; exact hε)
        fun r _ => rows_nd h0 hε W τ ρ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (τ k * a 0 + τ k * (a 1 + a 2) + r * a 2) * h2
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine Complete.nd_send (a 0, a 2, a 3) (Complete.nd_ground (by rw [powG_four]; norm_num)
        Set.univ h0 (by rw [powG_four, Complete.chance_univ, mul_one]; exact hε)
        fun r _ => rows_nd h0 hε W τ ρ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (r * (a 0 + a 2 + a 3)) * h2

theorem batch_nd (hS : Lay S) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε < pass (powG (S.ly.m + 7)))
    (h2 : ε < pass S.gm) {W : ℕ → K} (hW : S.Items1to4 W) {rp : ℕ → E} {s : Fin 64 → E}
    (hs : Slices S.β S.ly.mu W rp s) :
    ¬ Doomed (ENNReal.ofReal ε) (fun o => S.valueOf W o.2 = o.1) (S.steps456 rp s) := by
  have : CharP E4 2 := charP_of_injective_algebraMap (algebraMap E E4).injective 2
  have hg := hS.2.2.2.2.2.2.2.2.2.2
  have h16 : ε < pass 16 := h1.trans_le (pass_anti (by
    rw [← powG_four]
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 14) hg)
  rw [steps456_eq]
  refine Complete.nd_ground ((Nat.mod_le _ _).trans hg) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact h1) fun d _ => ?_
  refine Complete.nd_bind (fun st hst => ?_) (rows_nd S h0 h16 W _ (drop 6 (pt0 d) S.ly.m) _ _
    (by rw [rowSum_top, rowTotal_zero S hW.1]))
  refine Complete.nd_send (S.ext W 0 st.2, S.ext W 1 st.2, S.ext W 2 st.2)
    (Complete.nd_check (by rw [hst, rowSum_zero]) (Complete.nd_ground hS.2.2.2.2.2.2.2.2.2.1
      Set.univ h0 (by rw [Complete.chance_univ, mul_one]; exact h2) fun d' _ => ?_))
  refine fun hd => doomed_ret.1 hd (CharTwo.add_eq_zero.1 ?_)
  have e3 : S.ext W 3 st.2 = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hW.2.1 x (Finset.mem_range.1 hx), zero_mul]
  have eg : ∀ j, S.gaps W st.2 (S.ext W 0 st.2, S.ext W 1 st.2, S.ext W 2 st.2) j = 0 := by
    intro j
    fin_cases j
    · exact CharTwo.add_self_eq_zero _
    · exact CharTwo.add_self_eq_zero _
    · exact CharTwo.add_self_eq_zero _
    · simpa [Sys.gaps] using e3
  rw [gap6_eq S hS, gap6, show s = slice S W rp from funext hs, switch_true,
    CharTwo.add_self_eq_zero, Finset.sum_eq_zero (s := range _) fun i hi => by
      rw [(stGap_eq_zero S).2 (hW.2.2 i (Finset.mem_range.1 hi)), mul_zero]]
  simp [eg, lam_zero]

end Front

open Aggregate.Iop.Front

theorem front_batch : BatchStmt :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ W rp s hS hL h => batch S hS hL W rp s h

theorem front_front : FrontStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ _ _ S κ Item5 step3 W hS hL h3 hW
  by_cases h5 : Item5 W
  · exact Doomed.bind (fun o _ => (batch S hS hL W o.1 o.2
      (Or.inr fun h => hW ⟨h, h5⟩)).map fun _ h => h) (doomed_of_false _ _)
  · exact Doomed.bind (fun o ho => (batch S hS hL W o.1 o.2 (Or.inl ho)).map fun _ h => h) (h3 h5)

theorem front_complete : FrontCompleteStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ _ _ S ε step3 W hS hW h0 h1 h2 h3
  unfold Sys.front Prot.map
  refine Complete.nd_bind (fun o ho => Complete.nd_bind (fun c hc hd => ?_)
    (batch_nd S (lay_of_ok hS) h0 h1 h2 hW ho)) h3
  exact doomed_ret.1 hd hc

end Aggregate.Iop
