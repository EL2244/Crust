import MoulinHelped.Live.Attempt
import MoulinHelped.Live.Accept
import MoulinHelped.Live.Gap
import Moulin.Live.Proof.Join
import Common.Ladder.Proof.Ring
/-! # One honest attempt: the proof -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Finset Real Moulin.Proof MoulinHelped.Correct MoulinMajority.IdealSigner Classical Shared.Games
open Moulin (Fp)
open Moulin.Live (answers reach gapReach Wide)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] Common.sampleInBall

/-! ## No pick, or the test refuses -/
theorem first_passes {c : Fin 16 → Fin 256 → ℤ} {j : Fin 16} (h : first c = some j) : Moulin.Proof.Filter (c j) := by
  simpa using List.find?_some h
theorem first_none {c : Fin 16 → Fin 256 → ℤ} (h : first c = none) (j : Fin 16) : ¬ Moulin.Filter (c j) := by
  have : ¬ Moulin.Proof.Filter (c j) := by simpa using List.find?_eq_none.1 h j (List.mem_finRange j)
  exact this
/-- No challenge passes, or the test refuses the first that does. -/
def Refused (k : Pair) (i : Fin 4) (z : BlockDraw) (o' : Fin 16 → Out) : Prop :=
  ∀ j, first (fun j => sampleInBall (o' j)) = some j → ¬ AcceptedAt k (sampleInBall (o' j)) i z
theorem not_le_of {α : Type} (p : PMF α) (E : α → Prop) (a : .ofReal 0.588 ≤ mean p fun x => ind (E x)) :
    mean p (fun x => ind ¬ E x) ≤ .ofReal 0.412 := by
  have : ENNReal.ofReal 0.588 + mean p (fun x => ind ¬ E x) ≤ .ofReal 0.588 + .ofReal 0.412 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (add_le_add a le_rfl).trans ((mean_ind_add_not p E).trans (by norm_num)).le
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 this
theorem refused_le {k : Pair} (hk : Passes Class.c32.row k) (i : Fin 4) :
    mean (unif BlockDraw) (fun z => mean answers fun o' => ind (Refused k i z o')) ≤ .ofReal 0.6178 := by
  rw [mean_comm]
  have one (o' : Fin 16 → Out) : mean (unif BlockDraw) (fun z => ind (Refused k i z o')) ≤
      .ofReal 0.412 + .ofReal 0.588 * ind (∀ j, ¬ Moulin.Filter (sampleInBall (o' j))) := by
    cases h : first fun j => sampleInBall (o' j) with
    | none =>
      rw [ind_pos (first_none h), mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (mean_ind_le_one _ _).trans_eq (by norm_num)
    | some j =>
      have sub (z : BlockDraw) : ind (Refused k i z o') ≤ ind ¬ AcceptedAt k (sampleInBall (o' j)) i z := ind_mono fun r => r j h
      refine le_add_right ((mean_mono _ fun z _ => sub z).trans ?_)
      exact not_le_of (unif BlockDraw) (fun z => AcceptedAt k (sampleInBall (o' j)) i z) (acceptsOften k hk (o' j) (first_passes (c := fun j => sampleInBall (o' j)) h) i)
  refine (mean_mono _ fun o' _ => one o').trans ?_
  rw [mean_add, mean_const, mean_mul]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl Moulin.Live.noPick)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## The two tails -/
theorem long_le {D : PMF (Vec 5 ℤ)} {S slack : ℝ} (j : Fin 4) (hS : S ^ 2 ≤ (12500 * Moulin.P) ^ 2) (hs : slack ≤ 140261)
    (hD : Moulin.Live.Proxied D S) : Moulin.Live.longChanceWith 5 D slack 524092 j ≤ .ofReal (5120 / 2 ^ 21) := by
  have hP := Moulin.Live.P_real
  refine (Moulin.Live.longTailWith 5 D S slack 524092 (78 / 1000000) j (by norm_num) (by norm_num) hD).trans
    (ENNReal.ofReal_le_ofReal ?_)
  unfold Moulin.Live.tailBound
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := Moulin.Live.spreadAt_values
  have hb : Moulin.Live.sourceBound (78 / 1000000 * (1 + 1 / Moulin.P) / (2 * (5 : ℕ))) ≤ 1 + 12774 / 10 ^ 7 := by
    refine (Moulin.Live.sourceBound_le fun n hn => ?_).trans (add_le_add le_rfl ?_)
    · rw [hP]; simp only [mem_range] at hn; interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
    · simp only [hP, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num [Nat.choose]
  have h0 := Moulin.Live.sourceBound_nonneg (78 / 1000000 * (1 + 1 / Moulin.P) / (2 * (5 : ℕ)))
  generalize Moulin.Live.sourceBound _ = b at hb h0 ⊢
  have h1 : b ^ 11264 ≤ exp (11264 * (12774 / 10 ^ 7)) := by
    calc b ^ 11264 ≤ exp (12774 / 10 ^ 7) ^ 11264 := pow_le_pow_left₀ h0 (by linarith [add_one_le_exp (12774 / 10 ^ 7 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  generalize b ^ 11264 = W at h1 ⊢
  have h2 : (78 / 1000000 : ℝ) ^ 2 * S ^ 2 / (2 * Moulin.P ^ 2) ≤ 476 / 1000 := by
    rw [div_le_iff₀ (by rw [hP]; norm_num)]; nlinarith [sq_nonneg (Moulin.P : ℝ)]
  have h21 : exp (-(21 * Real.log 2)) = 1 / 2 ^ 21 := by
    rw [exp_neg, show (21 : ℝ) * Real.log 2 = Real.log (2 ^ 21) by rw [Real.log_pow]; norm_num, exp_log (by norm_num)]; norm_num
  calc _ ≤ 5120 * exp (-(78 / 1000000 * (524092 - slack))) * exp (11264 * (12774 / 10 ^ 7)) * exp (476 / 1000) := by gcongr
    _ = 5120 * exp (-(78 / 1000000 * ((524092 : ℝ) - slack)) + 11264 * (12774 / 10 ^ 7) + 476 / 1000) := by
        rw [exp_add, exp_add]; ring
    _ ≤ 5120 * exp (-(21 * Real.log 2)) := by gcongr; nlinarith [Real.log_two_lt_d9]
    _ = _ := by rw [h21]; ring
theorem wide_le {D : PMF (Vec 6 ℤ)} {S : ℝ} {u : Vec 6 ℤ} (j : Fin 4) (hS : S ^ 2 ≤ (2000 * Moulin.P) ^ 2)
    (hD : Moulin.Live.ProxiedSecond D S) (hu : ∀ k, |(u k : ℝ)| ≤ 4100) : Moulin.Live.gapChancePicked 20 D 100 239418 u j ≤ 1 / 2 ^ 18 :=
  Moulin.Live.picked_le (by positivity) (Moulin.Live.gapPicked _ _ _ _ _ _) (Moulin.Live.gap_at 20 (by norm_num) (21 / 100000) (by norm_num)
    (5784 / 10 ^ 7) 239418 2000 36 (by
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := Moulin.Live.spreadAt_values
      intro n hn; rw [Moulin.Live.P_real]; simp only [mem_range] at hn
      interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num) (by
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := Moulin.Live.spreadAt_values
      simp only [Moulin.Live.P_real, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
      norm_num [Nat.choose]) (by norm_num) j hS le_rfl hD hu) (by norm_num)
theorem chain_one : chainSq Class.c32.row.d1 = 203628792493850032499573406542345 := by unfold chainSq; decide +kernel
theorem chain_two : chainSq Class.c32.row.d2 = 5104205954745656676432343402469 := by unfold chainSq; decide +kernel
theorem first_proxy {ψ : Past G} (h : ψ.Ok) :
    (√((ψ.t.f + 1) * dev ψ.t.roundingRow.d1 ^ 2) ⊔ dev ψ.t.row.d1) ^ 2 ≤ (12500 * Moulin.P) ^ 2 := by
  obtain ⟨hrow, f1, f63, -, r1, -⟩ := h
  have hn := (narrowChains ψ.t.f (mem_Icc.2 ⟨f1, f63⟩) _ (List.mem_cons_self ..)).2
  rw [chain_one] at hn
  have h2 : (1000 : ℝ) * ((ψ.t.f + 1) * chainSq (narrowChain ψ.t.f Class.c32.row.d1)) ≤ 1004 * 203628792493850032499573406542345 := by
    exact_mod_cast hn
  rcases max_cases √((ψ.t.f + 1) * dev ψ.t.roundingRow.d1 ^ 2) (dev ψ.t.row.d1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · rw [Real.sq_sqrt (by positivity), r1, hrow, dev_sq, Moulin.Live.P_real]; nlinarith
  · rw [hrow, dev_sq, chain_one, Moulin.Live.P_real]; norm_num
theorem second_proxy {ψ : Past G} (h : ψ.Ok) : √(dev ψ.t.row.d2 ^ 2 +
    √((ψ.t.f + 1) * dev ψ.t.roundingRow.d2 ^ 2 - dev ψ.t.row.d2 ^ 2) ^ 2) ^ 2 ≤ (2000 * Moulin.P) ^ 2 := by
  obtain ⟨hrow, f1, f63, -, -, r2, -⟩ := h
  have hn := narrowChains ψ.t.f (mem_Icc.2 ⟨f1, f63⟩) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [chain_two] at hn
  have h1 : (5104205954745656676432343402469 : ℝ) ≤ (ψ.t.f + 1) * chainSq (narrowChain ψ.t.f Class.c32.row.d2) := by
    exact_mod_cast hn.1
  have h2 : (1000 : ℝ) * ((ψ.t.f + 1) * chainSq (narrowChain ψ.t.f Class.c32.row.d2)) ≤ 1004 * 5104205954745656676432343402469 := by
    exact_mod_cast hn.2
  rw [Real.sq_sqrt (by positivity), r2, hrow, dev_sq, dev_sq, chain_two, Real.sq_sqrt (by push_cast; nlinarith), Moulin.Live.P_real]
  push_cast; nlinarith

/-! ## From the tails to the bounds -/
/-- The offset over the integers. -/
def offsetInt (k : Fin 8192) : Vec 5 ℤ := fun p =>
  let mono (e : ℕ) : ℤ := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (k % 512) else if p.divNat = 1 then mono (k / 512) else 0
theorem offset_eq (k : Fin 8192) : offset k = modq (offsetInt k) := by
  funext p; simp only [offset, offsetInt, modq]; split_ifs <;> simp
theorem offsetInt_le (k : Fin 8192) (p) : |offsetInt k p| ≤ 1 := by
  simp only [offsetInt]; split_ifs <;> simp
theorem abs_add_div {a b : ℤ} {c : ℝ} (h : |(b : ℝ)| ≤ c * Moulin.P) : |((a + b : ℤ) : ℝ)| / Moulin.P ≤ |(a : ℝ)| / Moulin.P + c := by
  have hP : (0 : ℝ) < Moulin.P := by rw [Moulin.Live.P_real]; norm_num
  rw [div_add' _ _ _ hP.ne', div_le_div_iff_of_pos_right hP, Int.cast_add]
  linarith [abs_add_le (a : ℝ) b]
theorem response_short {ψ : Past G} (h : ψ.Ok) {k : Pair} (hk : InRange k) (β : Block) (i : Fin 4) (δ : Pair) (n : Fin 8192) (o : Out)
    (hr : ¬ ∃ c, 524092 ≤ reach 5 (ψ.t.f + 140198) ((Moulin.Block.nonce β i).1 c) (δ.1 c)) :
    size (centred ((ψ.y (slice (Block.nonce β) i) δ).1 + offset n + scale (sampleInBall o) (modq k.1))) < 524288 - 196 := by
  obtain ⟨hrow, -, -, card, -, -, lifts, t1, -⟩ := h
  obtain ⟨y, ey, near, -⟩ := lifts β i δ
  rw [ey, offset_eq, ← modq_scale, ← modq_add, ← modq_add]
  rw [hrow, card, nonce_eq] at near
  refine Moulin.Live.join 5 (2 * ψ.t.f + 1) (Moulin.Block.nonce β i).1 y.1 (δ + ψ.rest).1 _ _ (by norm_num) (fun c => ?_) (offsetInt_le n)
    ((Ladder.size_scale_int o k.1).trans (by have := hk.1; omega)) fun c => ?_
  · have := near c; push_cast at this ⊢; exact this
  · have a := not_le.1 (not_exists.1 hr c)
    have b := abs_add_div (a := δ.1 c) (t1 c)
    unfold reach at a ⊢
    simp only [Prod.fst_add, Pi.add_apply]
    push_cast at a b ⊢; linarith
theorem gap_short {ψ : Past G} (h : ψ.Ok) (A : Mat) (k : Pair) (β : Block) (i : Fin 4) (δ : Pair) (c : Fin 256 → ℤ)
    (hr : ¬ Wide 20 100 239418 (k.2 - Correct.low (image A k)) i β δ.2 c) :
    size (centred (gap A k c (ψ.y (slice (Block.nonce β) i) δ).2)) ≤ 261118 := by
  obtain ⟨hrow, -, f63, card, -, -, lifts, -, t2, -⟩ := h
  obtain ⟨y, ey, -, near⟩ := lifts β i δ
  rw [ey]
  rw [hrow, card, nonce_eq] at near
  have hd : 12 * dev Class.c32.row.d2 ≤ 21720 * Moulin.P := by
    refine (pow_le_pow_iff_left₀ (by unfold dev Moulin.Sampler.spread; positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, dev_sq, chain_two, Moulin.Live.P_real]; norm_num
  refine Moulin.Live.gapJoin 20 261118 (ψ.t.f + 1) (Moulin.Block.nonce β i).2 y.2 (δ + ψ.rest).2 _ _ c (fun j => ?_) fun j => ?_
  · have := near j
    have e : (((2 * ψ.t.f + 1 + 1 : ℕ) : ℝ)) / 2 = ψ.t.f + 1 := by push_cast; ring
    rw [e] at this; exact this
  · have a := not_le.1 (not_exists.1 hr j)
    have b := abs_add_div (a := δ.2 j) ((t2 j).trans hd)
    have : (ψ.t.f : ℝ) ≤ 63 := by exact_mod_cast f63
    unfold gapReach at a ⊢
    simp only [Prod.snd_add, Pi.add_apply]
    push_cast at a b ⊢; linarith

theorem oneAttempt : OneAttempt := fun G ψ rho A k i ok hk hp => by
  let L (z : BlockDraw) (δ : Pair) : Prop := ∃ c, 524092 ≤ reach 5 (ψ.t.f + 140198) ((Moulin.Block.nonce z.1 i).1 c) (δ.1 c)
  let W (z : BlockDraw) (δ : Pair) (o' : Fin 16 → Out) : Prop :=
    ∃ j, Wide 20 100 239418 (k.2 - Correct.low (image A k)) i z.1 δ.2 (sampleInBall (o' j))
  have point (z : BlockDraw) (δ : Pair) (o o' : Fin 16 → Out) : let y := ψ.y (slice (Block.nonce z.1) i) δ
      let q := pickFrom A (digitsOf A y) o o'
      ind (¬ ∃ p ∈ q, AcceptedAt k p.c i z ∧ Short A k y p (signatureOf rho A k y p)) ≤
        (ind (Refused k i z o') + ind (L z δ) + ind (W z δ o')) + ind (∃ p ∈ q, 55 < KeyOnly.weight (signatureOf rho A k y p).h) := by
    intro y q
    refine (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl)) le_rfl))
    by_contra no
    simp only [not_or] at no
    obtain ⟨⟨⟨r, l⟩, w⟩, hints⟩ := no
    obtain ⟨j, r⟩ := not_forall.1 r
    obtain ⟨hj, acc⟩ := Classical.not_imp.1 r
    have hq : (⟨least Class.c32.row A (digitsOf A y) j, take 48 (o j), sampleInBall (o' j)⟩ : Pick) ∈ q := by
      simp only [q, pickFrom, hj, Option.map_some, Option.mem_def]
    exact h ⟨_, hq, not_not.1 acc, response_short ok hk z.1 i δ _ (o' j) l, gap_short ok A k z.1 i δ _ fun x => w ⟨j, x⟩,
      not_lt.1 fun x => hints ⟨_, hq, x⟩⟩
  have long : mean (unif BlockDraw) (fun z => mean ψ.t.blurred fun δ => ind (L z δ)) ≤ .ofReal (5120 / 2 ^ 21) := by
    have f63 : (ψ.t.f : ℝ) ≤ 63 := by exact_mod_cast ok.2.2.1
    refine le_trans (le_of_eq ?_) (long_le (slack := ψ.t.f + 140198) i (first_proxy ok) (by linarith) (blurredProxy G ψ.t ok.1))
    unfold Moulin.Live.longChanceWith Moulin.Live.drawnWith
    simp only [mean_unif_prod, mean_bind', mean_pure', mean_map, L, mean_const]
  have wide : mean (unif BlockDraw) (fun z => mean ψ.t.blurred fun δ => mean answers fun o' => ind (W z δ o')) ≤ 1 / 2 ^ 18 := by
    refine le_trans (le_of_eq ?_) (wide_le i (second_proxy ok) (blurred_snd ψ.t) (key_part_le hk (image A k)))
    unfold Moulin.Live.gapChancePicked Moulin.Live.gapDrawn
    simp only [mean_unif_prod, mean_bind', mean_pure', mean_map, W, mean_const]
  unfold Past.fails Past.hints Past.mean
  refine (mean_mono _ fun z _ => mean_mono _ fun δ _ => mean_mono _ fun o _ => mean_mono _ fun o' _ => point z δ o o').trans ?_
  simp only [mean_add, mean_const]
  refine add_le_add ((add_le_add (add_le_add (refused_le hp i) long) wide).trans ?_) le_rfl
  have e : (1 / 2 ^ 18 : ℝ≥0∞) = .ofReal (1 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## A case of the premise on hints -/
theorem bucket_small {x : Fq} (h : x.valMinAbs.natAbs ≤ 261118) :
    ((((((2 ^ (14 + 1) * x.val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) + 512).val / 1024 : ℕ) : ZMod 16) = 0 := by
  have hq : q = 8380417 := rfl
  have hx : x.val < 8380417 := ZMod.val_lt x
  have e : ((((2 ^ (14 + 1) * x.val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) + 512).val = ((2 ^ (14 + 1) * x.val + q) / (2 * q) + 512) % 2 ^ 14 := by
    rw [← ZMod.val_natCast]; push_cast; rfl
  rw [ZMod.valMinAbs_def_pos] at h
  have : ((2 ^ (14 + 1) * x.val + q) / (2 * q) + 512) % 2 ^ 14 / 1024 = 0 := by
    clear e
    generalize ZMod.val x = v at h hx ⊢
    rw [hq] at h ⊢
    have hv : v ≤ 261118 ∨ 8119299 ≤ v := by split_ifs at h <;> omega
    have hf : (2 ^ (14 + 1) * v + 8380417) / (2 * 8380417) ≤ 511 ∨ 15872 ≤ (2 ^ (14 + 1) * v + 8380417) / (2 * 8380417) ∧
        (2 ^ (14 + 1) * v + 8380417) / (2 * 8380417) ≤ 16384 := by omega
    generalize (2 ^ (14 + 1) * v + 8380417) / (2 * 8380417) = f at hf ⊢
    omega
  rw [e, this]; rfl
theorem no_hint (rho : Rho) (y : Both Fq) (p : Pick) (h : size (centred (gap 0 0 p.c y.2)) ≤ 261118) :
    KeyOnly.weight (signatureOf rho 0 0 y p).h = 0 := by
  have hq : q / (2 * q) = 0 := Nat.div_eq_of_lt (by norm_num [q])
  have hg : gap 0 0 p.c y.2 = y.2 := by
    funext i; simp [Correct.gap, Correct.low_form, Common.image, Mat.app, ringMul, scale, modq, modpm]
  rw [hg] at h
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)
  have b := bucket_small (x := y.2 i) ((Finset.le_sup (f := fun i => (centred y.2 i).natAbs) (mem_univ i)).trans h)
  simp only [signatureOf, assemble, recomputed, digitsOf, moved, bucket, ne_eq]
  refine fun hh => of_decide_eq_true hh (Eq.trans ?_ (Eq.trans b.symm ?_))
  · simp [Common.image, Mat.app, ringMul, scale, modq, high_form, modpm, useHint_form, decompose_form]
  · simp [enc', Mat.app, ringMul, rot, scale, column, hq]
theorem hints_zero {ψ : Past G} (ok : ψ.Ok) (rho : Rho) (β : Block) (i : Fin 4) (δ : Pair) (wt : Digits) (o o' : Fin 16 → Out)
    (h : ∃ p ∈ pickFrom 0 wt o o', 55 < KeyOnly.weight (signatureOf rho 0 0 (ψ.y (slice (Block.nonce β) i) δ) p).h) :
    ∃ j, Wide 20 100 239418 ((0 : Pair).2 - Correct.low (image 0 0)) i β δ.2 (sampleInBall (o' j)) := by
  obtain ⟨p, hp, many⟩ := h
  obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 hp
  have hc : p.c = sampleInBall (o' j) := by rw [← e]
  by_contra w
  have := no_hint rho (ψ.y (slice (Block.nonce β) i) δ) p (gap_short ok 0 0 β i δ p.c fun x => w ⟨j, hc ▸ x⟩)
  omega
/-- At the matrix 0 and the key 0 a hint needs a wide gap, so the premise holds there with 2^-18. -/
theorem hintsFitAt_zero : HintsFitAt (1 / 2 ^ 18) 0 0 := fun G ψ rho i ok => by
  have zero : InRange 0 := by simp [InRange, size]
  refine le_trans ?_ (wide_le i (second_proxy ok) (blurred_snd ψ.t) (key_part_le zero (image 0 0)))
  have step : ψ.hints rho 0 0 i ≤ mean (unif BlockDraw) fun z => mean ψ.t.blurred fun δ => mean answers fun _ => mean answers fun o' =>
      ind (∃ j, Wide 20 100 239418 ((0 : Pair).2 - Correct.low (image 0 0)) i z.1 δ.2 (sampleInBall (o' j))) := by
    unfold Past.hints Past.mean
    exact mean_mono _ fun z _ => mean_mono _ fun δ _ => mean_mono _ fun o _ => mean_mono _ fun o' _ =>
      ind_mono (hints_zero ok rho z.1 i δ _ o o')
  refine step.trans_eq ?_
  unfold Moulin.Live.gapChancePicked Moulin.Live.gapDrawn
  simp only [mean_unif_prod, mean_bind', mean_pure', mean_map, mean_const]
end MoulinHelped.Live
