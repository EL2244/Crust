import Potluck.BlackBox.V3Count
import Faest.Proof.CSMain
import Faest.Proof.Padm
/-! The theorems of `Potluck/Spec/BlackBoxV3.lean`; `resources` and `widthZeroIsV3` are in `V3Count.lean`. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (play realPlay epsIv)
variable {C : Ctx} {N : Nat} {q : Tag → Nat} {H₀ : Hash C.P.M} {g : C.Key → PK C.P → C.Mu → Rat}

theorem root_le {x y : Rat} (y0 : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := Rat.not_lt.1 fun lt => by
  have := Rat.mul_pos (a := x - y) (b := x + y) (by grind) (by grind); grind

theorem fail_small (hP : Ctx.ParamsOK C.P) (h : (1 - C.padm) ^ 2 ^ 32 ≤ (1 / 2) ^ 4096) {M : Nat} (hM : M ≤ 2 ^ C.P.lam) :
    (M + 1) * epsFail C ≤ unit C := by
  have p0 : 0 ≤ 1 - C.padm := by have : C.padm ≤ 1 := avg_le fun _ => ind_le_one _; clear h; grind
  have sq (x : Rat) {a b : Nat} (e : a = b + b) : x ^ a = x ^ b * x ^ b := by rw [e, Lean.Grind.Semiring.pow_add]
  rw [sq _ (a := 2 ^ 32) (b := 2 ^ 31) (by decide), sq _ (a := 4096) (b := 2048) (by decide)] at h
  have d0 := Rat.pow_nonneg (n := 2 ^ 31) p0
  have big : 7 * C.P.lam + 129 ≤ 2048 := by have := hP.lam_le; omega
  rw [epsFail]
  generalize (1 - C.padm) ^ 2 ^ 31 = δ at h d0
  generalize 2048 = n at h big
  replace h := root_le (Rat.pow_nonneg (by decide +kernel)) h
  have c : (M + 1) * card (Start C) * 2 ^ (2 * C.P.lam) ≤ 2 ^ n := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show M + 1 ≤ 2 ^ (C.P.lam + 1) by
      have := Nat.two_pow_pos C.P.lam; rw [Nat.pow_succ]; omega))) ?_
    simp only [card_prod, card_bitVec, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have one (n : Nat) : ((2 ^ n : Nat) : Rat) * (1 / 2) ^ n = 1 := by
    clear sq c h big hM
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul]
      generalize ((2 ^ n : Nat) : Rat) = a at ih; generalize (1 / 2 : Rat) ^ n = b at ih; grind
  have u : ((2 ^ (2 * C.P.lam) : Nat) : Rat) * unit C = 1 := by
    rw [← div_unit, Rat.natCast_pow, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (cast_le c d0) (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg)) (unit_nonneg (C := C))
  rwa [one, Rat.natCast_mul, Rat.mul_assoc _ _ δ, Rat.mul_comm _ δ, Rat.mul_assoc, Rat.mul_assoc, u, Rat.mul_one, Rat.one_mul,
    Rat.natCast_mul, Rat.mul_assoc, Rat.natCast_add] at this

theorem stem_le (hg : StemBound C H₀ g) (H k pk st) :
    avg (fun x => ind (stem C (presigOf (labelled H₀ H) k pk x) = st)) ≤ g k pk (ev H (C.label pk)) := by
  have l : Like (labelled H₀ H) (withLabel C H₀ (ev H (C.label pk))) := Like.trans (fun _ _ h => ite_eq_right h) (like_withLabel _)
  rw [l.presig (ev_withLabel ..).symm, avg_prod]
  simpa only [probWith_eq_val, Ctx.freshPresig, bind_eq, pure_eq, val_bind, val_bits, val_det _ (fixed_preSign ..), val_pure, beq_iff_eq,
    presigOf] using hg k pk (ev H (C.label pk)) st

theorem forgery_abstract [NeZero N] (hC : C.OK) (hg : StemBound C H₀ g) (hN : N ≤ 2 ^ 63) {A} (hA : C.PreBounded A q N 0) {e m M : Nat}
    (hm : ∀ pk st, (A pk).AtMost (asksStem C st) m) (hM : m < M * 2 ^ (31 + e)) (hx : (M + 1) * epsFail C ≤ unit C) :
    prob5 H₀ (C.preGame true A) ≤ M * prob5 H₀ (wideSufGame C e (wideForger C e M N A)) + eps0 C g q N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := M) (by rintro rfl; simp at hM)
  have eq B : wideSufGame C e B = C.keyGen.bind fun kp => ((B kp.2).simulate (wideOracles C e kp.1 kp.2) []).bind (wideJudge e kp.2) := by
    unfold wideJudge; simp only [wideSufGame, bind_eq, pure_eq]
  rw [preGame_eq, eq]
  refine by_label H₀ fun k pk H hk => ?_
  have hs := stem_le hg H k pk
  generalize labelled H₀ H = H₁ at hs
  have un {n} (f : Fin (n + 1) → Prog C.O Bool) : ex (mixed H₁ (renamed (swapLabel C pk) (.unif n f))) yes =
      avg fun w => ex (mixed H₁ (renamed (swapLabel C pk) (f w))) yes := wp_unif ..
  dsimp only
  rw [wideForger, simulate_unif, unif_bind, un]
  refine Rat.le_trans (start hC hA (Nat.le_refl N) H₁ true k pk)
    (core hC.params hN hA hs hx e (fun r => Wins k r.1) (window e M H₁ pk) _ fun w H hf => ?_)
  rw [val_renamed, val_bind]
  refine reduce_ok hC hk hf (fun _ => expect_nonneg _ fun _ => ind_nonneg _) fun P σ s h1 h2 => ?_
  refine (((game2_fits P σ).and (game2_tried hA (hm pk) P σ)).and (play_any ..)).mono ?_
  rintro ⟨o, n, l⟩ ⟨⟨a, b⟩, c1, c2, c3⟩ fine ⟨w1, w2⟩
  exact forge_ok hC hk hf.finds (H₀ := H₁) (fun q (h : _ = _) => by simp [merge, h]) h1 h2 fine w1 (congrArg Fin.val w2) c1 c2 c3 (a fine.2.1)
    fun st => Nat.le_trans (b st) hM

/-! ### Key recovery -/

def keyBody (A : C.PreForger) (k : C.Key) (pk : PK C.P) : Prog C.O Bool :=
  ((A pk).simulate (C.preOracles k pk) {}).bind fun r => .pure (C.validKey pk (ofBits _ r.1.1))

def HasKey (k : C.Key) (pk : PK C.P) (o : Single.Outcome C) : Prop := C.validKey pk (ofBits _ o.msg) = true ∨ k ∈ o.guesses

open Single Single.Detach in
theorem key_detach (hC : C.OK) {A qs} (hA : C.PreBounded A q qs 0) (k pk) {c : Cache C.P.M} (hc : ∀ e ∈ c, isRandom e.1.tag = false) :
    wp (keyBody A k pk) c (fun r => yes r.1) ≤ wp (realPlay C true A k pk) c (fun r => ind (HasKey k pk r.1)) + epsIv C q qs := by
  simp only [keyBody, HasKey, realPlay, play, bind_eq, pure_eq, lift_bind, lift_pure, Detach.lift_viaRO, lift_simulate,
    Detach.lift_serve, wp_bind, wp_pure, wp_const]
  refine Rat.le_trans (sim_le (F := fun r => ind (C.validKey pk (ofBits _ r.1.1.1) = true ∨ k ∈ r.1.2.guesses))
    hC.params (fun _ => ind_le_one _) (fun _ => ind_nonneg _) (fun r hr => by rw [ind_true (Or.inr hr)]; exact Rat.le_refl)
    (fun _ _ _ _ _ _ _ _ => ind_mono Or.inl) qs (A pk) qs [] {} {} c c (hA pk).2.1 (by simp)
    ⟨fun _ _ => rfl, fun _ _ => lookup_eq_none_iff'.2 fun _ h => (nomatch hc _ h), fun _ _ h => by cases h⟩
    ⟨rfl, fun _ h => (nomatch h), fun _ => by simp⟩ rfl) ?_
  · rw [← wp_const ((A pk).simulate (Detach.ideal k pk) {}) c (epsIv C q qs), ← wp_add]
    refine wp_mono_on (run_count .H7 (ideal_H7 ((hA pk).1 .H7) _) c) fun r hr => ?_
    have h0 : count .H7 c = 0 := List.countP_eq_zero.2 fun e he h => by
      have := hc e he; rw [of_decide_eq_true h] at this; cases this
    rw [h0] at hr
    have h1 : (seeds r.2).length ≤ q .H7 := by simpa [seeds, count, List.countP_eq_length_filter] using hr
    simp only [pay, lsum_nil, Rat.add_zero]
    refine Rat.add_le_add_left.2 ?_
    rw [epsIv, Rat.div_def, Rat.mul_assoc, ← Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left
      (div_le_div_right' (Detach.two_pow_nonneg _) (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 h1))) Rat.natCast_nonneg

theorem key_start [NeZero N] (hC : C.OK) {A} (hA : C.PreBounded A q N 0) (H₀ k pk) : ex (mixed H₀ (keyBody A k pk)) yes ≤
    (avg fun v : Fin N → Seeds C => ex (pooled H₀ true A k pk v) fun r => ind (HasKey k pk r.1)) + epsIv C q N := by
  rw [← (mean_mixed H₀ (realPlay C true A k pk) fun o => ind (HasKey k pk o)).eq
    (Mean.avg fun v : Fin N → Seeds C => mean_ex (pooled H₀ true A k pk v) fun r => ind (HasKey k pk r.1))
    fun H => by simp only [val_realPlay (N := N) hA (Nat.le_refl N), val_pooled, presigOf_merge],
    ex_mixed H₀ (List.subset_append_left (Transfer.queries (keyBody A k pk)) (Transfer.queries (realPlay C true A k pk))),
    ex_mixed H₀ (List.subset_append_right (Transfer.queries (keyBody A k pk)) (Transfer.queries (realPlay C true A k pk)))]
  refine key_detach hC hA k pk fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  simpa using (List.mem_filter.1 hx).2

theorem key_abstract [NeZero N] (hC : C.OK) (hg : StemBound C H₀ g) (hN : N ≤ 2 ^ 63) {A} (hA : C.PreBounded (asForger C A) q N 0) (e)
    (hx : ((0 + 1 : Nat) + 1) * epsFail C ≤ unit C) :
    prob5 H₀ (keyGame C A) ≤ prob5 H₀ (wideKeyGame C e (keyFinder C e N A)) + eps0 C g q N := by
  have e1 : keyGame C A = C.keyGen.bind fun kp => keyBody (asForger C A) kp.1 kp.2 := by
    simp only [keyGame, keyBody, asForger, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', ofBits_toBits]
  have e2 B : wideKeyGame C e B = C.keyGen.bind fun kp =>
      ((B kp.2).simulate (wideOracles C e kp.1 kp.2) []).bind fun r => .pure (C.validKey kp.2 r.1) := by
    simp only [wideKeyGame, bind_eq, pure_eq]
  have one (x : Rat) : x = (0 + 1 : Nat) * x := by simp
  rw [one (prob5 H₀ (wideKeyGame ..)), e1, e2]
  refine by_label H₀ fun k pk H hk => ?_
  have hs := stem_le hg H k pk
  generalize labelled H₀ H = H₁ at hs
  dsimp only
  rw [← avg_const (α := Fin (0 + 1)) (ex (mixed H₁ (renamed _ _)) yes)]
  refine Rat.le_trans (key_start hC hA H₁ k pk) (core hC.params hN hA hs hx e (fun r => HasKey k pk r.1) (fun _ => 0) _ fun w H hf => ?_)
  rw [val_renamed, val_bind, keyFinder, show w.val = 0 by omega]
  refine reduce_ok hC hk hf (fun _ => ind_nonneg _) fun P σ s _ _ => all_of_forall (fun r _ h => ?_) _
  simp only [val_pure, result]
  refine ind_true ?_
  cases f : (ofBits _ r.1.msg :: r.1.guesses).find? (C.validKey pk) with
  | some x => exact List.find?_some f
  | none =>
    have := List.find?_eq_none.1 f
    exact (h.1.elim (this _ List.mem_cons_self) fun m => this k (List.mem_cons_of_mem _ m) hk).elim

theorem forgeryTransfers : ForgeryTransfers := fun s T b hT _ _ hg _ _ _ hN _ _ hA _ _ hm h1 h2 =>
  forgery_abstract (faest_OK s T b hT) hg hN hA hm h1 (fail_small (faest_OK s T b hT).params (padm_pow_le s T b) h2)

theorem keyRecoveryTransfers : KeyRecoveryTransfers := fun s T b hT _ _ hg e _ _ hN _ _ hA =>
  key_abstract (faest_OK s T b hT) hg hN hA e (fail_small (faest_OK s T b hT).params (padm_pow_le s T b) (Nat.two_pow_pos _))

end Faest.BlackBox.V3
