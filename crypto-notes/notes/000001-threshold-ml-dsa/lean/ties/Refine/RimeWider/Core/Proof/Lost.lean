import Refine.RimeWider.Core.Proof.Met
import Common.Tools.Hybrid
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Many calls, at two costs -/
noncomputable section
namespace Refine.RampCore.Proof
open Classical Common Real
open Finset hiding image
open scoped ENNReal
open Refine.RimeWider (Row nine KeyCheck)

theorem two {Q α : Type} {R : Q → Type} {f f' : (x : Q) → PMF (R x)} {o : Q → Bool} {a : ℝ} (ha : 1 < a) {r s : ℝ≥0∞} (r1 : 1 ≤ r) (s1 : 1 ≤ s)
    (h : ∀ x, renyi a (f x) (f' x) ≤ if o x then r else s) (B : Prog Q R α) : ∀ N M, Law.Calls o B N → Law.Calls (!o ·) B M →
    renyi a (lawWith (fun x (_ : Unit) => (f x).map (·, ())) B ()) (lawWith (fun x (_ : Unit) => (f' x).map (·, ())) B ()) ≤ r ^ N * s ^ M := by
  induction B with
  | ret a' => intro N M _ _; rw [lawWith_ret, lawWith_ret, renyi_self ha]; exact one_le_mul (one_le_pow₀ r1) (one_le_pow₀ s1)
  | draw d k ih =>
    intro N M c c'
    rw [lawWith_draw, lawWith_draw]
    exact renyi_bind_right ha d fun b hb => ih b N M (c b hb) (c' b hb)
  | ask x k ih =>
    intro N M c c'
    rw [lawWith_ask, lawWith_ask]
    refine (renyi_bind_le_mul ha _ _ fun y _ => ih y.1 _ _ (c.2 y.1) (c'.2 y.1)).trans ((mul_le_mul_left ((renyi_map ha ..).trans (h x)) _).trans (le_of_eq ?_))
    have e := c.1; have e' := c'.1
    cases m : o x <;> simp only [m, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, Nat.sub_zero, if_true, Bool.false_eq_true, if_false] at e e' ⊢
    · obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring

set_option exponentiation.threshold 2000 in
theorem lost_of {ρ : Row} {A : Mat} {p c : ℝ} {a xi y l : ℕ} (h : ∀ o, AllLive.Filter (sampleInBall o) →
      (∀ r w, KeyCheck ρ r → renyi a ((tested ρ A (sampleInBall o) r w).map (·.2)) (MomentMatching.coin (.ofReal p)) ≤ 1 + 1 / 2 ^ 89) ∧
      ∀ g ∈ Icc (ρ.T - ρ.f) ρ.T, ∀ (r : Fin g → Pair) w s o', (∀ i, KeyCheck ρ (r i)) → ∑ i, r i = ρ.D • s + o' →
        renyi a (released ρ A (sampleInBall o) r w s) (target ρ A (sampleInBall o) g o' (∑ i, w i + scale (sampleInBall o) (image A s))) ≤
          1 + .ofReal (2 ^ (-(xi : ℝ) / 100)))
    (a2 : 2 ≤ a) (sum : xi + y = 6600) (c0 : 0 ≤ c) (hc : 2 ^ y ≤ c ^ 100) (few : ρ.T * ρ.K ≤ 2 ^ 11) (room : 0 ≤ (l : ℝ) / 100 - 192 / a)
    (fit : (c + 1 / 2 ^ 14) / a ≤ (l / 100 - 192 / a) * 0.6931471803) (B : Prog Ask Ask.Reply Bool)
    (c1 : Law.Calls Ask.isBit B (ρ.T * ρ.K * 2 ^ 64)) (c2 : Law.Calls (!·.isBit) B (2 ^ 66))
    (small : played (Ask.after ρ A p) B ≤ .ofReal (2 ^ (-192 : ℝ))) : played (Ask.before ρ A p) B ≤ .ofReal (2 ^ ((l : ℝ) / 100 - 192)) := by
  have a1 : (1 : ℝ) < a := by exact_mod_cast a2
  have a0 : (0 : ℝ) < a := by linarith
  set ξ : ℝ := 2 ^ (-(xi : ℝ) / 100) with hξ
  have ξ0 : 0 ≤ ξ := by positivity
  have grow {x : ℝ} (x0 : 0 ≤ x) : 1 + ENNReal.ofReal x ≤ .ofReal (exp x) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one x0]; exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp x])
  have one {x : ℝ} (x0 : 0 ≤ x) : 1 ≤ ENNReal.ofReal (exp x) := le_self_add.trans (grow x0)
  have k := two (f := Ask.before ρ A p) (f' := Ask.after ρ A p) a1 (one (x := 1 / 2 ^ 89) (by positivity)) (one ξ0) (fun x => ?_) B _ _ c1 c2
  · have many : (2 : ℝ) ^ 66 * ξ ≤ c := by
      refine (pow_le_pow_iff_left₀ (by positivity) c0 (n := 100) (by norm_num)).1 (le_of_eq_of_le ?_ hc)
      have : (xi : ℝ) + y = 6600 := by exact_mod_cast sum
      rw [hξ, ← rpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_add two_pos, ← rpow_mul zero_le_two]
      congr 1; push_cast; linarith
    have t : ((ρ.T * ρ.K : ℕ) : ℝ) ≤ 2 ^ 11 := by exact_mod_cast few
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_add] at k
    have k' := k.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ c + 1 / 2 ^ 14 by
      rw [Nat.cast_mul _ (2 ^ 64), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; linarith)))
    have e := toReal_apply_le_renyi a1 (exp_pos _).le k' (true, ())
    refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).2 (e.trans ?_)
    have i : 0 ≤ 1 - 1 / (a : ℝ) := by rw [sub_nonneg, div_le_one a0]; exact a1.le
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by positivity) small) i) (by positivity)).trans ?_
    rw [← exp_mul, ← rpow_mul zero_le_two, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_left log_two_gt_d9.le room
    have e1 : (c + 1 / 2 ^ 14) * (1 / (a : ℝ)) = (c + 1 / 2 ^ 14) / a := by ring
    have e2 : log 2 * (-192 * (1 - 1 / (a : ℝ))) = log 2 * (l / 100 - 192) - (l / 100 - 192 / a) * log 2 := by ring
    rw [e1, e2]; linarith
  unfold Ask.before
  split_ifs with fits m m
  · cases x with
    | bit o r w =>
      refine ((h o fits.1).1 r w fits.2).trans (le_of_eq_of_le ?_ (grow (by positivity)))
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    | sum => exact absurd m Bool.false_ne_true
  · cases x with
    | bit => exact absurd rfl m
    | sum o g r w s k => exact ((h o fits.1).2 g fits.2.1 r w s k fits.2.2.1 fits.2.2.2).trans (grow ξ0)
  · exact (renyi_self a1 _).le.trans (one (by positivity))
  · exact (renyi_self a1 _).le.trans (one ξ0)

set_option exponentiation.threshold 2000 in
theorem lost (h : Released) : Lost := by
  simp only [Released, nine, printed, List.take, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons] at h
  obtain ⟨⟨p1, -, h1⟩, ⟨p2, -, h2⟩, ⟨p3, -, h3⟩, ⟨p4, -, h4⟩, ⟨p5, -, h5⟩, -⟩ := h
  intro x hx
  simp only [nine, List.take, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨p1, fun A hA => lost_of (c := 26.6) (y := 473) (fun o ho => (h1 A o hA ho).1) (by decide) rfl (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨p2, fun A hA => lost_of (c := 31.6) (y := 498) (fun o ho => (h2 A o hA ho).1) (by decide) rfl (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨p3, fun A hA => lost_of (c := 81.1) (y := 634) (fun o ho => (h3 A o hA ho).2.1) (by decide) rfl (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨p4, fun A hA => lost_of (c := 60.6) (y := 592) (fun o ho => (h4 A o hA ho).2.1) (by decide) rfl (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨p5, fun A hA => lost_of (c := 40.6) (y := 534) (fun o ho => (h5 A o hA ho).2.1) (by decide) rfl (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩

theorem played_two (f : (x : Ask) → PMF x.Reply) (o r w) (y : Ask) : played f (.ask (.bit o r w) fun b => .ask y fun _ => .ret b) = f (.bit o r w) true := by
  have (b : Bool) : ((f y).map (·, ())).bind (fun _ => PMF.pure (b, ())) = .pure (b, ()) := PMF.bind_const ..
  simp only [played, lawWith_ask, lawWith_ret, this]
  rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp
theorem pinned : Pinned := by
  obtain ⟨-, -, ⟨o, ho⟩, s, s0, hs⟩ := met
  refine ⟨o, s, s0, fun ρ hρ => ?_⟩
  intro x y B
  have fits : x.Fits ρ := ⟨ho, hs ρ hρ⟩
  refine ⟨fits, ⟨ho, mem_Icc.2 ⟨Nat.sub_le .., le_rfl⟩, fun _ => hs ρ hρ, ?_⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun h => Nat.not_succ_le_zero 0 h.1, fun h => Nat.not_succ_le_zero 0 (h.2 true).1,
    fun A p => ⟨played_two .., (played_two ..).trans (by rw [Ask.before, if_pos fits]; rfl)⟩⟩
  rw [sum_const, card_univ, Fintype.card_fin, add_zero, smul_comm]
end Refine.RampCore.Proof
