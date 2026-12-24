import Glaze.Game.Quantum.Proof.Sessions.Ends
import Glaze.Game.Quantum.Proof.Sessions.Slots
/-! # Sessions against quantum calls: who meets the premise, the circuits of the solvers, and the terms in numbers -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum _root_.Quantum.Lifting Paid

theorem signed_sharp (q d h : ℕ) : Signed (sharp q d h) := fun k n m μ hμ => by
  simp only [sharp, Gains.quantum, collisionBound, Hybrid.factor]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
theorem signed_counted (q : ℕ) : Signed (.counted q) := fun k n m μ hμ => by
  have two : (0 : ℝ) ≤ (k * q + n) * (k * q + n - 1) := by
    have : ((k * q + n : ℕ) : ℝ) = k * q + n := by push_cast; rfl
    rw [← this]
    rcases k * q + n with _ | c
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  simp only [Gains.counted]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
theorem met : Met := by
  refine fun Γ n => ⟨fun 𝒜 q d h c => ⟨signed_sharp q d h, sharp_bounds c.1, c.2⟩, fun A c =>
    ⟨⟨signed_counted _, (Hop.meets _ _ _ _ _).1 _ _ fun x => (c x).1, fun x => (c x).2⟩, ?_⟩, ?_, advantages.2.1 _ _ _ _⟩
  · let B : Forger Γ := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => _root_.Quantum.after (A i) .ret⟩
    have e : B.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
    exact ⟨B, e, ⟨by simp [B, mass], fun i => caps_after.2 (Law.spends_of_calls (c i).1 le_rfl fun _ _ _ => trivial)⟩, fun x => e ▸ (c x).2⟩
  · rintro (x | _ | _ | _) s hx
    · exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals cases hx

theorem solvers : Solvers := by
  intro Γ n C U j J β pre last e row he L
  refine ⟨fun A => ?_, fun 𝒜 q d h c => ?_⟩
  · simp only [L, solver]
    rw [composes, composes, composes, run_filler, run_simulator, run_ending]; rfl
  · have mark : (fun _ : Bytes ⊕ L.Z => true) = Sum.elim (fun _ => true) fun _ => true := funext fun y => by cases y <;> rfl
    have ow := own_above (C := C) (U := U) row c.2 le_rfl ((fund_simulator row j 1).comp (fund_ending n U pre he 1))
      (mark := Sum.elim (fun _ => true) fun _ => true) fun y => by cases y <;> rfl
    obtain ⟨w, same⟩ := through_within L 𝒜 (ok' := OneHash) (pointwise_solver n C U j pre last) c.1 (fun _ u => u)
      (oneHash_solver n C U j pre last) (own_mono ow (show _ ≤ 2 * own n + (64 * (n.L + 1) + 2) * n.Qa + e by omega))
    rw [← mark] at w
    exact ⟨w, same, fun κ ω tab => ⟨keyed_meets 𝒜 L c.1 (fun f s g v => fixed_of_oneHash g (oneHash_solver n C U j pre last f s v)) ω tab,
      fun enc u => keyed_meets 𝒜 L u (fun f s g v => known_solver n C U j pre last enc f s v g) ω tab⟩⟩

set_option exponentiation.threshold 6000 in
theorem sizes : Sizes := by
  intro n q d h m hq hd hh hM hm ha hL v
  have root {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have a' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have w : own n ≤ 2 ^ 99 := by unfold own; omega
  have w' : (own n : ℝ) ≤ 2 ^ 99 := by exact_mod_cast w
  have c' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  have dq : (d : ℝ) * q ≤ 2 ^ 192 := (mul_le_mul d' q' (by positivity) (by positivity)).trans (by norm_num)
  have mv : n.moves ≤ 2 ^ 78 := by unfold Numbers.moves; omega
  have ow : JointTest.Quantum.own n.counts ≤ 2 ^ 23 := by simp only [JointTest.Quantum.own, Numbers.counts]; omega
  have meet {c δ r : ℝ} (c0 : 0 ≤ c) (r0 : 0 ≤ r) (hc : c ≤ 2 ^ 130) (hδ : 2 * δ * c ≤ (2 ^ 99) ^ 2) (hr : r ≤ 2 ^ 105) :
      collisionBound c δ r (1 / 2 ^ 512) ≤ 1 / 2 ^ 165 := by
    have := root (by positivity) hδ
    refine le_trans (b := (2 * 2 ^ 99 + 2 ^ 105) ^ 2 * ((2 ^ 130 + 2 ^ 105) * (1 / 2 ^ 512))) ?_ (by norm_num)
    unfold collisionBound; gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rootTerm, v, sharp, Gains.quantum, Nat.cast_one, one_mul]
    have r₁ := root (x := d * q * (m.choose 2 / 2 ^ 256)) (b := 4.6 / 2 ^ 32) (by positivity)
      ((mul_le_mul dq (div_le_div_of_nonneg_right c' (by positivity)) (by positivity) (by positivity)).trans (by norm_num))
    have r₂ := root (x := d * q * (1 / 2 ^ 256)) (b := 1 / 2 ^ 32) (by positivity)
      ((mul_le_mul_of_nonneg_right dq (by positivity)).trans (by norm_num))
    refine le_trans (b := (2 * (4.6 / 2 ^ 32) + 2 * (1 / 2 ^ 32)) ^ 2) ?_ (by norm_num)
    gcongr
  · have col : v.collide 1 (own n) (1 / 2 ^ 512) ≤ 1 / 2 ^ 165 := by
      refine ((min_le_left ..).trans (min_le_right ..)).trans ?_
      simp only [Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, one_mul]
      exact meet q.cast_nonneg (add_nonneg (Nat.cast_nonneg _) h.cast_nonneg) (by linarith only [q']) (by linarith only [dq])
        (by linarith only [w', h'])
    have pi : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    unfold plainTerm
    refine le_trans (add_le_add_left (add_le_add_right col _) _) ?_
    simp only [v, sharp, Gains.quantum, Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    refine le_trans (b := (2 ^ 99 + 2 ^ 96) * (21 / 2 ^ 256) + 21 ^ 2 / 2 ^ 257 + (2 ^ 99 + 2 ^ 96) * (1 / 2 ^ 256) +
      3.15 ^ 2 * (2 * 2 ^ 128 + (2 ^ 99 + 2 ^ 96)) ^ 3 / (3 * 2 ^ 512) + 1 / 2 ^ 165 + 2 ^ 99 / 2 ^ 512) ?_ (by norm_num)
    gcongr
  · have c : ((n.moves * (4 * JointTest.Quantum.own n.counts) + 3 + 1 * own n : ℕ) : ℝ) ≤ 2 ^ 104 := by
      have := Nat.mul_le_mul mv (Nat.mul_le_mul_left 4 ow)
      exact_mod_cast (show n.moves * (4 * JointTest.Quantum.own n.counts) + 3 + 1 * own n ≤ 2 ^ 104 by omega)
    generalize e : n.moves * (4 * JointTest.Quantum.own n.counts) + 3 + 1 * own n = z at c
    have cast : ((z + 2 * h : ℕ) : ℝ) = z + 2 * h := by push_cast; rfl
    have c₂ : ((z + 2 * h : ℕ) : ℝ) ≤ 2 ^ 106 := by linarith only [cast, c, h']
    have r₁ : √(2 * (3 * (d : ℝ)) * (3 * q)) ≤ 4.25 * 2 ^ 96 := root (by positivity) (by linarith only [dq])
    have r₂ : √((z + 2 * h : ℕ) : ℝ) ≤ 2 ^ 53 := root (by positivity) (c₂.trans (by norm_num))
    have b : Hybrid.factor (3 * q) (3 * d) (z + 2 * h : ℕ) ≤ 4 * (2 * (4.25 * 2 ^ 96) + 2 ^ 53) ^ 2 * (3 * 2 ^ 128 + 2 ^ 106) :=
      (Hybrid.shape _ _ _ (by positivity) (by positivity)).2.trans (by gcongr)
    rw [cast] at b
    have col : (atCore n v).collide 1 (n.moves * (4 * JointTest.Quantum.own n.counts) + 3) (1 / 2 ^ 512) ≤ 1 / 2 ^ 182 - 1 / 2 ^ 512 := by
      simp only [atCore, Gains.under, v, sharp, e, show max 1 2 = 2 from rfl, Nat.cast_ofNat, show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
      exact (min_le_right ..).trans ((mul_le_mul_of_nonneg_right b (by positivity)).trans (by norm_num))
    exact le_sub_iff_add_le.1 (max_le col (by norm_num))
  · have c : (((66 * JointTest.Quantum.own n.counts + 7) * (n.moves + 2) + 1 * own n : ℕ) : ℝ) ≤ 2 ^ 111 := by
      have := Nat.mul_le_mul (show 66 * JointTest.Quantum.own n.counts + 7 ≤ 2 ^ 30 by omega) (show n.moves + 2 ≤ 2 ^ 79 by omega)
      exact_mod_cast (show (66 * JointTest.Quantum.own n.counts + 7) * (n.moves + 2) + 1 * own n ≤ 2 ^ 111 by omega)
    have k0 : 0 ≤ Numbers.es := by norm_num [Numbers.es, smoothFactor]
    have k2 : Numbers.es ≤ 2 := by norm_num [Numbers.es, smoothFactor]
    simp only [JointTest.Quantum.fresh, atCore, Gains.under, v, sharp, Gains.quantum, show max 1 2 = 2 from rfl, Nat.cast_ofNat, Numbers.figures]
    generalize (66 * JointTest.Quantum.own n.counts + 7) * (n.moves + 2) + 1 * own n = z at c ⊢
    have e : (2 * q + ((z : ℝ) + 2 * h)) * n.counts.a * (Numbers.es / 2 ^ 6000) ≤ (1 / 2 ^ 2898) ^ 2 :=
      (mul_le_mul (mul_le_mul (show _ ≤ (2 : ℝ) ^ 130 by linarith only [q', c, h']) a' (by positivity) (by positivity))
        (div_le_div_of_nonneg_right k2 (by positivity)) (by positivity) (by positivity)).trans (by norm_num)
    have r := root (by positivity) e
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), max_eq_left (by positivity)]
    exact (add_le_add (add_le_add e (mul_le_mul_of_nonneg_left r zero_le_two)) e).trans (by norm_num)

end Glaze.Game.Quantum.Sessions
