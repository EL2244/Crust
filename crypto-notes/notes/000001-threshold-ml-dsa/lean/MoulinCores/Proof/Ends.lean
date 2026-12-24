import MoulinCores.Statement.Ends
import MoulinCores.Proof.Quantum.Bound
import Common.Ladder.Main
import Common.LowBits.Main

/-! # From key-only forgery to both ends -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Join
set_option exponentiation.threshold 4000

namespace Ending
theorem keyOnly_le (B : Ladder.KeyOnly .rom) {E : End} (ok : E.Ok) :
    0 ≤ E.advantage B ∧ World.rom.nma65 true B ≤ E.advantage B + 1 / 2 ^ 199 := by
  cases E with
  | stock L pre S =>
    exact ⟨ENNReal.toReal_nonneg, (LowBits.Main.keyOnly .rom true Stock.key L B).trans_le
      (((LowBits.Main.forStockKeys L ok.1 ok.2).1 pre S _ _).1.trans (add_le_add_right LowBits.Main.total _))⟩
  | lattices =>
    have h := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1
    exact ⟨le_trans ENNReal.toReal_nonneg h, h.trans (le_add_of_nonneg_right (by positivity))⟩
theorem power_le : (2 : ℝ) ^ (0.185 + 204 / 1024 : ℝ) ≤ 1.306 := by
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ (77 / 200 : ℝ) by norm_num)).trans ?_
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 200 ≠ 0 by norm_num)).1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, show (77 / 200 : ℝ) * (200 : ℕ) = (77 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num
theorem exp_le {T : ℕ} (h : T ≤ 256) : Real.exp (T * bits 22) ≤ 1.0001 := by
  have t : (T : ℝ) ≤ 256 := by exact_mod_cast h
  have a : (T : ℝ) * bits 22 ≤ 1 / 2 ^ 14 := by rw [bits_ofNat 22]; norm_num; linarith
  refine (Real.exp_le_exp.2 a).trans ?_
  have := Real.add_one_le_exp (-(1 / 2 ^ 14 : ℝ))
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at this
  exact this.trans (by norm_num)

variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem after {p : Prog Q R β} {c : β → Prog Q R γ} {m n : ℕ} (u : Law.Calls o p m) (v : ∀ b, Law.Calls o (c b) n) : Law.Calls o (p >>= c) (m + n) := by
  induction p generalizing m with
  | ret a => exact LowBits.law_mono (v a) (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun r => LowBits.law_mono (ih r (u.2 r)) (by have := u.1; omega)⟩
theorem lawful {p : Prog Q R β} {n : ℕ} (u : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (u b)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem left {β : Type} (p : P β) (n) (h : Law.Calls (fun _ => true) p n) :
    let p' := p.via fun y => call (R := Two (fun _ : Bytes => Out) fun _ : Bytes => Option Sig) (Sum.inl y)
    Law.Calls Sum.isLeft p' n ∧ Law.Calls Sum.isRight p' 0 := by
  induction p generalizing n with
  | ret a => exact ⟨trivial, trivial⟩
  | draw q k ih => exact ⟨fun b hb => (ih b n (h b hb)).1, fun b hb => (ih b n (h b hb)).2⟩
  | ask x k ih => exact ⟨⟨h.1, fun r => (ih r _ (h.2 r)).1⟩, le_rfl, fun r => (ih r _ (h.2 r)).2⟩
end Ending
open Ending

theorem ends : Ends := fun p C N A h m e E ok hQ he hE => by
  obtain ⟨y0, y⟩ := keyOnly_le (forger N C A) hE
  have Q : (N.tries : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have n1 : (1 : ℝ) ≤ h + 64 * (m + 1) := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
  have cast : ((h + 64 * (m + 1) : ℕ) : ℝ) = h + 64 * (m + 1) := by push_cast; rfl
  unfold joinedBound endBound endTerm
  rw [cast]
  generalize (h : ℝ) + 64 * (m + 1) = n at n1
  have b : n * N.tries * bits 3072 ≤ n ^ 2 * bits 512 := by
    have : N.tries * bits 3072 ≤ bits 512 := by
      rw [bits_ofNat 3072, bits_ofNat 512]; exact (mul_le_mul_of_nonneg_right Q (by positivity)).trans (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ n1 two_ne_zero) this (mul_nonneg (Nat.cast_nonneg _) (bits_pos _).le) (by positivity)
  have two : n ^ 2 * bits 511 = 2 * (n ^ 2 * bits 512) := by rw [bits_ofNat 511, bits_ofNat 512]; ring
  have w0 : 0 ≤ n ^ 2 * bits 512 := mul_nonneg (by positivity) (bits_pos _).le
  have c : max (World.rom.nma65 true (forger N C A) + n ^ 2 * bits 512 + n * N.tries * bits 3072) (bits 204) ≤
      E.advantage (forger N C A) + n ^ 2 * bits 511 + 1 / 2 ^ 199 :=
    max_le (by linarith) (by rw [bits_ofNat 204]; exact le_add_of_nonneg_of_le (by linarith) (by norm_num))
  have d := mul_le_mul Ending.power_le c (le_max_of_le_right (bits_pos _).le) (by norm_num)
  have x := exp_le ok.sizes.2.1
  have t : 0 ≤ (N.tests : ℝ) * bits 166 := mul_nonneg (Nat.cast_nonneg _) (bits_pos _).le
  have s : bits 217 + 1.306 * (1 / 2 ^ 199) ≤ bits 198 := by rw [bits_ofNat 217, bits_ofNat 198]; norm_num
  have z := bits_pos 198; have z' := bits_pos 217
  have m0 := mul_nonneg (show 0 ≤ (2 : ℝ) ^ (0.185 + 204 / 1024 : ℝ) by positivity) (le_max_of_le_right (bits_pos 204).le :
    0 ≤ max (World.rom.nma65 true (forger N C A) + n ^ 2 * bits 512 + n * N.tries * bits 3072) (bits 204))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num)) (add_le_add_right d _) (by positivity) (by norm_num)).trans ?_
  generalize (1 : ℝ) / 2 ^ 199 = u at *
  nlinarith

theorem depth_le {q d h n W D Q : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n1 : 1 ≤ n) (hq : q ≤ W) (hd : d ≤ D) (hh : h ≤ D) (hD : D ≤ W)
    (hn : n ^ 2 ≤ D * W) (Q0 : 0 ≤ Q) (hQ : Q ≤ 2 ^ 67) : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512 +
      (2 ^ 20 + 1) * ((q + h + n) * Q * bits 3072) ≤ D * W ^ 2 * bits 504 := by
  have D0 : 0 ≤ D := d0.trans hd
  have W0 : 0 ≤ W := D0.trans hD
  have nW : n ≤ W := abs_le_of_sq_le_sq' (hn.trans (by nlinarith)) W0 |>.2
  have W1 : 1 ≤ W := n1.trans nW
  have one : 1 ≤ D * W := (one_le_pow₀ n1).trans hn
  have r : (√(2 * (d + h) * (q + h))) ^ 2 ≤ 8 * (D * W) := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul (add_le_add hd hh) (add_le_add hq (hh.trans hD)) (by linarith) (by linarith : 0 ≤ D + D)]
  have a₀ : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 ≤ 66 * (D * W) := by nlinarith [sq_nonneg (2 * √(2 * (d + h) * (q + h)) - n)]
  have a : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) ≤ 66 * (D * W) * (3 * W) :=
    mul_le_mul a₀ (by linarith) (by linarith) (by linarith)
  have w3 : W ≤ D * W * W := le_mul_of_one_le_left W0 one
  have b := bits_pos 512
  have e1 : bits 504 = 256 * bits 512 := by rw [bits_ofNat 504, bits_ofNat 512]; norm_num
  have e2 : (2 ^ 20 + 1) * (2 ^ 67 * bits 3072) ≤ bits 512 := by rw [bits_ofNat 3072, bits_ofNat 512]; norm_num
  have c : (2 ^ 20 + 1) * ((q + h + n) * Q * bits 3072) ≤ 3 * W * bits 512 :=
    calc _ ≤ (2 ^ 20 + 1) * (3 * W * 2 ^ 67 * bits 3072) := by have := bits_pos 3072; gcongr; linarith
      _ = 3 * W * ((2 ^ 20 + 1) * (2 ^ 67 * bits 3072)) := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right a b.le, mul_le_mul_of_nonneg_right w3 b.le, mul_le_mul_of_nonneg_right W1 b.le]

theorem quantumEnds_of (h₀ : QuantumBound) : QuantumEnds := fun p C N F q d h m W D E ok hC hQ hT caps sends hq hd hh hD hm hE => by
  obtain ⟨y0, y⟩ := keyOnly_le (forger N C (F.shadow ())) hE
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have t := depth_le (q := q) (d := d) (h := h) (n := 64 * (m + 1)) (W := W) (D := D) (Q := N.tries) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by linarith) (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh) (by exact_mod_cast hD) (by exact_mod_cast hm) (Nat.cast_nonneg _)
    (by exact_mod_cast hQ)
  refine (h₀ p C N F q d h m 1024 ok hC hQ (by norm_num) le_rfl caps sends).trans ?_
  have adv : 0 ≤ World.rom.nma65 true (forger N C (F.shadow ())) := ENNReal.toReal_nonneg
  have f := Gained.factor_room ok.scale hQ hT
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have b1 := bits_pos 512
  have b2 := bits_pos 3072
  have c0 : 0 ≤ (2 * √(2 * ((d : ℝ) + h) * (q + h)) + 64 * (m + 1)) ^ 2 * (q + h + 64 * (m + 1)) * bits 512 := by positivity
  have e0 : 0 ≤ ((q : ℝ) + h + 64 * (m + 1)) * N.tries * bits 3072 := by positivity
  unfold boundAt
  generalize (2 * √(2 * ((d : ℝ) + h) * (q + h)) + 64 * (m + 1)) ^ 2 * (q + h + 64 * (m + 1)) * bits 512 = c at *
  generalize ((q : ℝ) + h + 64 * (m + 1)) * N.tries * bits 3072 = e at *
  generalize World.rom.nma65 true (forger N C (F.shadow ())) = x at *
  generalize (D : ℝ) * W ^ 2 * bits 504 = τ at *
  have τ0 : 0 ≤ τ := le_trans (by positivity) t
  have z0 : 0 ≤ x + τ := by positivity
  rw [show 3 * N.tries = 2 * N.tries + N.tries by ring, pow_add] at f
  generalize smoothFactor ^ N.tries = s at *
  have l : lifted (s * (x + c + bits 512)) √e e ≤ (s * (1 + 1 / 2 ^ 20)) * (x + τ) :=
    calc _ ≤ (1 + 1 / 2 ^ 20) * (s * (x + c + bits 512) + (2 ^ 20 + 1) * e) := Gained.lifted_le (by positivity) e0
      _ ≤ (1 + 1 / 2 ^ 20) * (s * (x + c + bits 512) + s * ((2 ^ 20 + 1) * e)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_left (by positivity) s1) _) (by positivity)
      _ = s * (1 + 1 / 2 ^ 20) * (x + (c + bits 512 + (2 ^ 20 + 1) * e)) := by ring
      _ ≤ _ := by gcongr
  have l' := (Real.rpow_le_rpow (sq_nonneg _) l (show (0 : ℝ) ≤ 1 - 1 / 1024 by norm_num)).trans
    ((mul_rpow_le (one_le_mul_of_one_le_of_one_le s1 (by norm_num)) z0 (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (Join.power_le (a := 204) z0) (by positivity)))
  have g0 : 0 ≤ smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k 1024) := by have := one_le_smoothFactor; positivity
  have x0 : 0 ≤ max (x + τ) (bits 204) := le_max_of_le_left z0
  have top : max (x + τ) (bits 204) ≤ E.advantage (forger N C (F.shadow ())) + τ + 1 / 2 ^ 199 :=
    max_le (by linarith) (by rw [bits_ofNat 204]; exact le_add_of_nonneg_of_le (by linarith) (by norm_num))
  have last : bits 217 + 1.306 * (1 / 2 ^ 199) ≤ bits 198 := by rw [bits_ofNat 217, bits_ofNat 198]; norm_num
  have k : smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k 1024) * lifted (s * (x + c + bits 512)) √e e ^ (1 - 1 / 1024 : ℝ) ≤
      1.306 * (E.advantage (forger N C (F.shadow ())) + τ + 1 / 2 ^ 199) :=
    calc _ ≤ smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k 1024) *
          (s * (1 + 1 / 2 ^ 20) * (2 ^ (204 / 1024 : ℝ) * max (x + τ) (bits 204))) := mul_le_mul_of_nonneg_left l' g0
      _ = smoothFactor ^ (2 * N.tries) * s * Real.exp (N.tests * loss p.k 1024) * (1 + 1 / 2 ^ 20) * (2 ^ (204 / 1024 : ℝ) * max (x + τ) (bits 204)) := by ring
      _ ≤ 2 ^ (0.185 : ℝ) * (2 ^ (204 / 1024 : ℝ) * max (x + τ) (bits 204)) := mul_le_mul_of_nonneg_right f (by positivity)
      _ = 2 ^ (0.185 + 204 / 1024 : ℝ) * max (x + τ) (bits 204) := by rw [← mul_assoc, ← Real.rpow_add two_pos]
      _ ≤ _ := mul_le_mul Ending.power_le top x0 (by norm_num)
  linarith

theorem endCalls : EndCalls := fun B n h => by
  refine ⟨fun pre S k => ⟨?_, ?_⟩, fun a t => ⟨?_, ?_⟩⟩
  · exact LowBits.law_mono (after (lawful (LowBits.calls_each (N := 2 ^ 38) (LowBits.calls_probe .rom pre k))) fun _ => (left _ _ (h _)).2) (by omega)
  · refine LowBits.law_mono (after (m := 2 ^ 38) (lawful (LowBits.calls_each ?_)) fun _ => (left _ _ (h _)).1) le_rfl
    unfold LowBits.probe
    refine LowBits.calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun _ =>
      LowBits.calls_bind (m := 0) (n := 1) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
    cases answer with
    | none => trivial
    | some s => exact LowBits.calls_bind (m := 1) (n := 0) (LowBits.calls_left (p := call s.ct) ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  · have := fun x => ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 fun _ => pure x).2.2 (fun _ => true) 0 1 (fun _ => trivial)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) a t).1
    exact after (h _) fun x => lawful (this x)
  · have := fun x => ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 fun _ => pure x).2.2 (fun _ => true) 0 1 (fun _ => trivial)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) a t).2
    exact after (h _) fun x => lawful (this x)

namespace Run
theorem endsOnEngine_of (joined : DeployedBound) : EndsOnEngine := fun p F D N d k ε E ok serve hR hε hE C C' hC e P h h' h'' m b hP hb => by
  refine (joined p F D N d k ε 204 ok serve hR C C' hC e P h h' h'' m b hP hb).trans (add_le_add_right
    ((ends _ _ _ _ _ _ _ E serve.1 serve.2.2.2.1 (by positivity) hE).trans_eq ?_) _)
  congr 1; ring
theorem First.endsOnEngine_of (joined : First.DeployedBound) : First.EndsOnEngine :=
  fun p F panel D N d k ε E ok tg pan serve hR hε hE C C' hC e P h h' h'' m b hP hb => by
  refine (joined p F panel D N d k ε 204 ok tg pan serve hR C C' hC e P h h' h'' m b hP hb).trans (add_le_add_right
    ((ends _ _ _ _ _ _ _ E serve.1 serve.2.2.2.1 (by positivity) hE).trans_eq ?_) _)
  congr 1; ring
theorem neverSpoils_of (good : ProgramsGood) : NeverSpoils := fun p F C C' X k J x y e M t rid T => by
  rcases x with o | x
  · obtain ⟨-, rfl⟩ := Option.ite_some_none_eq_some.1 e
    exact if_neg fun h => h.2.1 ((good p F C C' X J.profile J.frame J.rules J.setting.within).2 o)
  · cases e
end Run

end MoulinCores
