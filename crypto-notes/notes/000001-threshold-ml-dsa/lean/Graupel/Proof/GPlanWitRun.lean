import Graupel.Proof.GPlanMain
import Graupel.Proof.GPlanWitSpec
open Common.Hop Graupel.Proof.Signer Graupel.Rejection Graupel.Witness
noncomputable section
namespace Graupel.Proof.Plan.Wit
open Classical Finset Mldsa.LawG.VG Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Sign
open Graupel.Proof.Run (host worth chance_eq)
open scoped ENNReal
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem avg_pos {α : Type} {p : PMF α} {f : α → ℝ≥0∞} {x} (hx : x ∈ p.support) (h : f x ≠ 0) : avg p f ≠ 0 := fun e =>
  mul_ne_zero hx h (ENNReal.tsum_eq_zero.1 e x)
theorem mem_each {α : Type} {n : ℕ} {p : Fin n → PMF α} {v} (h : ∀ i, v i ∈ (p i).support) : v ∈ (each n p).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | succ n ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, h 0, (PMF.mem_support_bind_iff ..).2
      ⟨_, ih fun i => h i.succ, (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩⟩
theorem given_mem {α : Type} {p : PMF α} {T : α → Prop} {x} (h : T x) (hx : p x ≠ 0) : x ∈ (given p T).support := by
  rw [given, dif_pos (show ∃ x ∈ {x | T x}, x ∈ p.support from ⟨x, h, hx⟩)]
  exact (PMF.mem_support_filter_iff _).2 ⟨h, hx⟩
theorem zero_keyed : 0 ∈ testedKey.support := given_mem zero_passes.1 zero_passes.2
theorem centre_zero : gammaCentre 0 = 0 := funext fun k => by simp [gammaCentre, paired_zero]
theorem zero_rounded : 0 ∈ (roundedGamma (gammaCentre 0)).support := mem_each fun k => given_mem (by simp [centre_zero]) (by
  have := Gauss.theta_pos two_pos (gammaCentre 0 k)
  rw [Gauss.gauss_apply two_ne_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le, Gauss.rho]; positivity)
theorem wide : WideEnough (7884, 1314) := ⟨le_rfl, le_rfl⟩

section
variable {C : Caps} {E : Engine} {shot : E.Shot} {c : Challenge}
theorem worth_new (hb : 0 < C.blocks) (k) :
    worth C E shot (.ask (.inl 0) k) ([], []) = avg (each 1 fun _ => E.dist) fun b => worth C E shot (k ()) ([b 0], []) := by
  rw [worth, Hops.Core.val_ask, host, if_pos (by simpa using hb), Hops.Core.avg_map]; rfl
theorem worth_use (hc : GoodChallenge c) (b) (j : Fin 7) {L} (h : (0, j) ∉ L) (hL : L.length < C.tries)
    (k : Option Outcome → Prog Rejection.Call Rejection.Call.Reply Bool) : worth C E shot (.ask (.inr (request c j)) k) ([b], L) =
      avg (shot b j c (7884, 1314) 0) fun v => worth C E shot (k (some v)) ([b], (0, j) :: L) := by
  have e : host C E shot (.inr (request c j)) ([b], L) =
      (shot b j c (7884, 1314) 0).map fun v => (some v, [b], (0, j) :: L) := if_pos ⟨h, hL, hc, wide⟩
  rw [worth, Hops.Core.val_ask, e, Hops.Core.avg_map]; rfl
theorem worth_ret (a s) : worth C E shot (.ret a) s = indB a := Hops.Core.val_ret ..
theorem bit_shown {l a dev μ v} (h : v ∈ (outcome l a dev μ).support) : bit (some v) = some a := by
  cases a
  · cases (PMF.mem_support_pure_iff ..).1 h; rfl
  · obtain ⟨Z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
end

def even (b : Bool) : Residues := fun _ _ π => if π = 1 ∧ b then (17, 0) else (0, 0)
theorem verdict (b : Bool) (k : Fin 7) (c : Challenge) :
    (rejectionTest (blockOf (even b)) k c 0 0).2 (rangeOf (rejectionTest (blockOf (even b)) k c 0 0).1) = b := by
  have t (x) : logRatio x c 0 0 = 0 := by simp [logRatio, paired_zero]
  have s (x) : signs (blockOf (even b)) 3 x = 1 := prod_eq_one fun z _ => by
    show 1 - 2 * (quarter (if (3 : Fin 4) = 1 ∧ b then ((17, 0) : ZP × ZP) else (0, 0)).2 % 2) = 1
    cases b <;> decide +kernel
  have i : maskBits (blockOf (even b)) k = 0 := by simp [maskBits, s]
  have u (x) : arrayW (blockOf (even b)) 8 x = if b then 14 else 0 := by
    show step0 (if (1 : Fin 4) = 1 ∧ b then ((17, 0) : ZP × ZP) else (0, 0)).1 +
      step1 (if (2 : Fin 4) = 1 ∧ b then ((17, 0) : ZP × ZP) else (0, 0)).2 = _
    cases b <;> decide +kernel
  simp only [rejectionTest, t, i, exponentialNoise, u]
  cases b <;> decide +kernel

theorem reached : Reached := ⟨0, zero_keyed, 0, zero_rounded, _, cok_chal, fun C E K Z dS b hb ht => by
  obtain ⟨x, top, e, hx⟩ := Run.chance_eq C (engine Z dS E) ((engine Z dS E).shot 0 0) fun _ => twice Ball.chal b
  refine e ▸ ENNReal.toReal_pos (hx ▸ ?_) top
  have bits (k) {v} (h : v ∈ ((engine Z dS E).shot 0 0 (blockOf (even b)) k Ball.chal (7884, 1314) 0).support) :
      bit (some v) = some b := (bit_shown h).trans (congrArg some (verdict b k _))
  rw [twice, worth_new hb]
  refine avg_pos (x := fun _ => blockOf (even b)) (mem_each fun _ => (PMF.mem_support_map_iff ..).2
    ⟨even b, PMF.mem_support_uniformOfFintype _, rfl⟩) ?_
  refine (worth_use cok_chal _ 0 List.not_mem_nil (by simp; omega) _).trans_ne ?_
  obtain ⟨v, hv⟩ := ((engine Z dS E).shot 0 0 (blockOf (even b)) 0 Ball.chal (7884, 1314) 0).support_nonempty
  refine avg_pos hv ?_
  rw [if_pos (bits 0 hv)]
  refine (worth_use cok_chal _ 1 (by decide) (by simp; omega) _).trans_ne ?_
  obtain ⟨w, hw⟩ := ((engine Z dS E).shot 0 0 (blockOf (even b)) 1 Ball.chal (7884, 1314) 0).support_nonempty
  refine avg_pos hw ?_
  rw [worth_ret, bits 1 hw]; simp [indB]⟩

theorem chance_once {C : Caps} {E : Engine} {shot : E.Shot} (hb : 0 < C.blocks) (ht : 0 < C.tries) :
    (completes C E shot).chance (fun _ => once Ball.chal) = (avg (each 1 fun _ => E.dist) fun b =>
      avg (shot (b 0) 0 Ball.chal (7884, 1314) 0) fun v => indB (bit (some v) == some true)).toReal := by
  obtain ⟨x, -, e, hx⟩ := Run.chance_eq C E shot fun _ => once Ball.chal
  rw [e, hx, once, worth_new hb]
  exact congrArg _ (congrArg _ (funext fun b => (worth_use cok_chal _ 0 List.not_mem_nil ht _).trans
    (congrArg _ (funext fun v => worth_ret ..))))
theorem avg_shown (l a dev μ) : avg (outcome l a dev μ) (fun v => indB (bit (some v) == some true)) = indB a :=
  (Bridge.avg_congr_on fun v h => by rw [bit_shown h]; cases a <;> rfl).trans (Hops.Core.avg_const ..)
theorem open_fails {C : Caps} {E : Engine} (hb : 0 < C.blocks) (ht : 0 < C.tries) (h0 : 0 ∈ (roundedGamma (E.centre 0)).support)
    (g : ∀ l, E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation Ball.chal k * E.rounding 0 0 k) ≤ 5675 / 10000) :
    ¬ Field C (opened E) (2 ^ (0.115 : ℝ)) (2 ^ (-136.7 : ℝ)) := fun h => by
  have key := h 0 zero_keyed 0 h0 fun _ => once Ball.chal
  rw [chance_once hb ht, chance_once hb ht] at key
  have mock (b) : avg ((opened E).mock ((opened E).rounding 0 0) b 0 Ball.chal (7884, 1314) 0)
      (fun v => indB (bit (some v) == some true)) ≤ .ofReal (5675 / 10000) := by
    rw [Engine.mock, avg_bind', Engine.flag, avg_bind']
    refine (avg_mono fun l => ?_).trans (Hops.Core.avg_const ..).le
    simp only [Hops.Core.avg_map, avg_shown]
    rw [Bridge.avg_ind, Figures.coin, Mldsa.Rime.coin_true]
    exact (min_le_left ..).trans (ENNReal.ofReal_le_ofReal (g l))
  have low := ENNReal.toReal_le_of_le_ofReal (by norm_num) ((avg_mono (p := each 1 fun _ => (opened E).dist)
    fun b => mock (b 0)).trans (Hops.Core.avg_const ..).le)
  have all (b) : avg ((opened E).shot 0 0 b 0 Ball.chal (7884, 1314) 0) (fun v => indB (bit (some v) == some true)) = 1 :=
    avg_shown _ true _ _
  simp only [all, Hops.Core.avg_const, ENNReal.toReal_one] at key
  have a : (2 : ℝ) ^ (0.115 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have a' : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1.42 := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 (by norm_num)
  have b : (5675 / 10000 : ℝ) ^ (1 - 1 / 450 : ℝ) ≤ 0.65 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (show (19 / 20 : ℝ) ≤ _ by norm_num)).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have d : (2 : ℝ) ^ (-136.7 : ℝ) ≤ 2 ^ (-10 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have := key.trans (add_le_add (mul_le_mul (a.trans a') ((Real.rpow_le_rpow ENNReal.toReal_nonneg low (by norm_num)).trans b)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num)) d)
  norm_num at this
end Graupel.Proof.Plan.Wit
