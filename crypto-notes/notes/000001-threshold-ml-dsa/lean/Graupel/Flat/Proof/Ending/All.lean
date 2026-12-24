import Graupel.Flat.Proof.Ending.Box
import Graupel.Flat.Proof.Ending.Defer
import Graupel.Flat.Proof.Ending.Forge
import Graupel.Flat.Proof.Ending.Keys
import Graupel.Flat.Proof.Ending.Split
import Graupel.Flat.Proof.Ending.Twin
/-! # Flat Graupel: a forgery in the game that reads no key gives a key-only forgery -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps phi_nonneg)
open Graupel.Proof.Hops.Core (avg_mul avg_add)
open Graupel.LastMessage (unseen)
open Graupel.LastMessage.End (most_pos most_lt real_le)
open scoped ENNReal
namespace End
theorem unseen_nonneg : 0 ≤ unseen := by
  have := most_pos; have := most_lt; have := phi_nonneg
  exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
theorem plain_le (spread : Spread) (parts : Parts) (C : Caps) (law B) (bits : C.bits = 400) :
    (plainOn C law).chance B ≤ unseen * boxed C law true B + 1 / 2 ^ 198 := by
  obtain ⟨P, eP, hP⟩ := boxes C law true B
  rw [plainOn, chance_on, eP, ← lazy_route]
  refine (real_le (y := 1 / 2 ^ 198) (lazy_le bothLaw _ P (pure false) (.ofReal unseen) _ fun g => ?_)
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg (by positivity)).trans_eq (by simp [lazy_pure])
  rw [fixed_route, hP]
  refine le_trans ?_ (add_le_add le_self_add (keys parts C law bits))
  rw [← avg_mul, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right (le_trans (le_of_eq ?_) ((split C (merged g) k (B k.1) fine).trans ((twin C _ k _ fine).trans
    (mul_le_mul_right (defer spread C g k _ fine) _))))
  exact (congrArg (fixed (merged g) · true) ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))).trans
    (fixed_run _ _ (fun o s => (simple C k).forges k.1.pk o s) _ _)
set_option exponentiation.threshold 600 in
theorem terms {C : Caps} (h : Sized C) (n : ℕ) :
    (n + own C : ℝ) * C.tries * eGate + (n + own C) / 2 ^ 512 ≤ (n + 2 ^ 67) / 2 ^ 325 := by
  have t : (C.tries : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h.tries
  have o : (own C : ℝ) ≤ 2 ^ 67 := by unfold own; push_cast; linarith
  have r : (2 : ℝ) ^ (-398.5 : ℝ) ≤ 3 / 4 / 2 ^ 398 := by
    have e : (2 : ℝ) ^ (-398.5 : ℝ) = 2 ^ (-(1 / 2) : ℝ) / 2 ^ 398 := by
      rw [eq_div_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
    have s : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
      refine le_of_sq_le_sq (by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num) (by norm_num)
    rw [e]; exact div_le_div_of_nonneg_right s (by positivity)
  have g : (C.tries : ℝ) * eGate ≤ 3 / 4 / 2 ^ 325 :=
    (mul_le_mul t (mul_le_mul_of_nonneg_left r (by positivity)) (by positivity) (by positivity)).trans_eq (by norm_num)
  have n0 : (0 : ℝ) ≤ n + own C := by positivity
  calc _ = (n + own C : ℝ) * (C.tries * eGate + 1 / 2 ^ 512) := by ring
    _ ≤ (n + 2 ^ 67) * (1 / 2 ^ 325) := mul_le_mul (by linarith) ((add_le_add_left g _).trans (by norm_num))
        (by unfold eGate; positivity) (by positivity)
    _ = _ := by ring
end End
open End in
/-- The last step for each law of t given A. -/
theorem ending_on (spread : Spread) (parts : Parts) (law : Mat → PMF (Vec 6 Fq)) (C : Caps) (B) (n : ℕ) (h : Sized C)
    (few : Few B n) (hints : ∀ i, Leaves Key.Hinted (B i)) : (plainOn C law).chance B ≤
      unseen * (accepted law ((toForger C).run B) + (n + 2 ^ 67) / 2 ^ 325) + 1 / 2 ^ 198 := by
  have a := plain_le spread parts C law B h.bits
  have b := redrawn C law B n few
  have c := End.forges spread boxes C law B n few hints
  have d := terms h n
  exact a.trans (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) unseen_nonneg) _)
open End in
/-- The case of a uniform t. -/
theorem ending_uniform (spread : Spread) (parts : Parts) (C : Caps) (B) (n : ℕ) (h : Sized C) (few : Few B n)
    (hints : ∀ i, Leaves Key.Hinted (B i)) : (plainOn C fun _ => unif _).chance B ≤
      unseen * (accepted (fun _ => unif _) ((toForger C).run B) + (n + 2 ^ 67) / 2 ^ 325) + 1 / 2 ^ 198 :=
  ending_on spread parts _ C B n h few hints
open End in
theorem plain_eq (C : Caps) : plain C = plainOn C fun A => Stock.key.map (Common.image A) := by
  have e : plains C = plainsOn C fun A => Stock.key.map (Common.image A) :=
    congrArg (PMF.bind _) (funext fun x => (PMF.bind_map Stock.key (Common.image x.2.1) fun t =>
      (Rejection.gridGaussian C.bits).map ((⟨x.1, x.2.1, t, x.2.2.1, x.2.2.2⟩, ·) : _ → Plain)).symm)
  rw [plain, plainOn, e]; rfl
open End in
theorem nma_eq (F) : accepted (fun A => Stock.key.map (Common.image A)) F = World.rom.nma65 true F :=
  congrArg (fun p : PMF Prop => (p True).toReal) (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.map _)
    (congrArg (PMF.bind _) (funext fun _ => PMF.bind_map ..))))
theorem ending : Ending := fun spread parts C B n h few hints => by
  have := ending_on spread parts (fun A => Stock.key.map (Common.image A)) C B n h few hints
  rw [← plain_eq, nma_eq] at this
  refine this.trans (add_le_add_right (le_add_of_nonneg_of_le (by positivity) (by norm_num)) _)
end Graupel.Flat.Signer
