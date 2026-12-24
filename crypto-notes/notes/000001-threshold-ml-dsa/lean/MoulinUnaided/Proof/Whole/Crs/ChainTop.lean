import Moulin.Proof.Majority.Link.ComCoinTop
import Moulin.Proof.Majority.Roster.LoneChainTop
import MoulinUnaided.Proof.Whole.Crs.ChainBox
import MoulinUnaided.Proof.Whole.Crs.ChainClose
import MoulinUnaided.Proof.Whole.Crs.ChainDeferTop
import MoulinUnaided.Proof.Whole.Crs.ChainExitTop
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg Near)
open Shared.Gauss.Tool.Hyb (avg_add avg_le_one val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (near_avg)
open MoulinUnaided.Whole.KeyStore (upTo_gap)
open MoulinUnaided.Whole.KeyStore.Chain (near_between real_le)
variable {G : Setup} {F : Face G} {α τ : Type}

theorem played_le (D name gate) (K : Taking F α) (ρ A) (S : Keeper G τ) (μ t) : played D name gate K ρ A S μ t ≤ 1 :=
  avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ending_one ..) _ _
theorem gap_le {D n} {a b : Supply D G → ℝ≥0∞} (h : ∀ k ∈ (distM 0 (supply D (upTo D n (comKeys 0)))).support, a k ≤ b k + G.R * k.1.gap) :
    avg (distM 0 (supply D (upTo D n (comKeys 0)))) a ≤
      avg (distM 0 (supply D (upTo D n (comKeys 0)))) b + .ofReal (G.R * (G.R + 2) * 256 / 2 ^ 257) := by
  have g : mean (distM 0 (supply (G := G) D (upTo D n (comKeys 0)))) (·.1.gap) ≤ (G.R + 2) * 256 / 2 ^ 257 := by
    rw [Toss.mean_avg, mean_supply]
    simp only [Shared.Gauss.Tool.Hyb.avg_const]
    exact upTo_gap D n
  generalize distM 0 (supply D (upTo D n (comKeys 0))) = μ at h g ⊢
  refine (Hop.avg_le_avg h).trans ((avg_add ..).trans_le (add_le_add le_rfl ?_))
  refine (Moulin.Base.mean_mul μ _ _).trans_le ((mul_le_mul' le_rfl g).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ← mul_div_assoc, mul_assoc]
attribute [local irreducible] kept boxed upTo in
theorem moves_of (laws : Laws) (closes : Closes) (defers : Defers) (boxes : Boxes) (exits : Exits) (keying : Keying) : Moves :=
  fun G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM n hn => by
  have one (a N μ k) : kept (D := D) name gate K ρ A a N μ k ≤ 1 := by unfold kept; exact played_le ..
  have one' (b k) : boxed (D := D) name gate K ρ A n b k ≤ 1 := by unfold boxed; exact played_le ..
  have h := near_avg (distM 0 (supply D (upTo D n (comKeys 0)))) (one' false) (one' true) (le_max_left 0 _) (le_max_left 0 _) fun k _ =>
    (boxes G F α D name gate K ρ o A v M hG hρ hN hL hP hv hM n k).mono (le_max_right 0 _) (le_max_right 0 _)
  have h1 := gap_le (n := n) (b := boxed name gate K ρ A n false) fun k hk =>
    (closes G F α D name gate K ρ A n n k hG hρ (keying G D n k hk) le_rfl).1.trans (add_le_add
      ((defers G F α D name gate K ρ A n n k hG hρ (keying G D n k hk) le_rfl n.le_succ).trans_le (enters ..)) le_rfl)
  have h2 := gap_le (n := n) (a := kept name gate K ρ A (· = n) (n + 1) (loosely n)) fun k hk =>
    (defers G F α D name gate K ρ A n (n + 1) k hG hρ (keying G D n k hk) n.le_succ le_rfl).symm.trans_le
      (closes G F α D name gate K ρ A n (n + 1) k hG hρ (keying G D n k hk) n.le_succ).2
  have h3 := (exits G F α D name gate K ρ A n hn).trans (add_le_add h2 le_rfl)
  rw [add_assoc, show (G.R / 2 ^ 512 : ℝ≥0∞) = .ofReal (G.R / 2 ^ 512) by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  simp only [stage_eq, laws G F α D name gate K ρ A]
  refine (near_between h (real_le (avg_le_one _ (one' false)) (by positivity) h1) (real_le (avg_le_one _ (one _ _ _))
    (by positivity) h3) (le_max_left ..) (by positivity) ENNReal.toReal_nonneg (by positivity)).mono le_rfl (le_of_eq ?_)
  ring
end MoulinUnaided.Whole.CrsLayer.Chain
theorem MoulinUnaided.Whole.CrsLayer.moves : Moves :=
  Chain.moves_of Chain.laws Chain.closes Chain.defers Chain.boxes Chain.exits Chain.keying
