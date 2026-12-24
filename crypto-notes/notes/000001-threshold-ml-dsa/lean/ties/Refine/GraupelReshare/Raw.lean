import Refine.GraupelReshare.Proof.RawHop
import Refine.Graupel.Raw
/-! # The crate graupel-reshare: the oracles on the bytes of cSHAKE256 and SHAKE128 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.GraupelReshare.Raw
open Classical Common Common.Hop Rust _root_.Graupel Refine.Graupel
open Graupel.Reshare (Oracles)
open Graupel.Turns.Whole (Close)
open Graupel.Turns.Whole.OnStreams (lazy_close)
open Refine.Graupel.Raw (Block close_le close_bind)
open Refine.Graupel.Kmac (ext close_of_eq ext_zero ext_add)
variable {L : ℕ}

theorem weights_law (hL : 2 ^ 25 ≤ L) {_ : Fintype (Fin 40 → Vec 180 (Fin 256))} : (unif (Block L)).map
    (fun v (l : Fin 40) (k : Fin (180 * 256)) => ext v (46080 * l.val + k.val)) = unif (Fin 40 → Vec 180 (Fin 256)) := by
  convert Graupel.map_unif_onto (A := Block L) (B := Fin 40 → Vec 180 (Fin 256))
    ⟨⟨fun v l k => ext v (46080 * l.val + k.val), funext fun _ => funext fun _ => ext_zero _⟩,
      fun u v => funext fun _ => funext fun _ => ext_add ..⟩ fun y =>
      ⟨fun p => if h : p.val / 46080 < 40 then y ⟨p.val / 46080, h⟩ ⟨p.val % 46080, by omega⟩ else 0, funext fun l => funext fun k => by
        have := l.2; have := k.2
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ext, dif_pos (show 46080 * l.val + k.val < L by omega),
          show (46080 * l.val + k.val) / 46080 = l.val by omega, show (46080 * l.val + k.val) % 46080 = k.val by omega, dif_pos l.2]⟩
/-- On uniform blocks each answer lies within 2 ^ (-360) of the model's law, and the weights have this law. -/
theorem even (σ : Reading) (hL : 2 ^ 25 ≤ L) : ∀ z : Oracles, Close (law σ (L := L) z) (Oracles.dist z) (1 / 2 ^ 360)
  | .inl z => Graupel.Raw.even σ hL z
  | .inr x => by
    refine close_le (close_of_eq ?_) (by norm_num)
    simp only [law, both, read, PMF.map_bind, PMF.map_comp, Function.comp_def]
    by_cases h : 0 < width (.inr x)
    · simp only [dif_pos h]
      rw [PMF.bind_const]
      refine Eq.trans ?_ (weights_law hL)
      rw [← Graupel.map_unif_onto (Pi.evalAddMonoidHom (fun _ : Fin (width (.inr x)) => Block L) ⟨0, h⟩) fun y => ⟨fun _ => y, rfl⟩,
        PMF.map_comp]
      rfl
    · simp only [dif_neg h]
      exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)
theorem step : Step := fun σ L A n hL asks => by
  refine ⟨?_, plain_calls _ 1 (fun _ _ => by simp) n n asks (by omega)⟩
  have two : Asks (A.via (plain L)) (2 * n) := plain_calls _ 2 (fun _ _ => by simp) n _ asks le_rfl
  have near (c) : Close (laws (law σ (L := L)) (held σ L) c) (laws Oracles.dist (held σ L) c) (1 / 2 ^ 360) := by
    cases c; exacts [even σ hL _, close_le (close_of_eq rfl) (by norm_num)]
  have real' {p q : PMF Bool} (h : p true ≤ q true + (2 * n : ℕ) * .ofReal (1 / 2 ^ 360)) : (p true).toReal ≤ (q true).toReal + n * (1 / 2 ^ 359) := by
    have top : ((2 * n : ℕ) : ENNReal) * .ofReal (1 / 2 ^ 360) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) h).trans_eq ?_
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
    push_cast; ring
  have a := real' (lazy_close near _ _ (fun _ => none) true two)
  have b := real' (lazy_close (fun c => Turns.Whole.OnStreams.Close.symm (near c)) _ _ (fun _ => none) true two)
  rw [exact, ExpandA.Swap.lazy_aside]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem real : Real := fun σ L W hL std weights z a w => by
  rcases z with z | ⟨rid, x⟩
  · exact Graupel.Raw.real σ L _ hL std z a w
  · have h := Nat.pos_of_ne_zero w
    rw [read, dif_pos h]
    funext l k
    have := l.2; have := k.2
    rw [weights rid x (first_of ⟨0, h⟩).1, ext, dif_pos (by omega)]
    rfl
end Refine.GraupelReshare.Raw
