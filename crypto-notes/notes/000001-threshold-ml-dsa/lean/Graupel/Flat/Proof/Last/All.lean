import Graupel.Flat.Proof.Last.Solver
import Graupel.Flat.Proof.Last.Defer
import Graupel.Flat.Proof.Last.Safe
/-! # The last lock secret: the hop -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable (C : Caps) (G : Values)
/-- The holder with another last secret. -/
def swapped (k : Holder) (D : LockSecret) : Holder := { k with g := update k.g 4 D }
theorem mean_holders (F : Holder → ℝ≥0∞) : mean holders F = mean lockSecret fun D => mean holders fun k => F (swapped k D) := by
  simp only [holders, holder, mean_bind, mean_map, mean_comm lockSecret]
  refine congrArg _ (funext fun M => congrArg _ (funext fun x => congrArg _ (funext fun s => congrArg _ (funext fun Γ => ?_))))
  exact (mean_each_update _ 4 _).trans (mean_comm ..)
theorem firstTerms_swapped (k : Holder) (D : LockSecret) : firstTerms (swapped k D) G = firstTerms k G := by
  funext x d h π
  have e (j : Fin 4) : update k.g 4 D j.castSucc = k.g j.castSucc := update_of_ne (Fin.castSucc_ne_last j) ..
  simp only [firstTerms, digitsMask, Lock.mask, swapped, e, Int.cast_zero, zero_mul]
theorem worth_swapped (k : Holder) (D : LockSecret) (b : Bool) (p t S) :
    worth C (swapped k D) G (kept C (swapped k D) G b ((swapped k D).g 4)) p t S = worth C k G (kept C k G b D) p t S := by
  have e : kept C (swapped k D) G b ((swapped k D).g 4) = kept C k G b D := by
    funext x S
    have : (swapped k D).g 4 = D := by simp only [swapped, update_self]
    cases x <;> simp only [kept, firstTerms_swapped, this]
  have o : outline C (swapped k D) G = outline C k G := by
    funext x t
    rcases x with (((y | ⟨id, p, r⟩) | c) | nb | (x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x)) <;> rfl
  rw [e, worth, o]; rfl
variable (B : Given → Prog (Call Inner (Fin 8)) InReply Output)
theorem games_eq (b : Bool) : (mean holders fun k => worth C k G (kept C k G b (k.g 4)) (B k.toGiven) .start fun _ => none) =
    mean lockSecret fun D => mean holders fun k => worth C k G (kept C k G b D) (B k.toGiven) .start fun _ => none :=
  (mean_holders _).trans (congrArg _ (funext fun D => congrArg _ (funext fun k => worth_swapped C G k D b ..)))
theorem lazy_add (p p' : Prog Inner Inner.Ans Bool) (ε : ℝ) (pos : 0 ≤ ε)
    (h : ∀ G, fixed G p true ≤ fixed G p' true + .ofReal ε) :
    (lazy Inner.dist p (fun _ => none) true).toReal ≤ (lazy Inner.dist p' (fun _ => none) true).toReal + ε := by
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_
  simpa [lazy_pure] using lazy_le Inner.dist p p' (pure false) 1 (.ofReal ε) fun G => by
    rw [one_mul]; exact (h G).trans (add_le_add le_self_add le_rfl)
theorem real_le {n : ℕ} (sized : Sized C) (few : Few B n) : (tried C (probe C true) ()).chance B ≤
    (Lock.problem (2 ^ C.bits) true).chance (fun _ => (toLast C).run B ()) + (n + 2 ^ 67) / 2 ^ 320 := by
  obtain ⟨p, e, hp⟩ := probe_eq C true B
  obtain ⟨p', e', hp'⟩ := solver_run C true B
  rw [e, e']
  refine lazy_add p p' _ (by positivity) fun G => ?_
  rw [hp, hp', games_eq, ← mean_add_const]
  refine mean_mono _ fun D _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun k _ => (late_true C k G D _ (few _)).trans ?_
  rw [solver_eq]
  refine add_le_add le_rfl ?_
  have b : (C.blocks : ℝ) ≤ 2 ^ 64 := by exact_mod_cast sized.blocks
  have e : (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) : ℝ≥0∞) = .ofReal (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) : ℝ) ≤ 2 ^ 64 * ((n + 2 ^ 67) / 2 ^ 384) := by
        push_cast; gcongr; exact b.trans (by norm_num)
    _ = (n + 2 ^ 67) / 2 ^ 320 := by rw [show (2 : ℝ) ^ 384 = 2 ^ 64 * 2 ^ 320 by rw [← pow_add]]; field_simp
theorem uniform_le (sized : Sized C) : (Lock.problem (2 ^ C.bits) false).chance (fun _ => (toLast C).run B ()) ≤
    (tried C (probe C false) ()).chance B := by
  obtain ⟨p, e, hp⟩ := probe_eq C false B
  obtain ⟨p', e', hp'⟩ := solver_run C false B
  rw [e, e']
  refine (lazy_add p' p 0 le_rfl fun G => ?_).trans_eq (add_zero _)
  rw [hp, hp', games_eq, ENNReal.ofReal_zero, add_zero]
  refine le_of_eq (congrArg _ (funext fun D => congrArg _ (funext fun k => ?_)))
  rw [solver_eq, ← late_false C k G D _ (by rw [sized.bits]; norm_num)]
  rfl
end Graupel.Flat.Signer.Fifth
namespace Graupel.Flat.Signer
open Fifth
theorem last : Last := fun C B n sized few => by
  have a := whole_le C B
  have b := real_le C B sized few
  have c := uniform_le C B sized
  have d := le_lastless C B
  have e := le_abs_self ((Lock.problem (2 ^ C.bits) true).chance (fun _ => (toLast C).run B ()) -
    (Lock.problem (2 ^ C.bits) false).chance fun _ => (toLast C).run B ())
  unfold Lock.advantage
  generalize ((n : ℝ) + 2 ^ 67) / 2 ^ 320 = ε at b ⊢
  linarith
end Graupel.Flat.Signer
