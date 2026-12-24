import Graupel.Adaptive.Keygen.Witness.MadeKeys
import Graupel.Adaptive.Keygen.Witness.RoundsBase
/-! # Keys from the KEM: the claims on single states -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open Rounds (Joint)
theorem via_each {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) :
    ∀ {k : ℕ} (p : Fin k → Prog Q R α), (each k p).via g = each k fun i => (p i).via g
  | 0, _ => rfl
  | _ + 1, p => by simp only [each, via_bind, via_each g]; rfl
theorem handed_eq {T N} (J : Joint N) {E : Evaluator} (F : Primitives E) (n) {K₀ : Type} (κ : Capsule K₀) (d f j i y) :
    handed T J F n κ d f j i y = pure (some (spread fun p => if p = j then default else
      .inr (f (κ.decaps (d.1 j).2 (y p), p, j, y p, (d.2 (j, i, p)).1) + f ((d.2 (j, i, p)).2, j, p, (d.2 (j, i, p)).1, y p)))) := by
  rw [handed, answer, if_neg (by simp [RoundsKeyed.Book.start])]
  erw [via_map, via_bind, via_each]
  erw [show (fun p : Seat N => _) = fun p : Seat N => pure (if p = j then (default : RoundsKeyed.Naming (2 * n)) else
      .inr (f (κ.decaps (d.1 j).2 (y p), p, j, y p, (d.2 (j, i, p)).1) + f ((d.2 (j, i, p)).2, j, p, (d.2 (j, i, p)).1, y p))) from
    funext fun p => by
      split_ifs with e
      exacts [congrArg Prog.ret (if_pos e).symm, congrArg Prog.ret (if_neg e).symm], Rounds.Control.each_pure]
  refine congrArg Prog.ret ?_
  simp only [update_self]
theorem spread_party {N : ℕ} {α : Type} [Inhabited α] (most : N ≤ 128) (f : Seat N → α) (j : Seat N) : spread f j.party = f j := by
  have e : j.party.val = j.val := Nat.mod_eq_of_lt (j.2.trans_le most)
  rw [spread, dif_pos (e ▸ j.2)]
  exact congrArg f (Fin.ext e)
theorem agrees : Agrees := fun T N J E F n K₀ κ d f a b i i' most ne y y' e e' k k' => by
  refine ⟨_, _, handed_eq .., handed_eq .., ?_⟩
  rw [spread_party most, spread_party most]
  erw [if_neg ne.symm, if_neg ne]
  rw [k, k', e, e']
  exact congrArg Sum.inr (add_comm ..)
theorem opens : Opens := fun T N J E F n K₀ κ d f a b i _ most ne y =>
  ⟨_, handed_eq .., by rw [spread_party most]; exact if_neg ne.symm⟩
end Graupel.Adaptive.Keygen.Made.Control
