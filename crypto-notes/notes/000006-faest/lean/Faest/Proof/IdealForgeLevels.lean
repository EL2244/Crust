import Faest.Spec.IdealForgery
import Faest.Proof.Levels
/-! The levels that follow from `ForgeryIdeal`. -/
namespace Faest.Ideal.Forge
open Prog hiding pure bind
open Ctx Levels

def numI (C : Ctx) (strong : Bool) (Q n : Nat) : Rat :=
  C.ideal.tree Q n + (1 + 1 / 2 ^ 10) *
    (C.ideal.ow (C.work Q n + keys C Q n) + (if C.P.em then C.ideal.inj (C.work Q (n + 1)) else 0) +
      if strong then C.ideal.spr (C.work Q (3 * n + 3)) n + C.sufStatPart Q n else C.statPart Q n)

def checkI (s : ParamSet) (C : Ctx) (f : Nat → Nat → Rat) : Prop :=
  (∀ c ∈ columns.zip s.levels, c.1.1 matches .tree → c.1.2 ≤ 64 ∧
    (2 ^ c.2.1 < (root c.2.1 + 1) ^ 100 ∧ side C (root c.2.1) (2 ^ c.1.2) ∧ f (root c.2.1) (2 ^ c.1.2) ≤ 1 / 2) ∧
    (2 ^ c.2.2 < (root c.2.2 + 1) ^ 100 ∧ side C (root c.2.2) (2 ^ c.1.2) ∧ f (root c.2.2) (2 ^ c.1.2) ≤ 99 / 100)) ∧
  side C (2 ^ 64) (2 ^ 64) ∧ f (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ s.floor.1

instance (s C f) : Decidable (checkI s C f) := by unfold checkI; infer_instance

theorem check_ideal (s T b strong) : checkI s (faest s T b) (numI (faest s T b) strong) := by
  show checkI s (faest s (T0 _) false) (numI (faest s (T0 _) false) strong)
  clear T; cases s <;> cases strong <;> decide +kernel

end Faest.Ideal.Forge

namespace Faest
open Ideal.Forge Levels Prog

theorem levels_of (h : ForgeryIdeal) : LevelsIdeal := by
  intro s T b hT det strong A Q qs t hA _ ht
  have key {Q' n'} (hQ : Q ≤ Q') (hn : qs ≤ n') (h64 : n' ≤ 2 ^ 64) (hs : side (faest s T b) Q' n')
      (g : (faest s T b).owIdeal det strong A ≤ (faest s T b).ideal.ow ((faest s T b).work Q qs + keys (faest s T b) Q qs)) :
      (faest s T b).advIdeal det strong A ≤ numI (faest s T b) strong Q' n' := by
    have w := work_le (C := faest s T b) hQ hn
    have k := Nat.mul_le_mul_left (faest s T b).P.nmult (Nat.succ_le_succ hn)
    refine Rat.le_trans (h s T b hT det strong A Q' n' Q' (fun pk => ⟨fun g => AtMost.mono ((hA pk).1 g) hQ,
      AtMost.mono (hA pk).2.1 hn, AtMost.mono (hA pk).2.2 (Nat.le_trans ht hQ)⟩) h64)
      (add Rat.le_refl (mul (by decide +kernel) (add (add (Rat.le_trans g (ow_le ?_ hs.2)) Rat.le_refl) Rat.le_refl)))
    simp only [keys, Nat.succ_eq_add_one] at *; omega
  have r {e R : Nat} (h : Q ^ 100 ≤ 2 ^ e) (h' : 2 ^ e < (R + 1) ^ 100) : Q ≤ R :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (a := Q) (b := R + 1) (n := 100) (by decide)).1 (Nat.lt_of_le_of_lt h h'))
  obtain ⟨h1, h2, h3⟩ := check_ideal s T b strong
  refine ⟨fun c hm hn g => ?_, fun hQ hn => ⟨fun g => Rat.le_trans (key hQ hn (Nat.le_refl _) h2 g.2) h3,
    fun g => nomatch g.1⟩⟩
  obtain ⟨l, x, y⟩ := h1 c hm (by rw [g.1])
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) l
  refine ⟨fun hQ => Rat.le_trans (key (r hQ x.1) hn l x.2.1 g.2) x.2.2, fun hQ => ?_⟩
  have := key (r hQ y.1) hn l y.2.1 g.2
  have := y.2.2
  grind

end Faest
