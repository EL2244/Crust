import Graupel.Adaptive.Keygen.Proof.Rounds.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
import Graupel.Adaptive.Keygen.Proof.Net.Join
/-! # All rounds on real messages: the steps give the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Links (guesses)
open Graupel.Keygen.Program (layout rules reduce)
open Net (Seat rivals)

theorem splits_of (lays : Lays) (hides : Hides) (couples : Couples) : Splits := fun T N J loads E F c n A qH q M m h1 h2 h3 u => by
  have t0 : 0 ≤ tosses q m := by unfold tosses; positivity
  have nonneg (h : Seat N) : 0 ≤ (((Keygen.Program.rest (after T J loads F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance
      (cell T J loads F c n h A) := ENNReal.toReal_nonneg
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => add_nonneg (nonneg h) t0),
    ENNReal.ofReal_sum_of_nonneg fun h _ => add_nonneg (nonneg h) t0]
  refine (lays T N J loads E F c n A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h _ => ?_)
  rw [ENNReal.ofReal_add (nonneg h) t0]
  exact (hides T N J loads E F c n A qH q M m h1 h2 h3 u h).trans (add_le_add_left (couples T N J loads E F c n A h h2 h3) _)
/-- The layer of Wired makes qH + 6 M calls of any kind at most. -/
def Within : Prop := Wire.Always fun Λ T N loads _ F c A qH _ M => ∀ h,
  Law.Calls (fun _ => true) (Wire.wired Λ T N h loads F c false A ()) (qH + 6 * M)
attribute [local irreducible] Law.Calls reduce cell Wire.wired in
/-- Each bound after one party gives a bound in all rounds. -/
theorem holds_with (splits : Splits) (alone : Wire.Alone) (costs : Wire.Costs) (within : Within) {b : Net.Bound}
    (one : ∀ T N (h : Party) (E : Evaluator) (F : Primitives E) c B ε n q m, Fit T N h →
    IdealKeygen.Blind E → 0 ≤ ε → IdealKeygen.Correct E ε → Law.Calls (fun _ => true) (B ()) n →
    After.Bounded F T N (Solo.forger T N F c h B) q m → (solo T N h F c).chance N (others N h) B ≤
      checks n + price (b T N F c ε (Solo.forger T N F c h B) q m)) : Holds b :=
  fun T N J loads E F c n A qH q M m h1 h2 h3 u ε ε0 blind right => by
  refine (splits T N J loads E F c n A qH q M m h1 h2 h3 u).trans (sum_le_sum fun h l => ?_)
  have lt : h.party.val < T := (Net.party_val h3 h).trans_lt (mem_filter.1 l).2
  have v := counted (loads := loads) (c := c) (n := n) (h := h) u
  have a := Keygen.Program.Main.on_network _ (after T J loads F c h) N N _ 0 n (cell T J loads F c n h A) (Net.sized (h1.trans h2) h3 h)
  have e := (Keygen.Program.Main.first_session _ (Wire.cellHost J.late T N h.party loads F c) N (rivals N h) _).trans_le
    (alone J.late T N loads E F c _ qH q M h1 h2 h3 v h.party lt)
  have f := one T N h.party E F c _ ε _ _ _ ⟨h1, h2, h3, lt⟩ blind ε0 right (within J.late T N loads E F c _ qH q M h1 h2 h3 v h.party)
    (costs J.late T N loads E F c _ qH q M h1 h2 h3 v h.party false)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at f
  refine (add_le_add_left (a.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (e.trans (add_le_add_left f _)) _)
    (by unfold Moulin.Engine.factor; positivity)) _)) _).trans_eq ?_
  simp only [forger]
  ring
theorem holds_of (splits : Splits) (alone : Wire.Alone) (costs : Wire.Costs) (within : Within) : Holds Net.plain :=
  holds_with splits alone costs within fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v => Join.solo_le All.oneParty fit blind ε0 right u v
theorem fromStandard_of (splits : Splits) (alone : Wire.Alone) (costs : Wire.Costs) (within : Within) : FromStandard := fun x m =>
  ⟨fun y l => holds_with splits alone costs within fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).1 y l),
    fun p pre S a b => holds_with splits alone costs within fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Rounds
