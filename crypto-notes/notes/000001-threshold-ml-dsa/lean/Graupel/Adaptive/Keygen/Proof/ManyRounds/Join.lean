import Graupel.Adaptive.Keygen.Proof.ManyRounds.Costs
/-! # Many key generations on real messages: the steps give the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules reduce)
open Net (Seat rivals)
open Rounds (tosses)

theorem splits_of (lays : Lays) (hides : Hides) (couples : Couples) : Splits := fun T N J loads E F c n Q A qH q M m h1 h2 h3 u => by
  have t0 : 0 ≤ tosses q m := by unfold tosses; positivity
  have nonneg (h : Seat N) : 0 ≤ (((Keygen.Program.rest (after T J loads F c Q h) N N (rivals N h) 0).after layout).real
      (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n Q h A) := ENNReal.toReal_nonneg
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun h _ => add_nonneg (nonneg h) t0),
    ENNReal.ofReal_sum_of_nonneg fun h _ => add_nonneg (nonneg h) t0]
  refine (lays T N J loads E F c n Q A (one_le_two.trans h1) h2 h3).trans (sum_le_sum fun h _ => ?_)
  rw [ENNReal.ofReal_add (nonneg h) t0]
  exact (hides T N J loads E F c n Q A qH q M m h1 h2 h3 u h).trans (add_le_add_left (couples T N J loads E F c n Q A h h2 h3) _)
attribute [local irreducible] Law.Calls reduce cell Wire.wired atRun in
/-- Each bound after one party gives a bound for many key generations. -/
theorem holds_with (splits : Splits) (guess : Guess) (alone : Wire.Alone) {b : Net.Bound}
    (one : ∀ T N (h : Party) (E : Evaluator) (F : Primitives E) c B ε n q m, Fit T N h →
    IdealKeygen.Blind E → 0 ≤ ε → IdealKeygen.Correct E ε → Law.Calls (fun _ => true) (B ()) n →
    After.Bounded F T N (Solo.forger T N F c h B) q m → (solo T N h F c).chance N (others N h) B ≤
      checks n + price (b T N F c ε (Solo.forger T N F c h B) q m)) : Holds b :=
  fun T N J loads E F c n Q A qH q M m h1 h2 h3 u ε ε0 blind right => by
  refine (splits T N J loads E F c n Q A qH q M m h1 h2 h3 u).trans (sum_le_sum fun h l => ?_)
  have lt : h.party.val < T := (Net.party_val h3 h).trans_lt (mem_filter.1 l).2
  have a := Keygen.Program.Main.on_network _ (after T J loads F c Q h) N N _ 0 n (cell T J loads F c n Q h A) (Net.sized (h1.trans h2) h3 h)
  have e := (guess T N J loads E F c Q h (reduce (after T J loads F c Q h) N N (rivals N h) 0 n (cell T J loads F c n Q h A)) h3).trans
    (sum_le_sum (g := fun g => Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) +
      price (b T N F c ε (forger T J loads F c n Q h g A) (qH + 16390 * M) (M + 1))) fun g _ => by
      have v := within' T N J loads E F c n Q A qH q M m h1 h2 h3 u h g
      have f := one T N h.party E F c _ ε _ _ _ ⟨h1, h2, h3, lt⟩ blind ε0 right (Wire.within (loads := loads) (c := c) (whole := false) v)
        (costs T N J loads E F c n Q A qH q M m h1 h2 h3 u h g)
      rw [show qH + 16384 * M + 6 * M = qH + 16390 * M by ring, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at f
      refine (alone J.late T N loads E F c _ _ _ M h1 h2 h3 v h.party lt).trans ((add_le_add_left f _).trans_eq ?_)
      simp only [forger]
      ring)
  refine (add_le_add_left (a.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right e _)
    (by unfold Moulin.Engine.factor; positivity)) _)) _).trans_eq ?_
  ring
theorem holds_of (splits : Splits) (guess : Guess) (alone : Wire.Alone) : Holds Net.plain :=
  holds_with splits guess alone fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v => Join.solo_le All.oneParty fit blind ε0 right u v
theorem fromStandard_of (splits : Splits) (guess : Guess) (alone : Wire.Alone) : FromStandard := fun x m =>
  ⟨fun y l => holds_with splits guess alone fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).1 y l),
    fun p pre S a b => holds_with splits guess alone fun _ _ _ _ _ _ _ _ _ _ _ fit blind ε0 right u v =>
      Join.solo_with All.oneParty fit blind ε0 right u v ((After.from_standard x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.ManyRounds
