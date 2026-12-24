import Graupel.Adaptive.Keygen.Proof.ManyRounds.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Hides
/-! # Many key generations on real messages: the tosses become ideal for one party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Common.Channels (win)
open Graupel.Keygen.Links (both inLeft win_inLeft)
open Graupel.Keygen.Whole.Counting (serve_one)
open Net (Seat)
open Rounds (Joint Toss ground tosses cells_calls tested_calls moves_steps law_inLeft prune₂ win_carried win_recast recast)
open Counting
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N}

def isHash : Move T J F → Bool | .within _ (.hash _) | .early (.hash _) => true | _ => false
def isEarly : Move T J F → Bool | .early (.begin ..) | .early (.reply ..) | .early (.opening ..) => true | _ => false
theorem own_steps {a b : ℕ} (o : Toss J → Bool) (e : ∀ x, (o x).toNat ≤ match x with | .G _ => a | _ => b) (s x u) :
    Law.Calls (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o)) (ownMoves T J F n s x u)
      (a * (isHash x).toNat + 3 * b * (isEarly x).toNat) := by
  have zero {α : Type} {p : Prog (Among T J F ⊕ Rounds.Below J) (Two (Among.Ans T J F) (Rounds.Below.Ans J)) α} {k}
    (e : Law.Calls (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o)) p 0) :
      Law.Calls (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o)) p k := Law.calls_mono e (Nat.zero_le _)
  have early (y : Rounds.Move T J F) := moves_steps (n := n) (P := own T J F s) (o := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) o))
    (a := a) (b := b) (fun _ => trivial) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun x => ⟨e x, fun _ => trivial⟩) u.fallen y u.front
  rcases x with ⟨a, x⟩ | i | ⟨j, i, t⟩ | x
  · refine zero ?_
    rcases x with x | z | x | ⟨i, _ | _⟩ | i | z | _ <;> try exact ⟨le_rfl, fun _ => trivial⟩
    show Law.Calls _ ((u.went i a).elim _ _) 0
    cases u.went i a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · exact zero ⟨le_rfl, fun _ => trivial⟩
  · show Law.Calls _ (Option.elim _ _ _) _
    generalize Option.bind _ _ = y
    rcases y with _ | ⟨y, k, a⟩
    · trivial
    exact zero (calls_ite trivial (calls_add (n := 0) (m := 0) (tested_calls (P := own T J F s) (fun _ => ⟨le_rfl, fun _ => trivial⟩) ..) fun _ =>
      calls_ite trivial ⟨le_rfl, fun _ => trivial⟩))
  · cases x <;> first | trivial | exact Law.calls_map.2 (early _)
attribute [local irreducible] Moulin.Engine.crs in
theorem near_calls {A : Adversary T J F} {qH q M m a b : ℕ} (u : Counted T J F A qH q M m) (o : Toss J → Bool)
    (e : ∀ x, (o x).toNat ≤ match x with | .G _ => a | _ => b) :
    Law.Calls (Sum.elim (fun _ => false) o) (near T J loads F c n Q h A) (a * q + 3 * b * m) := by
  have draws {β : Type} (p : Moulin.Engine.M β) : Law.Calls (Sum.elim (fun _ => false) o)
      (Moulin.Engine.draws p : Prog (Rounds.Below J) (Rounds.Below.Ans J) β) 0 := by
    induction p with
    | ret a => trivial
    | coin n k ih => exact fun i _ => ih i
    | ask x k ih => cases x; exacts [ih _, fun i _ => ih i, fun i _ => ih i]
  refine calls_le (draws _) (fun s => calls_add (m := 0) (serve_one (fun x v => ?_)
    (serve_pair (own_steps o e s) (u.hashes s) (u.early s) _) _) fun _ => cells_calls o _) (by simp)
  rcases x with x | z
  · cases x <;> first | exact cells_calls o _ | exact calls_ite (Law.calls_map.2 (cells_calls o _)) (cells_calls o _)
  · exact Law.calls_map.2 (calls_call _ le_rfl)
attribute [local irreducible] near in
theorem hides : Hides := fun T N J loads E F c n Q A qH q M m _ _ most u h => by
  rw [win_inLeft, win_inLeft]
  refine (win_carried (h := h) _).trans ?_
  rw [win_recast, win_recast]
  have count {a b} (o : Tosses.Call (J.plan {h}) → Bool) (o' : Toss J → Bool) (e : ∀ x, (o' x).toNat ≤ match x with | .G _ => a | _ => b)
      (e' : ∀ x, Law.Calls o (recast J h x) (1 * (o' x).toNat)) := calls_via (law_inLeft (ground J)
        (near_calls (loads := loads) (c := c) (n := n) (Q := Q) (h := h) u o' e) fun _ => none) e'
  obtain ⟨p, one, two, same⟩ := prune₂
    (count (a := 1) (b := 0) (· matches .G _) (· matches .G _) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (count (a := 0) (b := 1) (fun x => !(x matches .G _)) (fun x => !(x matches .G _)) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
  rw [win, win, same, same]
  have := Tosses.claim (J.plan {h}) p (1 * (1 * q + 3 * 0 * m)) (1 * (0 * q + 3 * 1 * m))
    (by convert one using 2 with x; cases x <;> rfl) (by convert two using 2 with x; cases x <;> rfl)
  rw [wins_eq_t, wins_eq_t] at this
  refine this.trans (add_le_add_right ?_ _)
  have card : (Fintype.card Moulin.Engine.Piece : ℝ≥0∞) = 2 ^ 512 := by
    rw [ZMod.card]; unfold Moulin.Engine.pieces; exact Nat.cast_pow ..
  have le : 1 * (1 * q + 3 * 0 * m) + 1 * (0 * q + 3 * 1 * m) * (N + 2) ≤ q + 390 * m := by nlinarith
  have e : ENNReal.ofReal (tosses q m) = 6 * ((q + 390 * m : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
    rw [tosses, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), show (q + 390 * m : ℝ) = (q + 390 * m : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    simp only [ENNReal.ofReal_ofNat]
  rw [e, Tosses.guesses]
  erw [card]
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← add_mul, ← add_mul, show (2 + 2 + 2 : ℝ≥0∞) = 6 by norm_num]
  gcongr
end Graupel.Adaptive.Keygen.ManyRounds
