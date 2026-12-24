import Graupel.Proof.Strong.Release.Picks
import Graupel.Turns.Keys.Strong.Proof.Tokens.MirrorPicks
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the two goals at a fixed table -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.OneMore.Up (Fine yields_mapM yields_accepts)
open Graupel.Release.Marks.Up (spot)
open Graupel.Proof.Sign (Yields yields_recompute)
open Graupel.Turns.Whole.Mirror.Booked (pickedVal fixed_picked)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (g : (z : Crew.Oracle) → z.Ans) (l : List Whole.Pass.Entry)

/-- What the goal byPoints means at the table g. -/
def Off (a : Listed) (w : Log (Whole.scheme F Z)) : Prop :=
  let ok := Fine (fun y => g (.inl (.H y))) a.1.key a.2.1; let point := spot (fun z => g (.inl z)) a.1.key a.2.1
  (Whole.model F Z).Protects w true a.1 ∧ ((∃ s ∈ a.2.2, ok s ∧ point s ∉ pickedVal g l w a.1 a.2.1) ∨
    ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, ok s ∧ ok s' ∧ s ≠ s' ∧ point s = point s')
/-- What the goal oneMore means at the table g. -/
def More (a : Listed) (w : Log (Whole.scheme F Z)) : Prop := (∀ s ∈ a.2.2, Fine (fun y => g (.inl (.H y))) a.1.key a.2.1 s) ∧
  a.2.2.Nodup ∧ (Whole.model F Z).Protects w true a.1 ∧ excused F Z l w a.1 a.2.1 < a.2.2.length
theorem yields_hash {δ : Type} (y) : Yields (fixed g : Prog _ _ δ → _) (ora (.H y)) (g (.inl (.H y))) := fun _ => rfl
theorem fixed_byPoints (a) (c : Config (Whole.scheme F Z)) : fixed g (byPoints F Z l a c) = .pure (Off F Z g l a c.log) := by
  obtain ⟨h, m, L⟩ := a
  let v (y : Bytes) : Out := g (.inl (.H y))
  have u (y) : Yields (fixed g : Prog _ _ Prop → _) (ora (.H y)) (v y) := yields_hash g y
  have one (s) : Yields (fixed g : Prog _ _ Prop → _) (accepts (fun y => ora (.H y)) 55 h.key m s >>= fun ok =>
      recompute (fun y => ora (.H y)) h.key m s >>= fun r => pure (s, ok, r.1 ++ w1Encode r.2.1))
      (s, Fine v h.key m s, Hops.Core.muOf v h.key m ++ w1Encode (Hops.Core.highOf v h.key s)) :=
    (yields_accepts u _ _ s).bind ((yields_recompute u h.key m s).bind (by exact .pure _))
  refine (yields_mapM one L _).trans ((Yields.of_fixed (fixed_picked ..) _).trans (congrArg PMF.pure ?_))
  simp only [Off, List.mem_map, exists_exists_and_eq_and, spot, v]
theorem fixed_oneMore (a) (c : Config (Whole.scheme F Z)) : fixed g (oneMore F Z l a c) = .pure (More F Z g l a c.log) :=
  (yields_mapM (yields_accepts (v := fun y => g (.inl (.H y))) (yields_hash g) a.1.key a.2.1) a.2.2 _).trans
    (congrArg PMF.pure (by simp only [More, List.forall_mem_map]))
end Graupel.Turns.Keys.Strong.Tokens
