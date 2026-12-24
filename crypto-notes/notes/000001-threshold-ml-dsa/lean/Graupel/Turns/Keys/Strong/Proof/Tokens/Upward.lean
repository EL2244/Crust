import Graupel.Proof.Strong.Release.Upward
import Graupel.Turns.Keys.Proof.Tokens.Through
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the calls of the game on single attempts -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Call Tokens.Op Tokens.Call.isOra Tokens.Op.isOra)
open Graupel.Proof.Two.Whole.Wide.Tokens (Links op)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.Release.Marks (steerAt_fst brief_against)
open WithTokens (below₂ counts_both)
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps}
theorem answering_fst (T) (x : Tokens.Call C S) (s) : Prod.fst <$> answering R N T x s = Whole.Wide.Tokens.answer R N T x s := by
  cases x
  case steer n i y =>
    simp only [answering, Whole.Wide.Tokens.answer]
    cases s.tries n i <;> try rfl
    refine (Text.then_map ..).trans (congrArg _ (funext fun o => ?_))
    cases o
    · rfl
    · dsimp only; rw [← steerAt_fst, Text.map_twice, Text.map_twice]
  all_goals exact (Text.map_twice ..).trans (id_map _)
variable {R N} in
theorem mem_freed {κ T} {L : Book S} {x} : x ∈ freed R N κ T L ↔ ∃ c ∈ L.1, ∃ z, (c.W, c.r, c.a.i, z) ∈ L.2 ∧
    (∀ k ∈ c.W.task.hon R, ∃ d ∈ L.1, d.a.party = k ∧ d.lock T = c.lock T ∧ d.Holds κ T) ∧ c.Holds κ T ∧
      (c.W.mu, (c.W.rid N, c.a.i), z) = x := by
  simp only [freed, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨c, n⟩, ⟨m, a, b, e⟩, u⟩ => ⟨c, (List.mem_product.1 m).1, _, e ▸ (List.mem_product.1 m).2, a, b, u⟩,
    fun ⟨c, m, z, n, a, b, u⟩ => ⟨(c, _), ⟨List.mem_product.2 ⟨m, n⟩, a, b, rfl⟩, u⟩⟩
variable {R N} in
theorem freed_mono {κ T} {L L' : Book S} (a : L.1 ⊆ L'.1) (b : L.2 ⊆ L'.2) : freed R N κ T L ⊆ freed R N κ T L' := fun _ m =>
  let ⟨c, u, z, n, all, e⟩ := mem_freed.1 m
  mem_freed.2 ⟨c, a u, z, b n, fun k v => let ⟨d, p, q⟩ := all k v; ⟨d, a p, q⟩, e⟩
variable (C) (H : ℕ)
theorem steps_booking {c : Tokens.Op C S ⊕ Empty → Bool} {w}
    (k : (Whole.Wide.Tokens.control R N C Sign.Output).Steps Tokens.Call.isOra c (fun _ => True) w) :
    (booking R N C).Steps Tokens.Call.isOra c (fun _ => True) w :=
  Up.steps_of (fun _ => trivial) (fun x s hx => Law.calls_map.2 ((Law.calls_map (f := Prod.fst)).1
    ((answering_fst R N _ x s.1.2).symm ▸ Law.calls_map.1 (Law.calls_iff.2 (k.host x s.1 hx trivial))))) fun _ _ => trivial
theorem counts_booking : Proof.Up.Counts (booking R N C) Tokens.Call.isOra Tokens.Op.isOra id 32 128 :=
  have k := Whole.Wide.Tokens.counts_control R N C Sign.Output
  ⟨k.some.elim fun s => ⟨(s, [], [])⟩, fun x s hx => by
    cases x <;> try cases hx
    exact ⟨op (.ora _), rfl, fun _ => weigh_below rfl le_rfl⟩, steps_booking R N C k.calls, steps_booking R N C k.sends⟩
theorem counts_shares₀ : Proof.Up.Counts (shares₀ R N C H) Tokens.Op.isOra Commit.Call.isOra id 6 1 :=
  have k (l) := Whole.Wide.Tokens.counts_shares R N C H (fun (a : Sign.Output) _ _ => a) (brief_against (E := E) l)
  ⟨(k []).some, (k []).profile, ⟨(k []).calls.first, (k []).calls.host, fun _ s i => (k _).calls.last _ s i⟩,
    ⟨(k []).sends.first, (k []).sends.host, fun _ s i => (k _).sends.last _ s i⟩⟩
end
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)
theorem counts_listing : Proof.Up.Counts (listing F Z o C) (below₂ Tokens.Call.isOra) (below₂ Tokens.Op.isOra) id 32 128 :=
  counts_both o (counts_booking ..) (by decide)
theorem counts_shares : Proof.Up.Counts (shares F Z o C) (below₂ Tokens.Op.isOra) Commit.Call.isOra id 6 1 := by
  unfold shares
  refine IdealKeygen.counts_twice ?_
  exact counts_shares₀ ..
end Graupel.Turns.Keys.Strong.Tokens
