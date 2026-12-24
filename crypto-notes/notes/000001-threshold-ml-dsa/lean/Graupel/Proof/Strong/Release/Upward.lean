import Graupel.Proof.Release.Upward
import Graupel.Proof.Strong.Release.Steer
open Common.Hop Graupel.Proof Graupel.Reductions
/-! # Graupel: the calls of the game on single attempts, and the test against the list of released attempts -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common
open Common (onBelow)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up (Counts calls_narrow unmarked seals)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) (C : Sign.Caps) (H : ℕ)

theorem Outruns.mono {l l' : List Done} (sub : l' ⊆ l) {mu L} (h : Outruns l mu L) : Outruns l' mu L :=
  h.imp (fun ⟨e, m, u⟩ => ⟨e, m, fun τ v => u τ (sub v)⟩)
    (Set.ncard_le_ncard (fun _ v => Exists.imp (fun _ v => sub v) v) (Set.toFinite _)).trans_lt
theorem fixed_against (g : (z : Sign.Top) → z.Ans E) (l o pk m) : fixed g (against (E := E) l o pk m) =
    .pure (decide (∃ f ∈ o, Outruns l (Hops.Core.muOf (Up.hashOf g) pk f.1) (OneMore.unpack f.2.ct))) := by
  have hash (y) : Sign.Yields (fixed g : Prog _ _ Bool → _) (Up.hashing call y) (Up.hashOf g y) := fun _ => rfl
  cases o with
  | none => exact congrArg PMF.pure (decide_eq_false fun ⟨_, e, _⟩ => nomatch e).symm
  | some f =>
    exact ((Sign.yields_digest hash _ _).map _).fixed.trans (congrArg PMF.pure (decide_eq_decide.2
      ⟨fun u => ⟨f, rfl, u⟩, fun ⟨_, e, u⟩ => by cases e; exact u⟩))
theorem against_le (g : (z : Sign.Top) → z.Ans E) {l l' : List Done} (sub : l' ⊆ l) (o pk m m') :
    fixed g (against (E := E) l o pk m) true ≤ fixed g (against (E := E) l' o pk m') true := by
  rw [fixed_against, fixed_against]
  exact Hops.Core.pure_le fun u => decide_eq_true ((of_decide_eq_true u).imp fun _ v => ⟨v.1, v.2.mono sub⟩)
theorem brief_against (l : List Done) : Proof.Whole.Wide.Brief (against (E := E) l) := fun o pk _ => by
  cases o
  exacts [⟨trivial, trivial⟩, ⟨fun _ _ => trivial, ⟨(by decide : 1 ≤ 6), fun _ => ⟨(by decide : 1 ≤ 5), fun _ => trivial⟩⟩⟩]
theorem steps_control {c : Op C S ⊕ Empty → Bool} {w} (k : (Reductions.control R N C Sign.Output).Steps Wide.Call.isOra c (fun _ => True) w) :
    (control R N C).Steps Wide.Call.isOra c (fun _ => True) w :=
  Up.steps_of (fun _ => trivial) (fun x s hx => Law.calls_map.2 ((Law.calls_map (f := Prod.fst)).1
    ((answering_fst R N _ x s.1.2).symm ▸ Law.calls_map.1 (Law.calls_iff.2 (k.host x s.1 hx trivial))))) fun _ _ => trivial
theorem counts_control : Counts (control R N C) Wide.Call.isOra Op.isOra id 32 128 :=
  have k := Wide.counts_control R N C Sign.Output
  ⟨k.some.elim fun s => ⟨(s, [], [])⟩, fun x s hx => by
    cases x <;> try cases hx
    exact ⟨op (.ora _), rfl, fun _ => weigh_below rfl le_rfl⟩, steps_control R N C k.calls, steps_control R N C k.sends⟩
theorem counts_shares : Counts (shares R N C H) Op.isOra Commit.Call.isOra id 6 1 :=
  have k (l) := Wide.counts_shares R N C H (fun (a : Sign.Output) _ _ => a) (brief_against (E := E) l)
  ⟨(k []).some, (k []).profile, ⟨(k []).calls.first, (k []).calls.host, fun _ s i => (k _).calls.last _ s i⟩,
    ⟨(k []).sends.first, (k []).sends.host, fun _ s i => (k _).sends.last _ s i⟩⟩
theorem upward : Upward := fun C H E S R N A u x e M l => by
  have k := counts_control R N C; have k' := counts_shares R N C H
  have s := k.sent l.sends
  have room : 6 * (128 * (M + 2) + 2) ≤ Up.own M - 32 * (M + 2) := by unfold Up.own; omega
  refine ⟨calls_narrow (fun y hy => ?_) (Law.calls_mono (k'.sent s ()) (one_mul _).le), k'.gains s room (k.gains l.sends le_rfl l.gains), ?_⟩
  · cases y <;> first | rfl | cases hy
  · exact (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k'.some k'.profile (k'.own s room)
      ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k.some k.profile (k.own l.sends le_rfl) l.parts)
end Graupel.Release.Marks
