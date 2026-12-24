import Refine.MoulinMajorityFull.Proof.PlanWitnessMore
import Refine.MoulinMajorityFull.Proof.PlanWitnessPacked
/-! # The translated identification of cheaters and choice of sets take the game's steps

The translated identify gives the verdict of the game's decoding of an inconsistent list (a misfit). Each call of Plan
takes the step of the game's selector, for some choice of least covers that the game allows. So a plan that is fed
sound findings blames cheaters alone, and its failed sets stay within the game's bound. Two differences stand. A pick
gives no set if its searches for a cover reach 2^22 nodes, a bound that the game's searches do not have. This needs
more than 12 parties beyond t, and more than 12 parties that each lie in three or more open disputes. And a pick notes
unreachable parties as silent and picks again.

*Translated.* identify.rs, plan.rs, packed/widen.rs, and the arithmetic of both fields. These calls reach no oracle
and no model of the crate's own.

*Modelled.* The library of Aeneas and Rust.Std (count_ones and trailing_zeros of u128, div_ceil, truncate and is_empty
of Vec, and ? on Option). Allocation succeeds, and a drop is no step.

*Premises.*
- The setup is valid (3 ≤ t ≤ n ≤ 128, at most f = ⌊(t - 1)/2⌋ corrupt parties, the one parameter set), and the
committee's points are 1 to n.
- A misfit has rising parties of the committee, degree f and whole columns of reduced values, and it stands for the
game's shares. The parties blamed so far and the kept pairs do not repeat, and the kept pairs are the selector's, with
the lower party first.
- The plan has the form that new and these calls keep (Sound).
- A finding names parties of the committee, repeats no silent party and pairs two different parties. Its misfit lies
on the picked set, which holds no suspect.
- The parties that the caller lists as reachable belong to the committee, and widen gets a pick on the plan that this
pick left.
- The decoder's x values differ, its values are reduced, and its sizes fit a word.
- Over the life of a plan, each finding follows the pick that gave its set. It is empty, or it is sound and not empty
(FairOn). Each unreachable party counts as faulty.
- Sound blame needs at most f cheaters in the committee. The bound on failed sets also needs them among at most n - t
faulty parties.

*Left out.* The coordinator's own steps, so nothing here shows that its findings meet these premises. Findings on sets
that the plan did not pick. A count of the sets dropped for an unreachable party, and which picks stop at the bound on
work. Witnesses of a plan that gives no further set or stops, of a failure on parties past the pick's set, of an
unreachable helper, and of widening a plain batch. Derived calls such as clone, time and memory. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Polynomial moulin_majority_full

/-- For a scalar type that computes in a field (Arith), reduced values, distinct xs and sizes that fit a word, decode
gives the one polynomial within the degree bound that misses at most errors of the points (xs i, ys i). It gives none
exactly where the lengths differ, the points are fewer than degree + 1 + 2 errors, or no such polynomial exists. -/
def DecodeMeets : Prop := ∀ {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K) (xs ys : Slice F)
  (degree errors : Usize), A.Good xs.val → A.Good ys.val → (xs.val.map A.val).Nodup → degree.val + 2 * errors.val + 2 ≤ Usize.max →
  identify.decode I xs ys degree errors ⦃ r => match r with
    | some a => A.Good a.val ∧ a.val.length = degree.val + 1 ∧ ys.val.length = xs.val.length ∧
        degree.val + 1 + 2 * errors.val ≤ xs.val.length ∧ Judge.misses (A.poly a.val) (A.pts xs.val ys.val) ≤ errors.val ∧
        ∀ B : K[X], B.natDegree ≤ degree.val → Judge.misses B (A.pts xs.val ys.val) ≤ errors.val → B = A.poly a.val
    | none => ys.val.length ≠ xs.val.length ∨ xs.val.length < degree.val + 1 + 2 * errors.val ∨
        ∀ B : K[X], B.natDegree ≤ degree.val → errors.val < Judge.misses B (A.pts xs.val ys.val) ⦄
/-- The calls that read a plan give its fields. -/
def ReadsMeet : Prop := ∀ P : plan.Plan, plan.Plan.impl.identified P = ok P.identified.deref ∧ plan.Plan.impl.pairs P = ok P.pairs.deref ∧
  plan.Plan.impl.queue P = ok P.queue.deref ∧ plan.Plan.impl.suspects P = ok P.suspects.deref ∧
  plan.Plan.impl.wide P = ok P.wide ∧ plan.Plan.impl.bounded P = ok P.bounded
/-- Plan::new returns on all sizes, and gives a plan only for 3 ≤ t ≤ n ≤ 128. -/
def NewRefuses : Prop := ∀ n t attempts : Usize,
  plan.Plan.new n t attempts ⦃ o => o.isSome → 3 ≤ t.val ∧ t.val ≤ n.val ∧ n.val ≤ 128 ⦄
/-- In a valid setup, a committee whose points are 1 to n has its map from points to parties. -/
def CommitteesMap : Prop := ∀ (G : Setup) ρ n, G.Ok → 1 ≤ n → (G.members ρ).image G.point = Icc 1 n → ∃ σ, Committee G ρ n (G.threshold ρ) σ

/-- The claims on identification, the decoder, the calls of the plan and its history, and inputs that meet their premises. -/
structure Claims : Prop where
  identification : IdentifyMeets ∧ IdentifyRefuses
  decode : DecodeMeets ∧ Nonempty Fields
  plan : PlanMeets ∧ Widens ∧ NewRefuses ∧ ReadsMeet
  history : FollowsHistory ∧ SelectionBoundOnCode ∧ SelectionSoundOnCode
  met : CommitteesMap ∧ IdentifyMet ∧ PlanMet ∧ SilentMet ∧ UnlinkedMet ∧ WideMet ∧ PackedMet

/-- DecodeMeets holds. -/
theorem decode_meets : DecodeMeets := fun A xs ys degree errors hx hy hd hn => by
  obtain ⟨r, e, h⟩ := spec_imp_exists (decode_spec A xs ys degree errors hx hy hd hn)
  have h' := of_ok (decode_one A xs ys degree errors hx hy hd hn) e
  rw [e, spec_ok]
  rcases r with _ | a
  exacts [h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h' a rfl⟩]
/-- All of them hold. -/
theorem claims : Claims :=
  have ⟨h1, h2, h3, h4⟩ := identify_plan_all
  ⟨⟨h1, h2⟩, ⟨decode_meets, ⟨fields⟩⟩, ⟨h3, widens, new_refuses, plan_reads⟩, h4, fun _ _ _ => exists_committee, identify_met, plan_met, silent_met, unlinked_met, wide_met, packed_met⟩
end Refine.MoulinMajorityFull.Plan
