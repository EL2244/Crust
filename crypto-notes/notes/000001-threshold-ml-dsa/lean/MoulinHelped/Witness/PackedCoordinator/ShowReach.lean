import MoulinHelped.Proof.PostPlan
import MoulinHelped.Witness.PackedCoordinator.ShowNine
import MoulinHelped.Witness.Runs.MoreJudgeAll
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

theorem holders_tn8 (key : KeyInfo) : (tn key).holders = W7.toFinset := by
  have e : (tn key).holders = (S9.toFinset.filter fun j => nine8.point j ∈ sz8.signers) ∪ (((S9.toFinset \ S9.toFinset.filter
      fun j => nine8.point j ∈ sz8.signers).sort (· ≤ ·)).take (7 - #(S9.toFinset.filter fun j => nine8.point j ∈ sz8.signers))).toFinset := rfl
  rw [e]; decide

theorem s8_rounders (key : KeyInfo) (hs : Sized (tn key)) : s8 ∉ (tn key).rounders := fun h => by
  have := hs.sizes.2.2.2.2.2.2.2.1 (hs.sizes.2.2.2.2.2.2.2.2.1 h)
  rw [holders_tn8] at this
  exact absurd this (by decide)

def actsR (key : KeyInfo) (B : ℕ → Party nine8 → Message nine8) (d : ℕ → Pair) (e : ℕ) : CorruptReply nine8 :=
  More.saying key fun j => if j ∈ nine8.corrupt then (if e = 19 then .disclosed 0 d else if 2 ≤ e ∧ e ≤ 18 then .sent (B (e - 1) j)
    else .quiet) else .quiet
theorem W7_cons8 : W7 = s0 :: W7.tail := rfl

theorem life_moved {g : Oracles} {xs : List (Move nine8)} {key : KeyInfo} {B : ℕ → Party nine8 → Message nine8} {d : ℕ → Pair}
    (hkey : key.committee = 0) {F : Finding nine8} (hy : F.misfit = none) {m' : CoordRuns nine8} {z z' : GameState nine8} {e' : ℕ}
    (h : More.Goes g (More.listed xs (actsR key B d)) (batch S9 s0 key sz8 0) {} ((1 + 1 : ℕ), z)
      (some F, false) m' (e', z')) :
    More.Goes g (More.listed xs (actsR key B d)) (lifetime key 4 1 {}) {} ((0 + 1 : ℕ), z)
      (Selector.note 0 { allowed := S9 } W7 F, [(S9, F)]) m' (e', z') := by
  simp only [lifetime]
  refine (More.Goes.hear xs _ _ _ 0 z).bind ?_
  rw [show (actsR key B d (0 + 1)).search = textSearch from rfl, hkey, pick_nine8, W7_cons8]
  dsimp only
  rw [← W7_cons8, widen_nine8]
  dsimp only
  refine More.Goes.bind h ?_
  simp only [hy, Option.isSome_none, Bool.false_eq_true, if_false, Option.elim, Option.map, Option.toList,
    List.singleton_append]
  exact (More.Goes.pure _ _ _).bind (More.Goes.pure _ _ _)
end MoulinHelped.Packed.CoordinatorWitness.Show
