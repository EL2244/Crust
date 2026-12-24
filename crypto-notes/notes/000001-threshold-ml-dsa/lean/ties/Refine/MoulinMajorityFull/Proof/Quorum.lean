import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.AbsQuorum
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.Std.DefaultsSpec
import MoulinMajority.Proof.Packed.Base
/-! # The places of a run's parties

A place counts the parties from 0, first through S and then through the new parties. Quorum::places gives the range of
places of a side and Quorum::len the number of places, if the counts fit a word (Small). placesOf_parties reads each
range as the game's list of the parties of that side. -/
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

/-- The parties of a side, in the order of their places. The coordinator's side has none. -/
def sideParties (t : MoulinMajority.Task G) : Side → List (Party G)
  | .Coordinator => [] | .Rounders => t.rounders.sort (· ≤ ·) | .Dealers => t.dealers | .Old => t.partyList | .New => t.receiverList
  | .All => t.partyList ++ t.receiverList | .Signers => holders t true

/-- The parties of a side that get tags and pieces: in a packed batch with w signers the first w of them, who are signers,
and else all of them. -/
def targetParties (t : MoulinMajority.Task G) (s : Side) : List (Party G) := if t.slots = 0 then sideParties t s else (sideParties t s).take t.signers.card
theorem targetParties_zero {t : MoulinMajority.Task G} (h : t.slots = 0) (s : Side) : targetParties t s = sideParties t s := if_pos h

/-- The number of old and new parties of the task, plus 2 f + 1, fits a word. -/
def Small (t : MoulinMajority.Task G) : Prop := (t.partyList ++ t.receiverList).length + 2 * t.f + 1 ≤ Usize.max

def dealersEnd (t : MoulinMajority.Task G) : ℕ := match t with | .reshare .. => t.partyList.length | _ => min t.partyList.length (2 * t.f + 1)

def placesOf (t : MoulinMajority.Task G) : Side → ℕ × ℕ
  | .Coordinator => (0, 0) | .Rounders => (0, min t.partyList.length (2 * t.f + 1)) | .Dealers => (0, dealersEnd t)
  | .Old => (0, t.partyList.length) | .New => (t.partyList.length, t.partyList.length + t.receiverList.length)
  | .All => (0, t.partyList.length + t.receiverList.length) | .Signers => (0, t.signers.card)

theorem olds_pairwise (t : MoulinMajority.Task G) : t.partyList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
theorem olds_nodup (t : MoulinMajority.Task G) : t.partyList.Nodup := Finset.sort_nodup _ _
theorem rounders_sort (t : MoulinMajority.Task G) : t.rounders.sort (· ≤ ·) = t.partyList.take (2 * t.f + 1) :=
  (List.toFinset_sort _ ((olds_nodup t).sublist (List.take_sublist _ _))).2
    ((olds_pairwise t).sublist (List.take_sublist _ _))
theorem take_min_olds (t : MoulinMajority.Task G) (n : ℕ) : (t.partyList ++ t.receiverList).take (min t.partyList.length n) = t.partyList.take n := by
  rw [List.take_append_of_le_length (min_le_left _ _)]
  rcases le_total t.partyList.length n with h | h
  · rw [min_eq_left h, List.take_length, List.take_of_length_le h]
  · rw [min_eq_right h]
theorem signers_sort (t : MoulinMajority.Task G) : holders t true = t.partyList.take t.signers.card := by
  have all : t.signers = t.parties → holders t true = t.partyList.take t.signers.card := fun e => by
    rw [holders, if_pos rfl, e, List.take_of_length_le (by simp [Task.partyList])]; rfl
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> try exact all rfl
  have nd := (olds_nodup (.batch S key ⟨K, k + 1, w⟩)).sublist (List.take_sublist w _)
  refine ((List.toFinset_sort _ nd).2 ((olds_pairwise _).sublist (List.take_sublist _ _))).trans ?_
  rw [show (Task.batch S key ⟨K, k + 1, w⟩).signers.card = _ from List.toFinset_card_of_nodup nd, List.length_take, ← List.take_take]
  exact congrArg _ List.take_length.symm
theorem signers_le (t : MoulinMajority.Task G) : t.signers.card ≤ t.partyList.length := by
  have := congrArg List.length (signers_sort t)
  simp only [holders, if_true, Finset.length_sort, List.length_take] at this
  omega
theorem signers_of_zero {t : MoulinMajority.Task G} (h : t.slots = 0) : t.signers = t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | rfl | cases h
theorem kindOf_packed {t : MoulinMajority.Task G} : kindOf t = .Packed ↔ t.slots ≠ 0 := by
  cases t <;> simp only [kindOf, Task.slots] <;> (try split) <;> simp_all
theorem old_length {c : Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) : c.old.val.length = t.partyList.length := by
  simpa using congrArg List.length h.old
theorem news_length (t : MoulinMajority.Task G) : t.receiverList.length = t.receivers.card := Finset.length_sort _
@[step] theorem quorum_least_spec (a b : Usize) : least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold least
  split <;> simp only [spec_ok] <;> scalar_tac

@[step] theorem quorum_len_spec {c : Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) (hs : Small t) :
    c.len ⦃ r => r.val = t.partyList.length + t.receiverList.length ⦄ := by
  have a := old_length h
  have b := h.new
  have e := news_length t
  simp only [Small, List.length_append] at hs
  unfold Quorum.len
  step*

theorem quorum_signers_spec {c : Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) :
    c.count .Signers ⦃ r => r.val = t.signers.card ⦄ ∧ c.places .Signers ⦃ r => r.start.val = 0 ∧ r.end.val = t.signers.card ⦄ := by
  have a := old_length h
  have w := h.w
  have le := signers_le t
  have p : c.places .Signers ⦃ r => r.start.val = 0 ∧ r.end.val = t.signers.card ⦄ := by
    rw [Quorum.places]
    by_cases z : t.slots = 0
    · have n : c.kind ≠ .Packed := fun e => kindOf_packed.1 (h.kind ▸ e) z
      have e : t.signers.card = t.partyList.length := by rw [signers_of_zero z]; simp [Task.partyList]
      cases hk : c.kind <;> first | exact absurd hk n | (simp only [bind_tc_ok, Bool.false_eq_true, if_false]; step*)
    · rw [h.kind, kindOf_packed.2 z]
      simp only [bind_tc_ok, if_true]; step*
  refine ⟨?_, p⟩
  rw [Quorum.count]
  step with p
  step*

@[step] theorem quorum_places_spec {c : Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) (hs : Small t) (s : Side) :
    c.places s ⦃ r => r.start.val = (placesOf t s).1 ∧ r.end.val = (placesOf t s).2 ⦄ := by
  have a := old_length h
  have b := h.new
  have e := news_length t
  have f := h.f
  have k := h.kind
  have base := h.base
  have o : t.parties.card = t.partyList.length := by simp [Task.partyList]
  have hs' := hs
  have kp := (quorum_signers_spec h).1
  simp only [Small, List.length_append] at hs
  cases s <;> simp only [placesOf]
  case Signers => exact (quorum_signers_spec h).2
  all_goals rw [Quorum.places]
  · step*
  · step with kp
    step*
  · cases hk : c.kind <;> simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, ← hk] <;>
      cases t <;> simp only [kindOf, hk] at k <;> (try split at k) <;> (try cases k) <;> simp only [dealersEnd] <;>
      (try step with kp) <;> step*
  · step*
  · step with quorum_len_spec h hs'
    step*
  · step with quorum_len_spec h hs'
    step*

theorem placesOf_parties (t : MoulinMajority.Task G) (s : Side) :
    ((t.partyList ++ t.receiverList).drop (placesOf t s).1).take ((placesOf t s).2 - (placesOf t s).1) = sideParties t s := by
  cases s <;> simp only [placesOf, sideParties, List.drop_zero, Nat.sub_zero]
  · simp
  · rw [take_min_olds, rounders_sort]
  · cases t with
    | reshare S a ρ => simp [dealersEnd, Task.dealers, Task.partyList, Task.parties]
    | keygen ρ => simp only [dealersEnd]; rw [take_min_olds]; rfl
    | batch S k K => simp only [dealersEnd]; rw [take_min_olds]; rfl
  · rw [List.take_append_of_le_length (signers_le t), signers_sort]
  · simp
  · simp
  · simp
end Refine.MoulinMajorityFull
