import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem pair_sublist {α : Type} (l : List α) {j j' : ℕ} (hjj : j < j') (hj' : j' < l.length) :
    List.Sublist [l[j], l[j']] l := by
  have e : l = l.take j' ++ l.drop j' := (List.take_append_drop j' l).symm
  have h1 : List.Sublist [l[j]] (l.take j') := List.singleton_sublist.2 (by
    rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩)
  have h2 : List.Sublist [l[j']] (l.drop j') := List.singleton_sublist.2 (by
    rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩)
  have := h1.append h2
  rw [← e] at this
  simpa using this

variable {F : List (Usize × Reveal × packed.program.Ends)}
  {named : List (Usize × Reveal × packed.program.Ends)} {a b : ℕ}

theorem named_pair (hcons : (named.take a).drop b = F.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie])
    {j j' : ℕ} (hjj : j < j') (hj' : j' < F.length)
    (hp : (F[j]).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) (hp' : (F[j']).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) :
    List.Sublist [F[j], F[j']] named := by
  have hs := pair_sublist F hjj hj'
  have hf : List.Sublist [F[j], F[j']] (F.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) := by
    have := hs.filter (fun x => decide (x.2.1.kind ∈ [Kind.Square, .Mixed, .Nx, .Tie]))
    rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_pos (by simpa using hp'), List.filter_nil] at this
    exact this
  rw [← hcons] at hf
  exact hf.trans ((List.drop_sublist _ _).trans (List.take_sublist _ _))

theorem square_once (hcons : (named.take a).drop b = F.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie])
    (hsq : ∀ e ∈ named.tail, e.2.1.kind ≠ .Square) {j j' : ℕ} (hj : j < F.length) (hj' : j' < F.length)
    (hk : (F[j]).2.1.kind = .Square) (hk' : (F[j']).2.1.kind = .Square) : j = j' := by
  by_contra hne
  have key : ∀ {i i'} (hii : i < i') (hi : i < F.length) (hi' : i' < F.length), (F[i]).2.1.kind = .Square →
      (F[i']).2.1.kind = .Square → False := by
    intro i i' hii hi hi' h1 h2
    have hs := named_pair hcons hii hi' (by simp [h1]) (by simp [h2])
    have hc := hs.countP_le (p := fun x => decide (x.2.1.kind = Kind.Square))
    have hn : named.countP (fun x => decide (x.2.1.kind = Kind.Square)) ≤ 1 := by
      cases named with
      | nil => simp
      | cons x l =>
        simp only [List.tail_cons] at hsq
        rw [List.countP_cons, List.countP_eq_zero.2 (fun y hy => by simpa using hsq y hy)]
        split <;> simp
    simp [h1, h2] at hc
    omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key h hj hj' hk hk'
  · exact key h hj' hj hk' hk

theorem q_once (hcons : (named.take a).drop b = F.filter fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie])
    (hnd : (named.filterMap fun e => outNumber e.2.2).Nodup) {j j' : ℕ} (hj : j < F.length) (hj' : j' < F.length)
    (hp : (F[j]).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) (hp' : (F[j']).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie])
    {q : ℕ} (hq : outNumber (F[j]).2.2 = some q) (hq' : outNumber (F[j']).2.2 = some q) : j = j' := by
  by_contra hne
  have key : ∀ {i i'} (hii : i < i') (hi : i < F.length) (hi' : i' < F.length), (F[i]).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
      (F[i']).2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie] → outNumber (F[i]).2.2 = some q →
      outNumber (F[i']).2.2 = some q → False := by
    intro i i' hii hi hi' h1 h2 h3 h4
    have hs := (named_pair hcons hii hi' h1 h2).filterMap (fun e => outNumber e.2.2)
    have := hs.nodup hnd
    simp [List.filterMap_cons, h3, h4] at this
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key h hj hj' hp hp' hq hq'
  · exact key h hj' hj hp' hp hq' hq
end Refine.MoulinMajorityFull.Packed
