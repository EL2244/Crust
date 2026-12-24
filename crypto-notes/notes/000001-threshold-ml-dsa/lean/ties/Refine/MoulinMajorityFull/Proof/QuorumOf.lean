import Refine.MoulinMajorityFull.Proof.Quorum
open MoulinMajority
open moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

def CommitteeHead (r : Committee) (f n : ℕ) : Prop :=
  ∃ a b, r.val[0]? = some a ∧ r.val[1]? = some b ∧ 1 ≤ a.val ∧ (a.val - 1) / 2 = f ∧ b.val = n

theorem quorum_vec_clone (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

open Classical in
@[step] theorem quorum_of_spec {t : MoulinMajority.Task G} (task : task.Task) (roster : Committee) (new : Option Committee)
    (hk : task.kind = kindOf t) (hs : task.parties.val.map (·.val) = t.partyList.map G.point)
    (hr : ∃ n, CommitteeHead roster t.f n)
    (hn : match new with | none => t.receivers.card = 0 ∧ newF t = 0 | some r => CommitteeHead r (newF t) t.receivers.card)
    (hp : t.slots ≠ 0 → task.k.val = t.slots ∧ min task.w.val t.partyList.length = t.signers.card ∧ 2 * t.f + 1 ≤ t.signers.card) :
    quorum.Quorum.of task roster new ⦃ c => QuorumIs c t ⦄ := by
  obtain ⟨n, a, b, ha, -, a1, af, -⟩ := hr
  obtain ⟨h0, g0⟩ := List.getElem?_eq_some_iff.1 ha
  unfold quorum.Quorum.of Committee.n Committee.f Committee.t
  simp only [quorum_vec_clone, bind_tc_ok]
  have len : task.parties.val.length = t.partyList.length := by simpa using congrArg List.length hs
  have card : t.parties.card = t.partyList.length := by simp [Task.partyList]
  have le := signers_le t
  have pk := hk ▸ kindOf_packed (t := t)
  have facts (k w : Usize) (e : if task.kind = .Packed then k.val = task.k.val ∧ w.val = min task.w.val task.parties.val.length
      else k.val = 1 ∧ w.val = task.parties.val.length) : k.val = (if t.slots = 0 then 1 else t.slots) ∧ w.val = t.signers.card ∧
      min t.signers.card (2 * t.f + 1) = min t.parties.card (2 * t.f + 1) := by
    by_cases z : t.slots = 0
    · rw [if_neg fun x => pk.1 x z] at e
      rw [if_pos z, signers_of_zero z]; exact ⟨e.1, by omega, rfl⟩
    · rw [if_pos (pk.2 z)] at e
      obtain ⟨p1, p2, p3⟩ := hp z
      rw [if_neg z]; omega
  have close (c : quorum.Quorum) a b c' d e f (g : _ ∧ _ ∧ _) : QuorumIs c t := ⟨a, b, c', d, e, f, g.1, g.2.1, g.2.2⟩
  cases new with
  | none =>
    obtain ⟨c0, f0⟩ := hn
    cases e : task.kind <;> simp only [e, reduceCtorEq, if_false, if_true] at facts <;> step*
    all_goals simp only [g0] at *
    all_goals first
      | scalar_tac
      | (refine close _ (e ▸ hk) hs ?_ ?_ ?_ ?_ (facts _ _ ?_) <;>
          first | scalar_tac | simp [Array.repeat])
  | some r =>
    obtain ⟨a', b', ha', hb', a1', af', bn'⟩ := hn
    obtain ⟨h0', g0'⟩ := List.getElem?_eq_some_iff.1 ha'
    obtain ⟨h1', g1'⟩ := List.getElem?_eq_some_iff.1 hb'
    have l1 : 1 < r.val.length := (List.getElem?_eq_some_iff.1 hb').1
    cases e : task.kind <;> simp only [e, reduceCtorEq, if_false, if_true] at facts <;> step*
    all_goals simp only [g0, g0', g1'] at *
    all_goals first
      | scalar_tac
      | (refine close _ (e ▸ hk) hs ?_ ?_ ?_ ?_ (facts _ _ ?_) <;>
          first | scalar_tac | simp [Array.repeat])
end Refine.MoulinMajorityFull
