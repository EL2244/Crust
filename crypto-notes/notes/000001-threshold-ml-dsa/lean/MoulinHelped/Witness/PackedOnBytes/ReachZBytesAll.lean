import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Witness.PackedOnBytes.ReachZBytesLap
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does keyOf)
namespace OnBytes
variable {tab : Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes}

theorem first_round {g T B rid wd key v} (u : KeyRun g T B rid wd key v) {L : Low Below g h} {w m} (b : Begun tab L pk 5 w m) :
    ∃ κ A q p ν ct, let S : Script := ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩
      S.Ok ∧ (∀ i, (ν i).length = 64) ∧ Round S ct tab L pk 0 ∅ w m := by
  obtain ⟨b1, b2, b3, b4, -, b6, b7, b8, b9, b10, b11⟩ := b
  have lk (j : Sit) : ∃ l, w.links[j.val]? = some l := ⟨_, List.getElem?_eq_getElem (by rw [b4]; exact j.2)⟩
  choose lk hl using lk
  have seat (j) : (lk j).party = j := Fin.ext (b11 _ _ (hl j)).1
  obtain ⟨κ, A, q, p, ok⟩ := script_of u fun j => (lk j).nonce
  have zero (j) : B 0 j = {} ∧ p 0 j = .send {} ((tK.plan.party tK j).cont.getD fun _ _ => .fail) := by
    obtain ⟨m, k, a, -, c, -⟩ := ok.early 0 (by omega) j
    have e : p 0 j = .send {} _ := ok.first j
    cases a.symm.trans e
    exact ⟨(c ⟨0, 0, 0⟩ ⟨fun h => by omega, fun h => by omega⟩).symm, e⟩
  refine ⟨κ, A, q, p, _, fun j i => ((lk j).sent i).1, ok, fun i => (b11 _ _ (hl i)).2.2.2.2.2.2.2.2.2.2.1, b1, b2, b4,
    ⟨⟨fun j => .inl j.val, ⟨⟨b7, .inl b8, b9, fun a m => ?_, by rw [b6]; simp [GameState.init]⟩, fun _ _ e => Fin.ext (Sum.inl.inj e), fun j => ?_⟩,
      fun j => ⟨_, hl j, ?_⟩⟩, fun c l e _ => (b11 c l e).1.symm⟩, by simp [b3], fun j e => by simp [lvl] at e⟩
  · obtain ⟨c, e⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨j, -, rfl⟩ := b10 c a e; rfl
  · refine ⟨⟨by simp [lvl], _, List.getElem?_eq_getElem (by rw [b9]; exact j.2), ?_⟩, fun e => by simp [lvl] at e⟩
    obtain ⟨i, e, a⟩ := b10 _ _ (List.getElem?_eq_getElem (by rw [b9]; exact j.2 : j.val < _))
    obtain rfl : i = j := Fin.ext e
    rw [a]
    exact ⟨rfl, rfl, fun e => by simp [lvl] at e, fun e => by simp [lvl] at e, rfl, _, _, (zero i).2, rfl,
      congrArg (fun y : Message Tri => some (({} : Outgoing Tri (PartyState Tri)), y)) (zero i).1.symm⟩
  · obtain ⟨-, r2, r3, r4, r5, r6, r7, r8, r9, r10, -, r12, r13, r14⟩ := b11 _ _ (hl j)
    exact ⟨⟨seat j, r2, r3, r6, r7, r8, rfl, fun e => by simp [lvl] at e, r14⟩, r4, r5, fun _ => ⟨r10, r9.trans (zero j).1.symm⟩,
      fun _ => ⟨r13, fun i ne => ⟨rfl, r12 i (by rwa [seat j])⟩⟩⟩
end OnBytes
end MoulinHelped.ByteMove.PkWit.R5
