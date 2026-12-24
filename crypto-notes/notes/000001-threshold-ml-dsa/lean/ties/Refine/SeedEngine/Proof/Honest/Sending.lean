import Refine.SeedEngine.Proof.Honest.Fills
import Refine.SeedEngine.Proof.Honest.Tapes
import Refine.SeedEngine.Proof.Relay.Chain
/-! # What a message of a prepared target is -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem Party.ends_ok {α : Type} {a : Move α} {b : α} {y : Party} (h : Party.ends a = (.ok b, y)) : a = (.ok b, y) := by
  obtain ⟨e, z⟩ := a
  cases e <;> simp_all [Party.ends]

/-- A prepared target that sends runs a round or Verdict on its own keys. -/
theorem Party.sent {aes k} {x x' : Party} {m : Bytes} (hs : x.stage = .Prepared) (h : x.send aes k = .ok (.ok m, x')) :
    x.On k ∧ ∃ y, (if x.done = rounds x.plan then x.verdict aes k else x.sealedRound k) = .ok (.ok m, y) ∧
      x' = { y with stage := if x.done = rounds x.plan then .Verdict else .Sent
                    mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else y.mem.points w } := by
  obtain ⟨a, e, h⟩ := halts_map.1 h
  obtain rfl := Party.ends_ok h
  unfold Party.message at e
  split at e
  · simp [halts_pure] at e
  · rename_i on
    refine ⟨not_not.1 on, ?_⟩
    simp only [pure_bind] at e
    split at e <;> rename_i c <;> obtain ⟨b, e1, e2⟩ := halts_bind.1 e <;> obtain ⟨b1, b2⟩ := b <;> simp only [halts_pure, Prod.mk.injEq] at e2 <;>
      obtain ⟨rfl, rfl⟩ := e2 <;> exact ⟨b2, by simp [c, e1], by simp [c]⟩

/-- The message of a round, in parts. -/
theorem Party.round_ok {k} {x y : Party} {m : Bytes} (F : OnFields x.plan) (hd : x.done < rounds x.plan) (h : x.round k = .ok (.ok m, y)) :
    (∀ p ∈ places x.plan (x.done + 1), Sends (step x.plan p) x.me → ∀ f ∈ (step x.plan p).form, ∀ w ∈ formWires f, (x.mem.points w).There) ∧
    (∀ p ∈ places x.plan (x.done + 1), x.Owed p) ∧ CoversDraw k (x.done + 1) x.g (bundle x.plan (x.done + 1) .Residue) ∧
    ∃ parts, (((listed (preparers x.plan)).erase x.me).foldlM (init := x.mine.map x.part) fun v l =>
        Party.padded (padTape k l "seed-engine/pad" (le 2 (x.done + 1) ++ x.g)) l (x.me < l) (x.mine.map (step x.plan)) v 0) = some parts ∧
      m = bundles k x.plan x.mem (x.done + 1) x.g ++ (List.zipWith (Party.written x.plan) (x.mine.map (step x.plan)) parts).flatten ∧
      y = { x with mem.handed := fun p => if p ∈ x.mine then .none else x.mem.handed p, lists := ownLists x.plan (x.done + 1) x.me m } := by
  unfold Party.round at h
  obtain ⟨h1, h⟩ := need_bind.1 h
  split at h
  · simp [halts_pure] at h
  · rename_i h2
    obtain ⟨parts, h3, h⟩ := draws_bind.1 h
    split at h
    · rename_i h4
      simp only [halts_pure, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : (x.mine.map (step x.plan)).flatMap (keptStar x.mem.points) = [] := List.flatMap_eq_nil_iff.2 fun s hs => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        exact F.keptStar ((F.mem_places (by omega) hd).1 (List.mem_filter.1 hp).1).1 _
      refine ⟨fun p hp s f hf w hw => h1.1 p hp s f hf w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))),
        fun p hp => not_not.1 fun c => h2 ⟨p, hp, c⟩, h4.1, parts,
        h3, ?_, ?_⟩ <;> simp only [F.ringBytes (r := x.done + 1) (by omega) hd, F.packedStars (r := x.done + 1) (by omega) hd, this, List.append_nil]
    · cases h

/-- Sending, on keys of either kind that match. -/
structure Outgoing (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (x x' : ℕ → Party) (m : ℕ → Bytes) : Prop where
  plain : OnFields P
  keys : Matched P k
  state : ∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).done + 1 = r ∧ (x j).g = g ∧ (x j).stage = .Prepared ∧ Typed P (x j).mem
  sent : ∀ j ∈ allTargets P, (x j).send aes (k j) = .ok (.ok (m j), x' j)
theorem Sending.outgoing {aes P k r g x x' m} (h : Sending aes P k r g x x' m) : Outgoing aes P k r g x x' m :=
  ⟨h.plain, h.keys.elim fun _ a => a.elim fun _ a => a.matched h.plain, h.state, h.sent⟩
instance {aes P k r g x x' m} : Coe (Sending aes P k r g x x' m) (Outgoing aes P k r g x x' m) := ⟨Sending.outgoing⟩

namespace Outgoing
variable {aes P k r g x x' m} (h : Outgoing aes P k r g x x' m) {j : ℕ} (hj : j ∈ allTargets P)
include h hj
theorem on : (x j).On (k j) := (Party.sent (h.state j hj).2.2.2.1 (h.sent j hj)).1
theorem me : (x j).me = j := by rw [← (h.on hj).1, (h.keys j hj).1]
/-- Before the last message a target runs round. -/
theorem round (hr : r ≤ rounds P) : ∃ y, (x j).round (k j) = .ok (.ok (m j), y) ∧
    x' j = { y with stage := .Sent, mem.points := fun w => if w ∈ dropsAt P (r - 1) then .none else y.mem.points w } := by
  obtain ⟨e1, e2, -, e4, -⟩ := h.state j hj
  obtain ⟨-, y, a, b⟩ := Party.sent e4 (h.sent j hj)
  have : (x j).done ≠ rounds (x j).plan := by rw [e1]; omega
  have e3 : (x j).done = r - 1 := by omega
  rw [if_neg this, Party.sealedRound_plain (e1 ▸ h.plain.unguarded)] at a
  exact ⟨y, a, by rw [b, if_neg this, e1, e3]⟩
theorem verdict (hr : r = rounds P + 1) : ∃ y, (x j).verdict aes (k j) = .ok (.ok (m j), y) ∧
    x' j = { y with stage := .Verdict, mem.points := fun w => if w ∈ dropsAt P (r - 1) then .none else y.mem.points w } := by
  obtain ⟨e1, e2, -, e4, -⟩ := h.state j hj
  obtain ⟨-, y, a, b⟩ := Party.sent e4 (h.sent j hj)
  have : (x j).done = rounds (x j).plan := by rw [e1]; omega
  have e3 : (x j).done = r - 1 := by omega
  exact ⟨y, by simpa [this] using a, by rw [b, if_pos this, e1, e3]⟩
end Outgoing

namespace Sending
variable {aes P k r g x x' m} (h : Sending aes P k r g x x' m) {j : ℕ} (hj : j ∈ allTargets P)
include h hj
theorem on : (x j).On (k j) := h.outgoing.on hj
theorem me : (x j).me = j := h.outgoing.me hj
theorem round (hr : r ≤ rounds P) : ∃ y, (x j).round (k j) = .ok (.ok (m j), y) ∧
    x' j = { y with stage := .Sent, mem.points := fun w => if w ∈ dropsAt P (r - 1) then .none else y.mem.points w } := h.outgoing.round hj hr
theorem verdict (hr : r = rounds P + 1) : ∃ y, (x j).verdict aes (k j) = .ok (.ok (m j), y) ∧
    x' j = { y with stage := .Verdict, mem.points := fun w => if w ∈ dropsAt P (r - 1) then .none else y.mem.points w } := h.outgoing.verdict hj hr
end Sending

end Refine.SeedEngine.Batch
