import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Statement.Unsealing
import Refine.SeedEngine.Proof.Run.Base
/-! # Streams of pairs, and the steps of seals on plans with no guards -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {k : ℕ → keys.Keys}

/-- Two holders read one stream under their pair key. -/
theorem Agree.padTape {t setup seed} (h : Agree t setup seed k) {j l : ℕ} (hj : j < t.n.val) (hl : l < t.n.val) (ne : l ≠ j) (label x) :
    padTape (k j) l label x = padTape (k l) j label x := by
  obtain ⟨-, -, a1, a2⟩ := h.fit j hj
  obtain ⟨-, -, b1, b2⟩ := h.fit l hl
  rw [SeedEngine.padTape, SeedEngine.padTape, h.pairs j hj l hl ne, a1, a2, b1, b2, pairTape, pairTape, min_comm, max_comm]
theorem Agree.tape {t setup seed} (h : Agree t setup seed k) {j l : ℕ} (hj : j < t.n.val) (hl : l < t.n.val) (ne : l ≠ j) (label x) :
    tape (k j) l label x = tape (k l) j label x := by
  rw [tape_plain (h.fit j hj).1.plain, tape_plain (h.fit l hl).1.plain, h.padTape hj hl ne]
theorem Agree.matched {setup seed} (A : Agree P.terms setup seed k) (h : Framed P) : Matched P k := fun j hj => by
  obtain ⟨a0, -, a1, a2⟩ := A.fit j (h.target_lt hj)
  refine ⟨a1, fun l hl ne => ?_⟩
  obtain ⟨b0, -, -, b2⟩ := A.fit l (h.target_lt hl)
  exact ⟨Aeneas.Std.Array.ext _ _ (bytes_injective (a2.trans b2.symm)), A.pairs j (h.target_lt hj) l (h.target_lt hl) ne,
    by rw [markOf_plain a0.plain, markOf_plain b0.plain]⟩
theorem Matched.tape (h : Matched P k) {j l : ℕ} (hj : j ∈ allTargets P) (hl : l ∈ allTargets P) (ne : l ≠ j) (label x) :
    tape (k j) l label x = tape (k l) j label x := by
  obtain ⟨a, b, c⟩ := (h j hj).2 l hl ne
  simp only [SeedEngine.tape, padTape, pairTape, (h j hj).1, (h l hl).1, a, b, c, min_comm j l, max_comm j l]

theorem unsealed_plain (h : P.seals = none) (r g m) : unsealed P r g m = m := if_pos (guards_none h)
theorem sumTo_plain (h : P.seals = none) (r m v) : sumTo P r m v = [] := if_neg fun c => c.1 (guards_none h)

namespace Party
variable {x : Party} {k : keys.Keys}
theorem seal_plain (h : x.plan.seals = none) (k out) : x.seal k out = (out, x) := by
  simp [Party.seal, guards_none h, sealers_none h, listers_none h]
/-- A seal changes the sum of tags alone. -/
theorem seal_state (x : Party) (k out) : ∃ s, (x.seal k out).2 = { x with sum := s } := by
  unfold Party.seal
  dsimp only
  split
  exacts [⟨_, rfl⟩, ⟨x.sum, rfl⟩]
theorem round_keeps {a} (h : x.round k = .ok a) : ∃ l u s, a.2 = { x with mem.handed := u, lists := l, mem.stars := s } := by
  unfold Party.round at h
  obtain ⟨-, h⟩ := need_bind.1 h
  split at h
  · cases halts_pure.1 h; exact ⟨_, _, _, rfl⟩
  · obtain ⟨parts, -, h⟩ := draws_bind.1 h
    split at h
    · cases halts_pure.1 h; exact ⟨_, _, _, rfl⟩
    · cases h
theorem sealedRound_ok {m y} (h : x.sealedRound k = .ok (.ok m, y)) : ∃ b z, x.round k = .ok (.ok b, z) ∧ z.seal k b = (m, y) := by
  obtain ⟨⟨e, z⟩, e1, e2⟩ := halts_map.1 h
  cases e with
  | ok b => exact ⟨b, z, e1, by simpa [Prod.ext_iff] using e2⟩
  | error _ => cases e2
theorem sealedRound_plain (h : x.plan.seals = none) (k) : x.sealedRound k = x.round k := by
  unfold Party.sealedRound
  cases e : x.round k with
  | error _ => rfl
  | ok a =>
    obtain ⟨l, u, s, e'⟩ := round_keeps e
    obtain ⟨a, z⟩ := a
    cases a with
    | error _ => rfl
    | ok b =>
      have : z.plan.seals = none := by rw [show z = _ from e']; exact h
      show Except.ok (Except.ok (z.seal k b).1, (z.seal k b).2) = _
      rw [seal_plain this]
theorem untagged_length {n reply b} (h : x.untagged n reply = .ok b) : b.length = n := by
  unfold Party.untagged at h
  split_ifs at h with c d
  cases h
  rw [List.length_take]; omega
theorem untagged_plain (h : x.plan.seals = none) {n} {reply : Bytes} (hl : reply.length = n) : x.untagged n reply = .ok reply := by
  simp [Party.untagged, sumBytes_none h, ← hl]
theorem takenTagged_plain (h : x.plan.seals = none) (reply) : x.takenTagged reply = x.taken reply := by
  unfold Party.takenTagged
  by_cases c : reply.length = repliedTo x.plan (x.done + 1) x.me
  · rw [untagged_plain h c]
  · rw [Party.untagged, if_pos (by simpa [sumBytes_none h] using c), Party.taken, if_pos c]
end Party

end Refine.SeedEngine.Batch
