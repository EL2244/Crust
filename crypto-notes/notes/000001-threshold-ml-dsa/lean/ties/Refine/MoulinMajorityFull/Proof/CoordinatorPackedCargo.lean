import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateBase
import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.WireRounds
open Common MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {b : Board G} {k : Cargo} {r : coordinator.Inbound}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open MoulinMajority.ByteBlame.Road (Batch)
namespace AtRunState'
def valuesOf (held : List Bytes) : List Moulin.Fp :=
  held.flatMap fun y => (List.range (8 * y.length / 44)).map fun x => (MoulinMajority.unpack [(false, 8 * y.length / 44)] y x).1
theorem joined_eq (held : List Bytes) : joined held = [MoulinMajority.pack [(false, (valuesOf held).length)] (ofP ((valuesOf held).getD · 0))] := rfl
theorem size_p (n : ℕ) : Form.size [(false, n)] = (n * 44 + 7) / 8 := by simp [Form.size, MoulinMajority.width]
theorem joined_length {held m v} (h : joined held = [MoulinMajority.pack [(false, m)] v]) : (valuesOf held).length = m := by
  have := congrArg List.length (List.cons.inj ((joined_eq held).symm.trans h)).1
  rw [Byte.pack_length, Byte.pack_length, size_p, size_p] at this; omega
theorem entry_small {held : List Bytes} {y} (m : y ∈ held) : 8 * y.length / 44 ≤ (valuesOf held).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem m
  simp only [valuesOf, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_map, List.length_range]; omega
theorem values_at {w : ℕ} : ∀ {held : List Bytes} {a : ℕ} {e x}, (∀ i ≤ a, ∃ y ∈ held[i]?, 8 * y.length / 44 = w) → held[a]? = some e → x < w →
    (valuesOf held)[w * a + x]? = some (MoulinMajority.unpack [(false, w)] e x).1
  | [], _, _, _, _, h, _ => by simp at h
  | y :: l, 0, e, x, u, h, hx => by
    obtain ⟨_, q, ey⟩ := u 0 le_rfl
    obtain rfl : y = e := by simpa using h
    obtain rfl := Option.some.inj q
    rw [valuesOf, List.flatMap_cons, List.getElem?_append_left (by simpa [ey] using hx)]; simp [ey, hx]
  | y :: l, a + 1, e, x, u, h, hx => by
    obtain ⟨_, q, ey⟩ := u 0 (Nat.zero_le _)
    obtain rfl := Option.some.inj q
    rw [valuesOf, List.flatMap_cons, List.getElem?_append_right (by simp [ey]; nlinarith)]
    have := values_at (held := l) (a := a) (fun i hi => u (i + 1) (by omega)) (by simpa using h) hx
    rw [← this, valuesOf]; congr 1; simp [ey]; rw [Nat.mul_succ]; omega
theorem held_length (br : b.Brings t k) : k.held.length = (codeFields b.fields).length := by
  obtain ⟨m, -, rfl⟩ := br
  simp only [Board.cargo, Board.held, List.length_map, codeFields]
  conv_rhs => rw [← List.zipIdx_map_fst 0 b.fields, List.filter_map, List.length_map]
  rfl
theorem raw_held {y fs} (la : LandedRaw t t y fs b k r) (z : t.slots ≠ 0) (n : 2 ≤ b.n ∧ b.n ≤ 10) (ne : codeFields b.fields ≠ []) :
    k.held = (cargoOf r).held.modify (if b.n = 6 then 1 else 0) joined ∧ (b.n = 5 → ∀ a < t.attempts / 4,
      ∃ e ∈ ((cargoOf r).held.getD 0 [])[a]?, e = MoulinMajority.pack [(false, t.slots * (44 * polysPerUnit t))] (MoulinMajority.unpack [(false, t.slots * (44 * polysPerUnit t))] e)) := by
  have l := held_length la.brings
  have e := la.cargo
  unfold cargoAt at e; dsimp only at e
  split_ifs at e with a₁ a₂ a₃
  · subst e; exact absurd (List.length_eq_zero_iff.1 l.symm) ne
  all_goals first | exact (a₂ ⟨z, n⟩).elim | (subst e; exact ⟨by simp [*], fun u => by_contra fun q => a₁ ⟨z, u, q⟩⟩)
theorem raw_at {y fs} (la : LandedRaw tt t y fs b k r) (a : Usize) (h : a.val < (codeFields b.fields).length) :
    ∃ s, link.received.Received.impl.held y a = ok s ∧ Rust.owned s.val = (cargoOf r).held.getD a.val [] := by
  have := la.is.held
  obtain ⟨s, e, u⟩ := spec_imp_exists (landed_held_spec y a (by omega))
  refine ⟨s, e, ?_⟩
  rw [u, cargoOf, ← la.held, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
theorem shown_le (h : QuorumFits c t) (z : t.slots ≠ 0) (n) : t.slots * openedIn t n ≤ 2 ^ 28 := by
  obtain ⟨-, k1, -, T, B, -⟩ := pack_small h z
  have : openedIn t n ≤ 2 ^ 21 := by
    have : zeroed t n ≤ 22 * polysPerVector t + 764 * attemptGroups t := by
      unfold zeroed
      generalize n - 3 = m
      rcases m with _|_|_|_|_|_|_|_|_|m <;> simp [roots] <;> omega
    unfold openedIn Packed.ahead; split_ifs <;> omega
  nlinarith
end AtRunState'
end Refine.MoulinMajorityFull.Coordinator
