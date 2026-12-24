import MoulinProg.Refine
import MoulinProg.SRefuse
/-! Starts on a used store, or on a description or a stored share of another form. -/
namespace Threshold.Moulin
open E2E Lang
/-- The bytes T, 192 + f, N and b of the head at place o are in range. -/
def InRange (msg : Bytes) (o : Nat) : Prop :=
  let t := msg.getD (o + 8) 0; let f := msg.getD (o + 9) 0; let n := msg.getD (o + 10) 0; let b := msg.getD (o + 11) 0
  193 ≤ f ∧ f < 192 + t ∧ t ≤ n ∧ 2 * f < 384 + n ∧ n ≤ 128 ∧ f < 192 + b ∧ (b ≤ t ∨ b + 383 ≤ 2 * f)
/-- The places of the heads that a start reads, and the length of its secret input. -/
def heads (msg : Bytes) : Entry → List Nat × Nat
  | .keygen => ([1569], 1632)
  | .batch => ([10368], 33056)
  | .leave => ([10368, 10381], 33056)
  | _ => ([1569, 1581 + 1568 * msg.getD 1579 0], 1632)
attribute [local irreducible] JCode.entry in
/-- **A start on a store whose state is not 0, with a secret input of another length or with a head out of range does nothing.** -/
theorem refuses (O : Oracle) (e : Entry) (he : e ∈ [Entry.keygen, .batch, .leave, .join]) (pub sec inp msg priv coins : Bytes)
    (hb : IsBytes inp ∧ IsBytes msg) (h : pub.getD 0 0 ≠ 0 ∨ priv.length ≠ (heads msg e).2 ∨ ∃ o ∈ (heads msg e).1, ¬ InRange msg o) :
    marks O (JCode.entry e) [pub, sec, inp, msg, priv, coins] = [.commit (pub, sec), .reply [] []] := by
  have g : ∀ n, msg.getD n 0 = rd msg.toArray n := fun n => by rw [← getD_toList]
  have r : ∀ o, InRange msg o ↔ JPf.HeadIs msg.toArray o := fun o => by simp only [InRange, JPf.HeadIs, g]
  have h := fun z : rd pub.toArray 0 = 0 => h.resolve_left fun c => c (by rw [← getD_toList] at z; exact z)
  have bi := JPf.bndOf hb.1
  have bm := JPf.bndOf hb.2
  refine Proc.Gives.marks (P := JPf.Quits pub.toArray sec.toArray) (ins := [pub, sec, inp, msg, priv, coins]) (JPf.entry_fits ..) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> unfold JCode.entry <;>
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, exists_eq_or_imp, r, g] at h
  · exact JPf.keygen_quits O _ _ _ _ _ _ bi bm fun z c => (h z).resolve_left (· c)
  · exact JPf.batch_quits O _ _ _ _ _ _ bi bm fun z c => (h z).resolve_left (· c)
  · exact JPf.leave_quits O _ _ _ _ _ _ bi bm fun z c a => ((h z).resolve_left (· c)).resolve_left (· a)
  · exact JPf.join_quits O _ _ _ _ _ _ bi bm fun z c a => ((h z).resolve_left (· c)).resolve_left (· a)
attribute [local irreducible] JCode.entry in
/-- **A dispute on a stored share of another length or name, with a head or an index out of range, does nothing.** -/
theorem hear_refuses (O : Oracle) (pub sec inp msg priv coins : Bytes) (hb : IsBytes inp ∧ IsBytes msg)
    (h : msg.length ≠ 8813 ∨ priv.length ≠ 31424 ∨ ¬ InRange msg 8800 ∨ msg.getD 8810 0 ≤ msg.getD 8812 0 ∨ inp.take 64 ≠ msg.take 64) :
    marks O (JCode.entry .hear) [pub, sec, inp, msg, priv, coins] = [.commit (pub, sec), .reply [] []] := by
  have g : ∀ n, msg.getD n 0 = rd msg.toArray n := fun n => by rw [← getD_toList]
  have r : InRange msg 8800 ↔ JPf.HeadIs msg.toArray 8800 := by simp only [InRange, JPf.HeadIs, g]
  refine Proc.Gives.marks (P := JPf.Quits pub.toArray sec.toArray) (ins := [pub, sec, inp, msg, priv, coins]) (JPf.entry_fits ..) ?_
  unfold JCode.entry
  refine JPf.hear_quits O _ _ _ _ _ _ (JPf.bndOf hb.1) (JPf.bndOf hb.2) fun a b c d e => ?_
  have e := congrArg Array.toList e
  rw [toList_slice_zero, toList_slice_zero] at e
  rw [r, g, g] at h
  rcases h with h | h | h | h | h
  · exact h a
  · exact h b
  · exact h c
  · exact Nat.not_lt.2 h d
  · exact h e
end Threshold.Moulin
