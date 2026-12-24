import Refine.Yedoma.Statement.Small
import Refine.Yedoma.Proof.Adders.FollowAdd
import Refine.Yedoma.Proof.Request
/-! # Three small claims -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma
open Common (Bytes)

theorem membersFollow : MembersFollow := fun _ _ _ _ _ _ _ T _ _ h a => ⟨fun n _ _ e => wire_follows T h a n e, fun _ e => by
  obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact ready_follows T h a e'⟩

theorem rows : Rows := fun kind s e => by
  have e1 : s.places.val = (shape kind).places := by rw [← e]; rfl
  have e2 : s.inner.val = (shape kind).inner := by rw [← e]; rfl
  have : s.inner.val ≤ 6 := by rw [e2]; cases kind <;> decide
  have : s.inner.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  unfold profile.Shape.rows
  step as ⟨r, hr⟩
  rw [hr, e1, e2, Nat.shiftRight_eq_div_pow]; rfl

theorem short_length (x : Name) : x.short.length = 10 := by simp [Name.short]
theorem short_at (l : List Name) (i : ℕ) (x : Name) (h : l[i]? = some x) : ((l.flatMap Name.short).drop (10 * i)).take 10 = x.short := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih =>
    cases i with
    | zero => cases h; simp [List.take_left' (short_length _)]
    | succ i =>
      rw [List.flatMap_cons, show 10 * (i + 1) = y.short.length + 10 * i by rw [short_length]; omega, ← List.drop_drop, List.drop_left]
      exact ih i h
theorem short_fits (x : Name) (h : x.index < 2 ^ 16) : x.Fits x.short := by
  have l8 : ((bytes x.batch.val).take 8).length = 8 := by simp
  refine ⟨(List.take_left' l8).symm, ?_⟩
  simp only [Name.short, List.getD_eq_getElem?_getD, List.getElem?_append_right (l8.le.trans (Nat.le_refl 8)),
    List.getElem?_append_right (l8.le.trans (by decide : 8 ≤ 9)), l8]
  simp [le, List.range_succ, Fin.ofNat]
  omega
theorem tag_left (a : Tag) (b : Bytes) : tagOf (bytes a.val ++ b) = a := (Req.tag_eq (List.take_left' (by simp)).symm).symm
theorem set_le (U : U32) : word32 (number (le 4 U.val)) = U := by
  rw [number_le, Nat.mod_eq_of_lt (by have := U.hBounds; simpa using this), word32_of_val]

theorem startReads : StartReads := fun r h0 h1 h2 => by
  obtain ⟨t, et⟩ : ∃ t, t = (r.attempts ++ r.gates).flatMap Name.short := ⟨_, rfl⟩
  have lt : t.length = 10 * (r.attempts.length + r.gates.length) := by
    rw [et, List.length_flatMap]; simp [short_length, mul_comm, add_mul]
  have at' (a : ℕ) (x y : Bytes) (e : r.start = x ++ y) (l : x.length = a) : r.start.drop a = y := by rw [e, List.drop_left' l]
  have d1 := at' 1 (le 1 0) (le 4 r.online.val ++ _) (by simp only [Request.start, List.append_assoc]; rfl) (by simp)
  have d5 := at' 5 (le 1 0 ++ le 4 r.online.val) (le 4 r.approvers.val ++ _) (by simp only [Request.start, List.append_assoc]; rfl) (by simp)
  have d9 := at' 9 (le 1 0 ++ le 4 r.online.val ++ le 4 r.approvers.val) (le 1 r.approved.isSome.toNat ++ _)
    (by simp only [Request.start, List.append_assoc]; rfl) (by simp)
  have d10 := at' 10 (le 1 0 ++ le 4 r.online.val ++ le 4 r.approvers.val ++ le 1 r.approved.isSome.toNat) (bytes r.mu.val ++ _)
    (by simp only [Request.start, List.append_assoc]; rfl) (by simp)
  have d74 := at' 74 (le 1 0 ++ le 4 r.online.val ++ le 4 r.approvers.val ++ le 1 r.approved.isSome.toNat ++ bytes r.mu.val)
    (bytes r.message.val ++ _) (by simp only [Request.start, List.append_assoc]; rfl) (by simp)
  have d138 := at' 138 (le 1 0 ++ le 4 r.online.val ++ le 4 r.approvers.val ++ le 1 r.approved.isSome.toNat ++ bytes r.mu.val ++
    bytes r.message.val) (le 1 r.attempts.length ++ (le 1 r.gates.length ++ t)) (by simp only [Request.start, List.append_assoc, et]) (by simp)
  have d140 := at' 140 _ t (by rw [Request.start, et]) (by simp)
  have len : r.start.length = 140 + t.length := by simp [Request.start, et]; omega
  have get (a k : ℕ) : r.start[a + k]! = (r.start.drop a)[k]! := by simp [List.getElem!_eq_getElem?_getD]
  have g9 : r.start[9]!.val = r.approved.isSome.toNat := by
    rw [get 9 0, d9]; cases r.approved <;> simp [le]
  have g138 : r.start[138]!.val = r.attempts.length := by rw [get 138 0, d138]; simp [le, Fin.ofNat]; omega
  have g139 : r.start[139]!.val = r.gates.length := by rw [get 138 1, d138]; simp [le, Fin.ofNat]; omega
  refine ⟨?_, fun i x e hx => ?_⟩
  · simp only [Head.decode, g9, g138, g139, d1, d5, d10, d74, List.take_left' (le_length 4 _), set_le, tag_left]
    rw [if_pos ⟨h0, h1, h2, Bool.toNat_le _, by omega⟩]
    cases r.approved <;> simp
  · rw [← List.drop_drop, d140, et, short_at _ i x e]
    exact short_fits x hx

end Refine.Yedoma.Proof
