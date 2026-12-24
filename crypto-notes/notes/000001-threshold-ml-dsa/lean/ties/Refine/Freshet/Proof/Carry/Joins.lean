import Refine.Freshet.Proof.Carry.Frame.Ask
/-! # Admitted joins name true keys -/
noncomputable section
namespace Refine.Freshet.Whole.Joins
open Common Rust Spec Prepare Classical Function
open Refine.RangeKeys.Spec (cut zeros)
open _root_.Freshet
variable [Lock] {Y : Setting} {g : Group} {x : Joined} {req : Bytes} {P : List ℕ} {j l : Party Y}

/-- What the test of a request gives for each admitted party. -/
theorem admitted (h : x.admit Y.O g req = .ok P) (hj : j.val + 1 ∈ P) : let y := shownJoin g req P j
    j.val + 1 ≠ x.session.me ∧ cut y (64 * (x.session.me - 1)) 64 = keyDig Y.O (cut y (64 * g.s.n) 1568) ∧
      g.m.Signed Y.O (j + 1) (joinBody Y.O x.session.sid (j + 1) (y.take (64 * g.s.n))) (y.drop (64 * g.s.n + 1568)) := by
  obtain ⟨_, -, h⟩ := Run.ok_of_bind h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4
  cases h
  have lt := List.idxOf_lt_length_of_mem hj
  have := c4 _ lt
  rw [getElem!_pos (List.filter _ _) _ lt, List.getElem_idxOf] at this
  exact ⟨(of_decide_eq_true (List.mem_filter.1 hj).2).1, this⟩
omit [Lock] in
theorem cut_flatMap {f : ℕ → Bytes} (hf : ∀ i, (f i).length = 64) (a n i : ℕ) (hi : i < n) :
    cut ((List.range' a n).flatMap f) (64 * i) 64 = f (a + i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons]
    cases i with
    | zero => simp [cut, hf]
    | succ i =>
      have := ih (a + 1) i (by omega)
      rw [cut, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf a), ← cut, this, Nat.add_right_comm, Nat.add_assoc]
theorem keys_at (hg : g.s = Y.s) (t : Notes Y) (ne : j.val + 1 ≠ l.val + 1) :
    cut (t.keys g j) (64 * l.val) 64 = keyDig Y.O (Y.O.kemKey t.seeds[l.val]!) := by
  rw [Notes.keys, Spec.Setting.parties, cut_flatMap (fun i => by split <;> simp [zeros, keyDig, bytesG, Refine.Nilas.first]) 1 _ _ (by rw [hg]; exact l.isLt),
    Nat.add_comm, if_neg ne.symm, Nat.add_sub_cancel]

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {grp} {κ : Fin Y.U}
/-- **With no forged join and no clash, each admitted honest party joined this session and made the shown key.** -/
theorem trueKeys (h : Rel T a k s t m) (hg : s.group = some grp) (ses : SessionRel (groupOf Y a grp) κ l (t.notes κ l) x.session)
    (full : (t.notes κ l).seeds ≠ []) (none : forgedJoin (groupOf Y a grp) t x req = none) (unmet : Unmet (groupOf Y a grp) s.notes l x req) :
    TrueKeys (groupOf Y a grp) (s.notes κ) l x req := by
  intro P hP j hj mem
  have e : x.admit Y.O (groupOf Y a grp) req = .ok P := by
    revert hP; cases x.admit Y.O (groupOf Y a grp) req <;> rintro ⟨⟩; rfl
  obtain ⟨ne, dig, -⟩ := admitted e mem
  have me : x.session.me = l + 1 := congrArg Session.me ses
  have sid : x.session.sid = (t.notes κ l).sid := congrArg Session.sid ses
  have signed : (j, stringOf (groupOf Y a grp) (j + 1) (joinBody Y.O x.session.sid (j + 1)
      ((shownJoin (groupOf Y a grp) req P j).take (64 * (groupOf Y a grp).s.n)))) ∈ t.signed := by
    by_contra c
    simp only [forgedJoin, e, Except.toOption, Option.getD_some] at none
    exact List.find?_eq_none.1 (Option.map_eq_none_iff.1 none) j (List.mem_finRange j) (@decide_eq_true _ (_) ⟨hj, mem, c⟩)
  have body {u v : Bytes} (q : stringOf (groupOf Y a grp) (j + 1) u = stringOf (groupOf Y a grp) (j + 1) v) : u = v := by
    unfold stringOf Nilas.formatted Members.message at q
    exact List.append_cancel_left (List.append_cancel_left q)
  rcases Frame.signedAt h hg signed ⟨joinBody Y.O x.session.sid (j + 1) _, by
      simp only [stringOf, Members.message, (h.group grp hg).2.1]; rfl, .inl rfl⟩ with
    ⟨κ', made, q⟩ | ⟨_, -, -, q⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, q⟩
  · rw [h.notes] at unmet ⊢
    obtain ⟨u1, u2⟩ := unmet P hP j hj mem κ' made
    obtain ⟨n1, l1⟩ := (Frame.facts h hg κ).named l full
    obtain ⟨n2, l2⟩ := (Frame.facts h hg κ').named j made
    have same := not_not.1 fun c => u1 ⟨c, List.append_cancel_left (body q)⟩
    rw [List.append_assoc, List.append_assoc] at same
    obtain ⟨e1, e2⟩ := List.append_inj same (by rw [sid, l1, l2])
    obtain rfl : κ = κ' := h.single _ _ _ n1 (by rw [← sid, e1]; exact n2)
    refine ⟨e1.symm, not_not.1 fun c => u2 ⟨c, dig.symm.trans ?_⟩⟩
    have lt : 64 * l.val + 64 ≤ 64 * (groupOf Y a grp).s.n := by have : l.val < (groupOf Y a grp).s.n := l.isLt; omega
    rw [me] at ne
    rw [me, Nat.add_sub_cancel, ← show _ = bytesG _ _ _ _ from keys_at (g := groupOf Y a grp) rfl _ ne, ← List.append_cancel_left e2, cut, cut, List.drop_take,
      List.take_take, min_eq_left (by omega)]
  · cases (List.cons.inj (body q)).1
  · cases (List.cons.inj (body q)).1

end Refine.Freshet.Whole.Joins
