import Refine.MoulinMajorityFull.Proof.ProgramRoundBase
import Refine.MoulinMajorityFull.Proof.ProgramVecWires
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Vec
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem one_spec (h : Is c m) : c.one ⦃ r => r.val = m.one ⦄ := by
  unfold program.Program.one
  have hd := h.dealt
  have hw := h.wires
  have hr := h.room.1.1
  have ub := usize_big
  rw [getD_two _ _ _ (by omega), getD_two _ _ _ (by omega)] at hd
  simp only [Prog.one] at hw ⊢
  step*
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
theorem at_spec (h : Is c m) {w : program.Wires} {v : Wv} (hw : IsW c w v) (hm : m.Made v) (i : Usize) (hi : i.val < v.len) :
    c.at w i ⦃ r => r.val = v.get m.lists i.val ⦄ := by
  obtain ⟨hb0, hl0, hs0, hi0⟩ := wv_of hw
  have hr := h.room.1.1
  have hwi := h.wires.1
  have hmi := hm i.val hi
  unfold program.Program.«at»
  step with Wires.len_spec hw as ⟨n, hn⟩
  step as ⟨⟩
  have hget : (wv w).get ((c.lists.deref).val.map (·.val)) i.val = v.get m.lists i.val := by
    rw [← hw.1, ← h.lists, deref_val]
  step with Round.wire_spec as ⟨r, hr'⟩
  · intro e
    have e' : v.listed = 0 := hi0.2 e
    have := hmi
    simp only [Wv.get, e', ↓reduceIte] at this
    rw [hb0, hs0] at this
    omega
  · intro e
    obtain ⟨-, b2, -⟩ := hw.2 e (by omega)
    rw [deref_val]
    omega
  · rw [hget] at hr'
    simp only [Std.lift, bind_tc_ok, spec_ok]
    rw [cast32 _ (by rw [hr']; omega), hr']

theorem waiting_spec (h : Is c m) (e : m.values.length ≤ m.count) : c.waiting ⦃ r => r.val = m.waiting ⦄ := by
  unfold program.Program.waiting
  have hv := h.values.1
  have hc := h.count
  have hl : c.values.val.length = m.values.length := by rw [← hv, List.length_map]
  step*
  simp only [Prog.waiting, Prog.count] at hc ⊢
  simp only [r_post, hc, alloc.vec.Vec.len, hl]
  simp
theorem shown_spec (h : Is c m) (s : core.ops.range.Range Usize) (ab : s.start.val ≤ s.end.val)
    (hb : s.end.val ≤ m.values.length) :
    c.revealed s ⦃ r => r.val.map fpOf = (m.values.drop s.start.val).take (s.end.val - s.start.val) ∧ ∀ x ∈ r.val, FpOk x ⦄ := by
  unfold Program.revealed
  have hv := h.values
  have hl : c.values.val.length = m.values.length := by rw [← hv.1, List.length_map]
  step*
  rw [r_post, List.slice]
  refine ⟨by rw [← hv.1, List.map_take, List.map_drop], fun x hx => hv.2 x ?_⟩
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem take_spec (h : Is c m) (k : program.Dealt) (n : Usize) (pre : m.PreTake (dealtKind k) n.val) :
    c.take k n ⦃ r => Is r.2 (m.take (dealtKind k) n.val).2 ∧ IsW r.2 r.1 (m.take (dealtKind k) n.val).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.take
  have hd := h.dealt
  have ht := h.taken
  have hw := h.wires
  have hr := h.room.1.1
  have ub := usize_big
  rw [getD_two _ _ _ (by omega), getD_two _ _ _ (by omega)] at hd ht
  simp only [Prog.one] at hw
  have e0 : (0#usize).val = 0 := rfl
  cases k
  · simp only [program.Dealt.index, bind_tc_ok, dealtKind, Prog.PreTake, ↓reduceIte] at pre ⊢
    step*
    all_goals (subst_vars; simp only [Std.Array.set_val_eq, e0, List.getElem_set_self] at *)
    · scalar_tac
    · scalar_tac
    · refine spec_bind (dealt_wv _ (by scalar_tac) (by scalar_tac)) fun w hw => ?_
      simp only [spec_ok]
      refine ⟨is_with_taken h _ _ ⟨?_, ?_⟩, ?_, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
      · rw [getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, i1_post, ht.1]
      · rw [getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, ht.2]
      · have e : (m.take false n.val).1 = wv w := by
          rw [hw.2]; simp only [Prog.take, Prog.first, Wv.run]; simp only [i6_post, i8_post, i5_post, i1_post, ht.1]; congr 1 <;> simp
        rw [e]; exact isW_run hw.1
  · have e1 : (1#usize = 0#usize) = False := by simp
    have e1' : (1#usize).val = 1 := rfl
    simp only [program.Dealt.index, bind_tc_ok, dealtKind, Prog.PreTake, e1, ↓reduceIte] at pre ⊢
    step*
    all_goals (subst_vars; simp only [Std.Array.set_val_eq, e1', List.getElem_set_self] at *)
    all_goals try scalar_tac
    refine spec_bind (dealt_wv _ (by scalar_tac) (by scalar_tac)) fun w hw => ?_
    simp only [spec_ok]
    refine ⟨is_with_taken h _ _ ⟨?_, ?_⟩, ?_, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
    · rw [getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, ht.1]
    · rw [getD_two _ _ _ (by omega)]; simp [Std.Array.set_val_eq, i1_post, ht.2]
    · have e : (m.take true n.val).1 = wv w := by
        rw [hw.2]; simp only [Prog.take, Prog.first, Wv.run, ↓reduceIte]
        simp only [i6_post, i8_post, i5_post, i1_post, ht.2, hd.1]; congr 1 <;> omega
      rw [e]; exact isW_run hw.1

theorem roots_spec (h : Is c m) {a : program.Wires} {v : Wv} (ha : IsW c a v) (e : v.listed = 0 ∧ v.step = 1 ∧ v.base + v.len ≤ m.signs)
    (hl : 0 < m.landed) : c.roots a ⦃ r => r.val = v.base ⦄ := by
  obtain ⟨hb0, hl0, hs0, hi0⟩ := wv_of ha
  have hL : a.listed = 0#u32 := (u32_eq_zero _).2 (hi0.1 e.1)
  have hS : a.step = 1#u32 := UScalar.eq_of_val_eq (by rw [← hs0, e.2.1]; rfl)
  have hsg := h.signs
  have hw := h.wires.2
  have hr := h.room.1.1
  simp only [Prog.one] at hw
  have hc : 0 < c.received.val := by
    by_contra x
    have : c.received.val = 0 := by omega
    have e' := h.landed.2
    rw [this, List.take_zero] at e'
    simp at e'
    omega
  unfold program.Program.roots
  simp only [hL, hS, ↓reduceIte, bind_tc_ok, Std.lift]
  step*

theorem allM_zip_self (l : List Usize) :
    List.allM (fun x : Usize × Usize => (ok (decide (x.1.val = x.2.val)) : Result Bool)) (l.zip l) = ok true := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]
theorem arr_eq_self (a : Std.Array Usize 2#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a a = ok true := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [↓reduceIte]
  simp
  exact allM_zip_self _
theorem arr2_ext {a b : Std.Array Usize 2#usize} (h0 : (a.val.getD 0 0#usize).val = (b.val.getD 0 0#usize).val)
    (h1 : (a.val.getD 1 0#usize).val = (b.val.getD 1 0#usize).val) : a = b := by
  apply Std.Array.ext
  have la : a.val.length = 2 := by simp
  have lb : b.val.length = 2 := by simp
  apply List.ext_getElem (by rw [la, lb])
  intro i hi _
  rw [getD_two _ _ _ (by omega), getD_two _ _ _ (by omega)] at h0 h1
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact UScalar.eq_of_val_eq h0
  · exact UScalar.eq_of_val_eq h1
theorem closed_spec (h : Is c m) (e : m.Closed) : c.closed ⦃ r => r.val = m.products ⦄ := by
  have ht := h.taken
  have hd := h.dealt
  have eq : c.taken = c.dealt := by
    have e2 := e.2
    exact arr2_ext (by rw [ht.1, hd.1, e2]) (by rw [ht.2, hd.2, e2])
  unfold program.Program.closed
  step with waiting_spec h (by rw [e.1]) as ⟨i, hi⟩
  have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by rw [hi, Prog.waiting, e.1]; simp)
  rw [eq, arr_eq_self]
  simp only [hi0, massert, ↓reduceIte, bind_tc_ok, spec_ok]
  exact h.products

theorem wait_dealt (h : Is c m) {w : ℕ} (hw : w ≤ m.one) : m.wait w = false := by
  by_contra e
  obtain ⟨n, hn, h1, -⟩ := (h.nodes.2.2 w).1 (by simpa using e)
  have := (h.nodes.1 n hn).2.1
  omega
theorem plain_spec (h : Is c m) :
    c.plain ⦃ r => (m.follows = false → ∀ v, r.val.map fpOf = (List.range (m.dealt false)).map fun n => m.val (m.path v) n) ∧
      (m.follows = true → r.val = []) ∧ ∀ x ∈ r.val, FpOk x ⦄ := by
  unfold program.Program.plain
  have hd := h.dealt
  rw [getD_two _ _ _ (by omega), getD_two _ _ _ (by omega)] at hd
  have hw := h.wires
  simp only [Prog.one] at hw
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨i1, hi1⟩
  cases hf : m.follows
  · obtain ⟨hlen, hp⟩ := h.points hf
    have hl : ¬ alloc.vec.Vec.len c.points < i1 := by
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len, hi1]
      simp only [pts] at hlen
      simp [hlen, hd.1]; omega
    simp only [hl, ↓reduceIte]
    step as ⟨e, he⟩
    step as ⟨r, hr, hr'⟩
    refine ⟨fun v => ?_, by simp, fun x hx => ?_⟩
    rotate_left
    · rw [hr, List.slice] at hx
      have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
      have hil : i < m.wires := by simp only [pts] at hlen; omega
      have := (hp i hil).1
      rw [show (pts c).getD i 0#u64 = (c.points : alloc.vec.Vec field.Fp).val[i] from List.getD_eq_getElem _ _ hi] at this
      exact this
    rw [hr, he, hd.1, List.slice]
    simp only [Nat.sub_zero, List.drop_zero]
    apply List.ext_getElem
    · simp only [pts] at hlen; simp [hlen]; omega
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      have hn : n < m.dealt false := by simpa using h2
      have := (hp n (by omega)).2.1 (wait_dealt h (by simp only [Prog.one]; omega)) v
      simp only [pts] at this
      rw [← this, List.getD_eq_getElem _ _ (by simp only [pts] at hlen; omega)]
  · have hz := (h.follower hf).1
    simp only [pts] at hz
    have hlen : (alloc.vec.Vec.len c.points).val = 0 := by simp [alloc.vec.Vec.len, hz]
    split
    · step as ⟨r, hr, hr'⟩
      exact ⟨by simp, by rw [hr, hz]; rfl, by rw [hr, hz]; simp⟩
    · next hn =>
      have : i1.val = 0 := by simp only [UScalar.lt_equiv, hlen] at hn; omega
      step as ⟨e, he⟩
      step as ⟨r, hr, hr'⟩
      exact ⟨by simp, by rw [hr, hz]; simp [List.slice], by rw [hr, hz]; simp [List.slice]⟩

end Refine.MoulinMajorityFull.Prog.Vec
