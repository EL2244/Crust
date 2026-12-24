import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem Is.waiting (h : Prog.Is c m) : Waiting c m.wait where
  pos n hn := by
    obtain ⟨h1, -, h3, -⟩ := h.nodes.1 n hn
    have := h.room.1.1
    exact ⟨h1, by omega⟩
  sorted := h.nodes.2.1
  iff := h.nodes.2.2
  floor := h.floor
theorem Waiting.below {wait : ℕ → Bool} (h : Waiting c wait) {x : ℕ} (hx : x < c.floor.val) : wait x = false := by
  rw [Bool.eq_false_iff]; intro e
  obtain ⟨n, hn, a, -⟩ := (h.iff x).1 e
  rw [h.floor] at hx
  cases hv : c.nodes.val with
  | nil => rw [hv] at hn; cases hn
  | cons n0 rest =>
    rw [hv] at hn hx
    simp only [List.head?_cons, Option.map_some, Option.getD_some] at hx
    have hs := h.sorted; rw [hv] at hs
    rcases List.mem_cons.1 hn with rfl | hn'
    · omega
    · have := List.rel_of_pairwise_cons hs hn'; have := (h.pos n0 (by rw [hv]; exact List.mem_cons_self ..)).1; omega

theorem waits_loop_spec (h : Prog.Is c m) {w : program.Wires} (hw : IsW c w (wv w)) (hm : m.Made (wv w)) (n : Usize)
    (hn : n.val = w.len.val) :
    Program.waits_loop ⟨0#usize, n⟩ c.points c.follows c.received c.signs c.dealt c.taken c.wires c.nodes c.terms c.inputs c.maps
      c.floor c.lists c.bounds c.kept c.claims c.count c.products c.values c.used w.at w.len w.step w.listed
      ⦃ b => b = decide (m.Waits (wv w)) ⦄ := by
  have hW := Is.waiting h
  have hr := h.room.1.1
  have hwires := h.wires.1
  unfold Program.waits_loop
  refine range_exit0 _ n.val (fun j => ∀ k < j, m.wait ((wv w).get m.lists k) = false) _ _ rfl (fun k hk => absurd hk (by simp)) ?_ ?_
  · intro i it it' hi e hI
    unfold Program.waits_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < (wv w).len := by simp [wv]; omega
    have hb : (wv w).get m.lists i.val < 2 ^ 32 := by have := hm i.val hi'; omega
    step with at_val hw m.lists h.lists i hi' hb as ⟨x, ex⟩
    step with waits_at_spec hW x as ⟨b, eb⟩
    split
    · next hb' =>
      rw [spec_ok]; right; congr 1
      symm; rw [decide_eq_true_iff]; exact ⟨i.val, hi', by rw [← ex, ← eb]; exact hb'⟩
    · next hb' =>
      rw [spec_ok]; left; refine ⟨rfl, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hI k hk
      · rw [← ex, ← eb]; simpa using hb'
  · intro i it hi e hI
    unfold Program.waits_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨false, rfl, ?_⟩
    symm; rw [decide_eq_false_iff_not]; rintro ⟨k, hk, e'⟩
    have : k < n.val := by simp [wv] at hk; omega
    rw [hI k (by omega)] at e'; cases e'

theorem waits_spec (h : Prog.Is c m) {w : program.Wires} {v : Wv} (hw : IsW c w v) (hm : m.Made v) :
    c.waits w ⦃ b => b = decide (m.Waits v) ⦄ := by
  have hW := Is.waiting h
  have hr := h.room.1.1
  obtain ⟨rfl, hv⟩ := id hw
  have finish (g : U32) (hg : ∀ k < w.len.val, (wv w).get m.lists k ≤ g.val) (li : U32) (hli : li = w.listed) :
      (do
        let i1 ← Std.lift (UScalar.cast UScalarTy.Usize g)
        if i1 < c.floor then ok false
          else do
            let i2 ← program.Wires.impl.len { «at» := w.at, len := w.len, step := w.step, listed := li }
            Program.waits_loop { start := 0#usize, «end» := i2 } c.points c.follows c.received c.signs c.dealt c.taken
                c.wires c.nodes c.terms c.inputs c.maps c.floor c.lists c.bounds c.kept c.claims c.count c.products
                c.values c.used w.at w.len w.step li) ⦃ b => b = decide (m.Waits (wv w)) ⦄ := by
    subst hli
    step as ⟨gu, egu⟩
    have egu : gu.val = g.val := by rw [egu, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    split
    · next hf =>
      have hf : g.val < c.floor.val := egu ▸ hf
      rw [spec_ok]; symm; rw [decide_eq_false_iff_not]; rintro ⟨k, hk, e'⟩
      rw [hW.below (lt_of_le_of_lt (hg k hk) hf)] at e'; cases e'
    · step as ⟨q, eq⟩
      exact waits_loop_spec h hw hm q eq
  unfold program.Program.waits
  simp only [program.Wires.is_empty, bind_tc_ok]
  split
  · next e =>
    have e : w.len.val = 0 := by have e : w.len = 0#u32 := by simpa using e
                                 rw [e]; rfl
    rw [spec_ok]; symm; rw [decide_eq_false_iff_not]; rintro ⟨k, hk, -⟩; simp [wv] at hk; omega
  · next e =>
    have e : 0 < w.len.val := Nat.pos_of_ne_zero fun h0 => (by simpa using e : ¬ w.len = 0#u32) (UScalar.eq_of_val_eq (by simpa using h0))
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    split
    · next en =>
      have en : c.nodes.val = [] := by simpa using en
      rw [spec_ok]; symm; rw [decide_eq_false_iff_not]; rintro ⟨k, hk, e'⟩
      obtain ⟨n, hn, -⟩ := (hW.iff _).1 e'; rw [en] at hn; cases hn
    · split
      · next hl =>
        have hl' : w.listed.val = 0 := by rw [hl]; rfl
        have hi0 : (0#usize).val < (wv w).len := by simp [wv]; omega
        have hb0 : (wv w).get m.lists 0 < 2 ^ 32 := by have := hm 0 hi0; omega
        step with at_val hw m.lists h.lists 0#usize hi0 hb0 as ⟨x0, ex0⟩
        step as ⟨n, en⟩
        step as ⟨n1, en1⟩
        have hi1 : n1.val < (wv w).len := by simp [wv]; omega
        have hb1 : (wv w).get m.lists n1.val < 2 ^ 32 := by have := hm _ hi1; omega
        step with at_val hw m.lists h.lists n1 hi1 hb1 as ⟨x1, ex1⟩
        step as ⟨g, eg⟩
        refine finish g (fun k hk => ?_) _ hl.symm
        have ek : ∀ j, (wv w).get m.lists j = w.at.val + w.step.val * j := fun j => by simp [wv, Wv.get, hl']
        have hgx : x1.val ≤ g.val := by rw [eg]; simp only [core.cmp.impls.OrdU32.max]; split_ifs <;> scalar_tac
        rw [ek] at ex1 ⊢
        have : w.step.val * k ≤ w.step.val * n1.val := Nat.mul_le_mul_left _ (by omega)
        omega
      · next hl =>
        have hl' : w.listed.val ≠ 0 := fun h0 => hl (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        obtain ⟨b1, b2, b3⟩ := hv hl' e
        step as ⟨li, eli⟩
        have eli : li.val = w.listed.val := by rw [eli, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
        step as ⟨lj, elj⟩
        step as ⟨a, ea⟩
        step as ⟨g, eg⟩
        refine finish g (fun k hk => ?_) _ rfl
        have hk' : w.at.val + k < c.lists.val.length := by omega
        have ek : (wv w).get m.lists k = (c.lists.val.getD (w.at.val + k) 0#u32).val := by
          simp [wv, Wv.get, hl', ← h.lists, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        have et : top c (w.listed.val - 1) = g.val := by
          simp [top, List.getElem?_eq_getElem (show w.listed.val - 1 < c.bounds.val.length by omega), eg, ea, elj, eli,
            List.getD_eq_getElem?_getD]
        rw [ek, ← et]; exact b3 k hk
end Refine.MoulinMajorityFull.Prog.Node
