import Refine.MoulinMajorityFull.Proof.ProgramBase
import Refine.MoulinMajorityFull.Proof.ProgramIs
import Rust.MoulinMajorityFull.Funs.Program
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program}

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
theorem range_exit0 {β : Type} (body : core.ops.range.Range Usize → Result (ControlFlow (core.ops.range.Range Usize) β))
    (n : ℕ) (I : ℕ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (hn : it.end.val = n) (h0 : I it.start.val)
    (hs : ∀ (i : Usize) it it', i.val < n → Loop.next it = ok (some i, it') →
      I i.val → body it ⦃ r => (r = .cont it' ∧ I (i.val + 1)) ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ i it, n ≤ i → Loop.next it = ok (none, it) → I i → body it ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body it ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.start.val) (fun x => x.end.val = n ∧ I x.start.val) _ _ _ ?_ ⟨hn, h0⟩
  rintro it ⟨h1, h3⟩
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' hi e h3) ?_
    rintro _ (⟨rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by rw [← e1] at h; exact h⟩, by omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ _ (by omega) e h3) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
def outs (v : alloc.vec.Vec program.Node) : List ℕ := v.val.map (·.out.val)
theorem outs_length (v : alloc.vec.Vec program.Node) : (outs v).length = v.val.length := by simp [outs]
theorem outs_get (v : alloc.vec.Vec program.Node) {j : ℕ} (hj : j < v.val.length) : (outs v).getD j 0 = (v.val[j]).out.val := by
  simp [outs, List.getD_eq_getElem?_getD, hj]
theorem outs_mono {v : alloc.vec.Vec program.Node} (hs : (outs v).Pairwise (· < ·)) {j k : ℕ} (hjk : j ≤ k)
    (hk : k < v.val.length) : (outs v).getD j 0 ≤ (outs v).getD k 0 := by
  rcases hjk.lt_or_eq with h | rfl
  · have hk' : k < (outs v).length := by rw [outs_length]; exact hk
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk']
    exact (List.pairwise_iff_getElem.1 hs j k (by omega) hk' h).le
  · exact le_rfl

theorem search_spec (v : alloc.vec.Vec program.Node) (i : Std.U32)
    (hs : (outs v).Pairwise (· < ·)) (low high : Usize) (hlh : low.val ≤ high.val) (hh : high.val ≤ v.val.length)
    (hlo : ∀ j < low.val, (outs v).getD j 0 ≤ i.val) (hhi : ∀ j, high.val ≤ j → j < v.val.length → i.val < (outs v).getD j 0) :
    program.Program.waits_at_loop v i low high ⦃ r => r.val ≤ v.val.length ∧ (∀ j < r.val, (outs v).getD j 0 ≤ i.val) ∧
      ∀ j, r.val ≤ j → j < v.val.length → i.val < (outs v).getD j 0 ⦄ := by
  unfold program.Program.waits_at_loop
  refine loop.spec_decr_nat (fun x => x.2.val - x.1.val) (fun x => x.1.val ≤ x.2.val ∧ x.2.val ≤ v.val.length ∧
    (∀ j < x.1.val, (outs v).getD j 0 ≤ i.val) ∧ ∀ j, x.2.val ≤ j → j < v.val.length → i.val < (outs v).getD j 0) _ _ _ ?_ ⟨hlh, hh, hlo, hhi⟩
  rintro ⟨lo, hi⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold program.Program.waits_at_loop.body
  dsimp only
  by_cases c : lo < hi
  · have c' : lo.val < hi.val := c
    rw [if_pos c]
    step as ⟨d, ed⟩
    step as ⟨h2d, eh⟩
    step as ⟨mid, em⟩
    have hm : mid.val < v.val.length := by omega
    have hm2 : lo.val ≤ mid.val ∧ mid.val < hi.val := by omega
    step as ⟨n, en⟩
    have eo : (outs v).getD mid.val 0 = n.out.val := by rw [outs_get v hm, en]
    split
    · next hle =>
      have hle : n.out.val ≤ i.val := hle
      step as ⟨lo', el⟩
      refine ⟨by omega, h2, fun j hj => ?_, h4, by omega⟩
      by_cases hj' : j < lo.val
      · exact h3 j hj'
      · exact (outs_mono hs (by omega : j ≤ mid.val) hm).trans (eo ▸ hle)
    · next hgt =>
      have hgt : i.val < n.out.val := by have : ¬ n.out.val ≤ i.val := hgt; omega
      rw [spec_ok]; dsimp only
      refine ⟨by omega, by omega, h3, fun j hj hjl => ?_, by omega⟩
      by_cases hj' : hi.val ≤ j
      · exact h4 j hj' hjl
      · exact (eo ▸ hgt).trans_le (outs_mono hs hj hjl)
  · rw [if_neg c, spec_ok]; dsimp only
    have c' : hi.val ≤ lo.val := by have : ¬ lo.val < hi.val := c; omega
    exact ⟨by omega, h3, fun j hj hjl => h4 j (by omega) hjl⟩

structure Waiting (c : program.Program) (wait : ℕ → Bool) : Prop where
  pos : ∀ n ∈ c.nodes.val, 0 < n.len.val ∧ n.out.val + n.len.val < 2 ^ 32
  sorted : c.nodes.val.Pairwise fun a b => a.out.val + a.len.val ≤ b.out.val
  iff : ∀ w, wait w = true ↔ ∃ n ∈ c.nodes.val, n.out.val ≤ w ∧ w < n.out.val + n.len.val
  floor : c.floor.val = (c.nodes.val.head?.map (·.out.val)).getD Usize.max
theorem Waiting.outs_sorted {wait : ℕ → Bool} (h : Waiting c wait) : (outs c.nodes).Pairwise (· < ·) := by
  unfold outs
  rw [List.pairwise_map]
  exact h.sorted.imp_of_mem fun {a b} ha _ e => by have := (h.pos a ha).1; omega
theorem Waiting.wait_iff {wait : ℕ → Bool} (h : Waiting c wait) (w k : ℕ) (hk : k ≤ c.nodes.val.length)
    (hlo : ∀ j < k, (outs c.nodes).getD j 0 ≤ w) (hhi : ∀ j, k ≤ j → j < c.nodes.val.length → w < (outs c.nodes).getD j 0) :
    wait w = true ↔ ∃ hk' : 0 < k, w < (c.nodes.val[k - 1]'(by omega)).out.val + (c.nodes.val[k - 1]'(by omega)).len.val := by
  rw [h.iff]
  constructor
  · rintro ⟨n, hn, a, b⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hjk : j < k := by
      by_contra e
      have := hhi j (by omega) hj
      rw [outs_get _ hj] at this; omega
    refine ⟨by omega, ?_⟩
    rcases (show j = k - 1 ∨ j < k - 1 by omega) with e | e
    · subst e; exact b
    · have s := List.pairwise_iff_getElem.1 h.sorted j (k - 1) hj (by omega) e
      have := hlo (k - 1) (by omega)
      rw [outs_get _ (by omega)] at this; omega
  · rintro ⟨hk', b⟩
    refine ⟨_, List.getElem_mem (by omega), ?_, b⟩
    have := hlo (k - 1) (by omega)
    rwa [outs_get _ (by omega)] at this

theorem waits_at_spec {wait : ℕ → Bool} (h : Waiting c wait) (w : Wire) : c.waits_at w ⦃ b => b = wait w.val ⦄ := by
  unfold program.Program.waits_at
  step as ⟨i, ei⟩
  have ei : i.val = w.val := by rw [ei]; simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  split
  · next hf =>
    have hf : w.val < c.floor.val := by rw [← ei]; exact hf
    rw [spec_ok]
    symm; rw [Bool.eq_false_iff]; intro e
    obtain ⟨n, hn, a, -⟩ := (h.iff _).1 e
    rw [h.floor] at hf
    cases hv : c.nodes.val with
    | nil => rw [hv] at hn; cases hn
    | cons n0 rest =>
      rw [hv] at hn hf
      simp only [List.head?_cons, Option.map_some, Option.getD_some] at hf
      have hs := h.sorted; rw [hv] at hs
      rcases List.mem_cons.1 hn with rfl | hn'
      · omega
      · have := List.rel_of_pairwise_cons hs hn'; have := (h.pos n0 (by rw [hv]; exact List.mem_cons_self ..)).1; omega
  · next hf =>
    have hs := h.outs_sorted
    step with search_spec c.nodes w hs 0#usize (alloc.vec.Vec.len c.nodes) (by scalar_tac) (by simp) (by simp)
      (fun j hj hj' => by simp at hj; omega) as ⟨k, hk1, hk2, hk3⟩
    have key := h.wait_iff w.val k.val hk1 hk2 hk3
    split
    · next hp =>
      have hp : 0 < k.val := hp
      step as ⟨a, ea⟩
      step as ⟨n, en⟩
      step as ⟨b, eb⟩
      step as ⟨n1, en1⟩
      have := (h.pos n (by rw [en]; exact List.getElem_mem _)).2
      step as ⟨s, es⟩
      have hn : n = c.nodes.val[k.val - 1]'(by omega) := by rw [en]; congr 1
      have hn1 : n1 = c.nodes.val[k.val - 1]'(by omega) := by rw [en1]; congr 1
      have hs' : s.val = (c.nodes.val[k.val - 1]'(by omega)).out.val + (c.nodes.val[k.val - 1]'(by omega)).len.val := by
        rw [es, show n1 = n from hn1.trans hn.symm, ← hn]
      rw [Bool.eq_iff_iff, key, decide_eq_true_iff]
      constructor
      · intro e; exact ⟨hp, by have : w.val < s.val := e; omega⟩
      · rintro ⟨_, e⟩; show w.val < s.val; omega
    · next hp =>
      rw [spec_ok]
      symm; rw [Bool.eq_false_iff]; intro e; exact hp (by have := (key.1 e).1; scalar_tac)

@[step] theorem wires_len_spec (w : program.Wires) : program.Wires.impl.len w ⦃ r => r.val = w.len.val ⦄ := by
  unfold program.Wires.impl.len
  rw [spec_ok, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)
@[step] theorem wire_spec (w : program.Wires) (lists : Slice Wire) (i : Usize) (hi : i.val < w.len.val)
    (hrun : w.listed.val = 0 → w.at.val + w.step.val * i.val < 2 ^ 32)
    (hlist : w.listed.val ≠ 0 → w.at.val + i.val < lists.val.length) :
    w.wire lists i ⦃ r => r.val = (wv w).get (lists.val.map (·.val)) i.val ⦄ := by
  unfold program.Wires.wire
  split
  · next e =>
    have e : w.listed.val = 0 := by rw [e]; rfl
    have h := hrun e
    step as ⟨a, ea⟩
    have ea : a.val = i.val := by rw [ea, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨b, eb⟩
    step as ⟨d, ed⟩
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), ed, eb, ea]
    simp [wv, Wv.get, e]
  · next e =>
    have e : w.listed.val ≠ 0 := fun h => e (by scalar_tac)
    have h := hlist e
    step as ⟨a, ea⟩
    have ea : a.val = w.at.val := by rw [ea, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨b, eb⟩
    step as ⟨x, ex⟩
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), ex]
    simp [wv, Wv.get, e, eb, ea, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show w.at.val + i.val < lists.val.length by omega)]

theorem at_val {w : program.Wires} {v : Wv} (hw : IsW c w v) (lists : List ℕ) (hl : c.lists.val.map (·.val) = lists)
    (i : Usize) (hi : i.val < v.len) (hb : v.get lists i.val < 2 ^ 32) : c.at w i ⦃ r => r.val = v.get lists i.val ⦄ := by
  obtain ⟨rfl, hv⟩ := hw
  have hi' : i.val < w.len.val := hi
  unfold program.Program.«at»
  step as ⟨n, en⟩
  step
  have hrun : w.listed.val = 0 → w.at.val + w.step.val * i.val < 2 ^ 32 := fun e => by
    simpa [wv, Wv.get, e] using hb
  have hlist : w.listed.val ≠ 0 → w.at.val + i.val < (alloc.vec.Vec.deref c.lists).val.length := fun e => by
    have := (hv e (by omega)).2.1; rw [deref_val]; omega
  step with wire_spec w _ i hi' hrun hlist as ⟨k, ek⟩
  have ek : k.val = (wv w).get lists i.val := by rw [ek, ← hl, deref_val]
  simp only [Std.lift, bind_tc_ok, spec_ok]
  rw [UScalar.cast_val_eq, ek]
  exact Nat.mod_eq_of_lt hb
end Refine.MoulinMajorityFull.Prog.Node
