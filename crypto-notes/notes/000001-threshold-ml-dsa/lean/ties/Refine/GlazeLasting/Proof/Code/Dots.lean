import Refine.GlazeLasting.Proof.Code.Grouped
/-! # dots -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Refine.Moulin (secret_deref secret_deref_mut secret_new)

theorem sum_fours (f : ℕ → ZQ) (m : ℕ) : ∑ g ∈ range m, ∑ l ∈ range 4, f (4 * g + l) = ∑ r ∈ range (4 * m), f r := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_add, sum_range_add]
theorem dot_fours (W V : List Cols) (c : Fin 31) : ∑ g ∈ range ((W.length + 3) / 4), ∑ l ∈ range 4,
    W.getD (4 * g + l) 0 c * ((List.range W.length).map fun r => V[0 + r]! c).getD (4 * g + l) 0 = dot W V 0 c := by
  rw [sum_fours fun r => W.getD r 0 c * ((List.range W.length).map fun r => V[0 + r]! c).getD r 0, dot, Finset.sum_apply]
  refine (sum_subset (range_subset_range.2 (by omega)) fun r _ hr => ?_).symm.trans (sum_congr rfl fun r hr => ?_)
  · rw [List.getD_eq_default W _ (by simpa using hr)]; simp
  · rw [← bang_z, range_get _ (mem_range.1 hr), ← bang_getD]; rfl
abbrev Out := alloc.vec.Vec (Std.Array zq.Zq 31#usize)
/-- The sums at the columns and lists that D names are in place. -/
def Filled (Ws : List (List Cols)) (V : List Cols) (o : Out) (D : ℕ → ℕ → Prop) : Prop :=
  o.val.length = Ws.length ∧ ∀ l < Ws.length, ∀ c : Fin 31, D l c → IsZ o.val[l]!.val[c.val]! (dot Ws[l]! V 0 c)
theorem grouped_at {w : List code.Grouped} {Ws} (h : List.Forall₂ IsGrouped w Ws) {l : ℕ} (hl : l < w.length) : IsGrouped w[l] Ws[l]! := by
  have := h.length_eq
  rw [getElem!_pos Ws l (by omega)]; exact h.get hl (by omega)
theorem cols_clone (a : Std.Array zq.Zq 31#usize) : core.array.CloneArray.clone zq.Zq.Insts.CoreCloneClone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec zq.Zq.Insts.CoreCloneClone a fun _ _ => rfl)
  exact e
variable [K : Quad.Laws]

theorem lists_loop (w : Slice code.Grouped) {Ws V n} (hw : List.Forall₂ IsGrouped w.val Ws) (hn : ∀ W ∈ Ws, W.length = n) (few : n ≤ 2 ^ 24)
    (m : Usize) (hm : m.val = (n + 3) / 4) (col : alloc.vec.Vec zq.four.Four) (c : Usize) (hc : c.val < 31) (lc : col.val.length = m.val)
    (hcol : AreFour (2 ^ 27) col.val fun g l => ((List.range n).map fun r => V[0 + r]! ⟨c.val, hc⟩).getD (4 * g + l) 0)
    (o : Out) (ho : Filled Ws V o fun _ c' => c' < c.val) :
    code.dots_loop0_loop0 ⟨0#usize, w.len⟩ w m o col c ⦃ r => Filled Ws V r fun _ c' => c' < c.val + 1 ⦄ := by
  unfold code.dots_loop0_loop0
  have lw := hw.length_eq
  have big := usize_big
  refine index_loop _ (fun k o => Filled Ws V o fun l c' => c' < c.val ∨ (c' = c.val ∧ l < k)) _ _ _ _ (by simp)
    ⟨ho.1, fun l hl c' k => ho.2 l hl c' (by simpa using k)⟩ ?_ ?_
  · intro l it it' o hl en ho
    have hl : l.val < w.val.length := by simpa using hl
    have lo := ho.1
    obtain ⟨g1, g2, g3, g4⟩ := grouped_at hw hl
    have ln : Ws[l.val]!.length = n := hn _ (by rw [getElem!_pos Ws l.val (by omega)]; exact List.getElem_mem _)
    have m1 : (c.val + 1) * m.val ≤ 31 * m.val := Nat.mul_le_mul_right _ hc
    have m2 := Nat.add_mul c.val 1 m.val
    unfold code.dots_loop0_loop0.body
    simp only [en, bind_tc_ok, secret_deref]
    step as ⟨g, eg⟩
    rw [← eg] at g1 g2 g3 g4
    have gm : g.groups.val = m.val := by omega
    rw [gm] at g3 g4
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have f : i1.val * m.val ≤ Usize.max := by rw [e1]; omega
    step as ⟨i2, e2⟩
    rw [e1] at e2
    step as ⟨s, es, ls⟩
    have ls' : s.val.length = m.val := by simp only [Slice.length] at ls; omega
    step with K.dot s (alloc.vec.Vec.deref col) (u := fun k l' => Ws[l.val]!.getD (4 * k + l') 0 ⟨c.val, hc⟩) (A := 2 ^ 28) (A' := 2 ^ 27)
      (by simp [Slice.length, ls', lc]) (by simp only [Slice.length]; omega) (fun k hk => by
        rw [es, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, ei]; exact g4 ⟨_, hc⟩ k (by omega)) (by rw [deref_val]; exact hcol) (by norm_num) as ⟨z, ez⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨a1, ea1⟩
    have la : a.val.length = 31 := by simpa using a.property
    refine ⟨_, rfl, by simp [eb, lo], fun l' hl' c' k => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set]
    by_cases same : l' = l.val
    · rw [if_pos ⟨same, by omega⟩, ea1, Array.set_val_eq, get_set]
      by_cases s2 : c'.val = c.val
      · rw [if_pos ⟨s2, by omega⟩, same, show c' = ⟨c.val, hc⟩ from Fin.ext s2, ← dot_fours, ln, ← hm]
        simpa only [Slice.length, ls'] using ez
      · rw [if_neg (by tauto), ea, ← getElem!_pos o.val l.val (by omega), ← same]
        exact ho.2 l' hl' c' (by omega)
    · rw [if_neg (by tauto)]; exact ho.2 l' hl' c' (by omega)
  · intro it it' o en ho
    unfold code.dots_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, ho.1, fun l hl c' k => ho.2 l hl c' (by simp; omega)⟩

theorem dots_ok (w : Slice code.Grouped) (Ws t V n) (hw : List.Forall₂ IsGrouped w.val Ws) (ne : Ws ≠ []) (hn : ∀ W ∈ Ws, W.length = n)
    (ht : IsTable t V) (fit : n ≤ V.length) (few : V.length ≤ 2 ^ 24) :
    code.dots w t ⦃ a => List.Forall₂ IsCols a.val (Ws.map (dot · V 0)) ⦄ := by
  have lw := hw.length_eq
  have pos : 0 < Ws.length := List.length_pos_iff.2 ne
  have big := usize_big
  obtain ⟨g1, g2, -, -⟩ := grouped_at hw (l := 0) (by omega)
  have ln : Ws[0]!.length = n := hn _ (by rw [getElem!_pos Ws 0 pos]; exact List.getElem_mem _)
  unfold code.dots code.dots_loop0
  step as ⟨g, eg⟩
  step as ⟨g', eg'⟩
  have r0 : g.rows.val = n := by rw [eg]; exact g1.trans ln
  have m0 : g'.groups.val = (n + 3) / 4 := by rw [eg', ← ln]; exact g2
  refine spec_bind (show _ ⦃ (o : Out) => o.val.length = w.val.length ⦄ from spec_mono (alloc.vec.from_elem_spec _ _ _ (cols_clone _)) fun o ho => by simp [ho.1]) fun o eo => ?_
  step with fours_spec as ⟨col, ecol⟩
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun k (s : Out × alloc.vec.Vec zq.four.Four) => Filled Ws V s.1 (fun _ c => c < k) ∧ s.2.val.length = g'.groups.val) _ _ _ _ (by simp)
    ⟨⟨by simp [eo, lw], fun _ _ _ k => by simp at k⟩, by simp [ecol]⟩ ?_ ?_
  · rintro c it it' ⟨o, col⟩ hc en ⟨ho, lc⟩
    have hc : c.val < 31 := by simpa using hc
    have l := ht.2.1; have rows := ht.1
    have m1 : (c.val + 1) * V.length ≤ 31 * V.length := Nat.mul_le_mul_right _ hc
    have m2 := Nat.add_mul c.val 1 V.length
    dsimp only at ho lc
    unfold code.dots_loop0.body
    simp only [en, bind_tc_ok, secret_deref, secret_deref_mut, lift, alloc.vec.Vec.deref_mut]
    have f1 : c.val * t.rows.val ≤ Usize.max := by rw [rows]; omega
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    rw [rows] at ei e1
    step as ⟨i2, e2⟩
    step as ⟨s, es, ls⟩
    have h1 := column ht ⟨c, hc⟩ (first := 0) (n := n) (a := i.val) (b := i2.val) (by omega) ei (by omega)
    have lc' : col.slice.val.length = g'.groups.val := lc
    step with K.group s col.slice (es ▸ h1) (by simp only [Slice.length] at ls ⊢; omega) (by simp only [Slice.length]; omega) as ⟨s2, l2, h2⟩
    step with lists_loop w hw hn (by omega) g'.groups m0 ⟨s2⟩ c hc (l2.trans lc') h2 o ho as ⟨o1, ho1⟩
    exact ⟨_, rfl, ho1, l2.trans lc'⟩
  · rintro it it' ⟨o, col⟩ en ⟨ho, -⟩
    unfold code.dots_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, List.forall₂_of_length_eq_of_get (by simpa using ho.1) fun l h1 h2 => ?_⟩
    have hl : l < Ws.length := by simpa using h2
    simp only [List.get_eq_getElem, List.getElem_map]
    refine .of_get fun c => ?_
    have := ho.2 l hl c (by simp)
    rwa [getElem!_pos o.val l h1, getElem!_pos Ws l hl] at this
end Refine.GlazeLasting.Code
