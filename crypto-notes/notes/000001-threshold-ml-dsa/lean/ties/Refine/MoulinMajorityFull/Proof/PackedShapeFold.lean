import Refine.MoulinMajorityFull.Proof.PackedShapeReader
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ}

theorem idx_iff {k v s n : ℕ} (hs : s < k) : n = k * v + s ↔ n / k = v ∧ n % k = s := by
  have hk : 0 < k := by omega
  constructor
  · rintro rfl
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]; simp
  · rintro ⟨rfl, rfl⟩; exact (Nat.div_add_mod n k).symm

theorem fold_weights_spec (L : Laws I m) (ws : alloc.vec.Vec (alloc.vec.Vec F)) (place : Usize)
    (hw : ∀ w ∈ ws.val, place.val < w.val.length ∧ Goods L w.val) (out : alloc.vec.Vec F) (ho : out.val = []) :
    packed.slots.SlotReader.fold_loop0 ⟨0#usize, alloc.vec.Vec.len ws⟩ ws place out ⦃ r => Goods L r.val ∧
      r.val.map L.val = ws.val.map fun w => (w.val.map L.val).getD place.val 0 ⦄ := by
  unfold packed.slots.SlotReader.fold_loop0
  refine span_loop _ (fun p (v : alloc.vec.Vec F) => v.val.length = p ∧ Goods L v.val ∧
    v.val.map L.val = (ws.val.take p).map fun w => (w.val.map L.val).getD place.val 0) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho, Goods], by simp [ho]⟩ ?_ ?_
  · intro s it it' v hs e ⟨h1, h2, h3⟩
    have hs' : s.val < ws.val.length := by simpa using hs
    obtain ⟨hp, gw⟩ := hw _ (List.getElem_mem hs')
    simp only [packed.slots.SlotReader.fold_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw1⟩
    subst hw1
    step as ⟨x, hx⟩
    have hlen : v.val.length < Usize.max := by rw [h1]; scalar_tac
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', h1], ?_, ?_⟩
    · intro y hy; rw [hv', List.mem_append] at hy; rcases hy with hy | hy
      · exact h2 y hy
      · simp at hy; rw [hy, hx]; exact gw _ (List.getElem_mem _)
    · rw [hv', List.map_append, h3, List.take_add_one, List.map_append]
      simp [List.getElem?_eq_getElem hs', hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  · intro it it' v e I
    simp only [packed.slots.SlotReader.fold_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.2.1, ?_⟩
    rw [I.2.2, List.take_of_length_le (by simp)]

def foldT (S W V : ℕ → ZMod m) (k v s n : ℕ) : ZMod m :=
  if n / k < v ∨ (n / k = v ∧ n % k < s) then S n + W (n % k) * V (n / k) else S n

theorem foldT_next (S W V : ℕ → ZMod m) {k : ℕ} (hk : 0 < k) (v : ℕ) : foldT S W V k v k = foldT S W V k (v + 1) 0 := by
  funext n; unfold foldT; have := Nat.mod_lt n hk
  congr 1; apply propext; omega

theorem fold_inner_spec (L : Laws I m) (values sums : Slice F) (weight : alloc.vec.Vec F) (k v : Usize) (S W V : ℕ → ZMod m) (N : ℕ)
    (hN : N = values.val.length * k.val) (hNm : N ≤ Usize.max) (hv : v.val < values.val.length)
    (hwl : weight.val.length = k.val) (gw : Goods L weight.val) (gv : Goods L values.val)
    (hW : ∀ s < k.val, ∀ h : s < weight.val.length, W s = L.val weight.val[s])
    (hV : ∀ h : v.val < values.val.length, V v.val = L.val values.val[v.val])
    (hl : sums.val.length = N) (gs : Goods L sums.val)
    (hs : sums.val.map L.val = (List.range N).map (foldT S W V k.val v.val 0)) :
    packed.slots.SlotReader.fold_loop1_loop0 I ⟨0#usize, k⟩ values sums k weight v
      ⦃ r => r.val.length = N ∧ Goods L r.val ∧ r.val.map L.val = (List.range N).map (foldT S W V k.val v.val k.val) ⦄ := by
  unfold packed.slots.SlotReader.fold_loop1_loop0
  refine span_loop _ (fun p (r : Slice F) => r.val.length = N ∧ Goods L r.val ∧
    r.val.map L.val = (List.range N).map (foldT S W V k.val v.val p)) _ _ _ _ (by simp)
    ⟨hl, gs, hs⟩ ?_ ?_
  · intro s it it' r hs' e ⟨h1, h2, h3⟩
    simp only [packed.slots.SlotReader.fold_loop1_loop0.body, e, bind_tc_ok]
    have hsk : s.val < k.val := by simpa using hs'
    have hidx : k.val * v.val + s.val < N := by
      have : k.val * (v.val + 1) ≤ k.val * values.val.length := Nat.mul_le_mul_left _ (by omega)
      rw [hN, Nat.mul_comm (values.val.length)]; nlinarith
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    have hsw : s.val < weight.val.length := by omega
    step as ⟨w1, hw1⟩
    step as ⟨y, hy⟩
    have gx : L.good x := h2 x (by rw [hx]; exact List.getElem_mem _)
    have gw1 : L.good w1 := gw w1 (by rw [hw1]; exact List.getElem_mem _)
    have gy : L.good y := gv y (by rw [hy]; exact List.getElem_mem _)
    refine spec_bind (L.mul w1 y gw1 gy) fun z ⟨gz, ez⟩ => ?_
    refine spec_bind (L.add x z gx gz) fun a ⟨ga, ea⟩ => ?_
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨r', hr'⟩
    have e3 : i3.val = k.val * v.val + s.val := by rw [hi3, hi2]
    refine ⟨_, rfl, by rw [hr']; simp [h1], ?_, ?_⟩
    · intro u hu; rw [hr'] at hu; simp only [Slice.set_val_eq] at hu
      rcases List.mem_or_eq_of_mem_set hu with hu | hu
      · exact h2 u hu
      · exact hu ▸ ga
    · rw [hr', Slice.set_val_eq, List.map_set, h3, e3]
      apply List.ext_getElem (by simp)
      intro n hn1 hn2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range] at hn1 ⊢
      by_cases hn : k.val * v.val + s.val = n
      · rw [if_pos hn]
        obtain ⟨hd, hm⟩ := (idx_iff hsk).1 hn.symm
        have hxv : L.val x = foldT S W V k.val v.val s.val n := by
          have hnr : n < r.val.length := by omega
          have hi : i1.val = n := by rw [hi1, hi0]; exact hn
          have hx' : x = r.val[n]'hnr := by simp [hx, hi]
          have := List.getElem_of_eq h3 (i := n) (by simp; omega)
          simp only [List.getElem_map, List.getElem_range] at this
          rw [hx', this]
        rw [ea, ez, hxv, hw1, hy, ← hW _ hsk hsw, ← hV hv]
        unfold foldT; simp [hd, hm]
      · rw [if_neg hn]; unfold foldT
        have : ¬ (n / k.val = v.val ∧ n % k.val = s.val) := fun h => hn ((idx_iff hsk).2 h).symm
        congr 1; apply propext; omega
  · intro it it' r e I
    simp only [packed.slots.SlotReader.fold_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem fold_outer_spec (L : Laws I m) (values sums : Slice F) (weight : alloc.vec.Vec F) (k : Usize) (S W V : ℕ → ZMod m)
    (N : ℕ) (hk : 0 < k.val) (hN : N = values.val.length * k.val) (hNm : N ≤ Usize.max)
    (hwl : weight.val.length = k.val) (gw : Goods L weight.val) (gv : Goods L values.val)
    (hW : ∀ s < k.val, ∀ h : s < weight.val.length, W s = L.val weight.val[s])
    (hV : ∀ v (h : v < values.val.length), V v = L.val values.val[v])
    (hl : sums.val.length = N) (gs : Goods L sums.val)
    (hs : sums.val.map L.val = (List.range N).map (foldT S W V k.val 0 0)) :
    packed.slots.SlotReader.fold_loop1 I ⟨0#usize, Slice.len values⟩ values sums k weight
      ⦃ r => r.val.length = N ∧ Goods L r.val ∧ r.val.map L.val = (List.range N).map (foldT S W V k.val values.val.length 0) ⦄ := by
  unfold packed.slots.SlotReader.fold_loop1
  refine span_loop _ (fun p (r : Slice F) => r.val.length = N ∧ Goods L r.val ∧
    r.val.map L.val = (List.range N).map (foldT S W V k.val p 0)) _ _ _ _ (by simp) ⟨hl, gs, hs⟩ ?_ ?_
  · intro v it it' r hv e ⟨h1, h2, h3⟩
    have hv' : v.val < values.val.length := by simpa using hv
    simp only [packed.slots.SlotReader.fold_loop1.body, e, bind_tc_ok]
    step with fold_inner_spec L values r weight k v S W V N hN hNm hv' hwl gw gv hW (hV v.val) h1 h2 h3 as ⟨r', e1, e2, e3⟩
    exact ⟨_, rfl, e1, e2, by rw [e3, foldT_next S W V hk]⟩
  · intro it it' r e I
    simp only [packed.slots.SlotReader.fold_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

@[step] theorem reader_fold_spec (L : Laws I m) (R : packed.slots.SlotReader F) (place : Usize) (values sums : Slice F)
    (hk : 0 < R.weights.val.length) (hw : ∀ w ∈ R.weights.val, place.val < w.val.length ∧ Goods L w.val)
    (gv : Goods L values.val) (gs : Goods L sums.val) (hn : sums.val.length = values.val.length * R.weights.val.length) :
    packed.slots.SlotReader.fold I R place values sums ⦃ r => r.val.length = sums.val.length ∧ Goods L r.val ∧
      r.val.map L.val = (List.range sums.val.length).map fun n => (sums.val.map L.val).getD n 0 +
        (wAt L R place.val).getD (n % R.weights.val.length) 0 * (values.val.map L.val).getD (n / R.weights.val.length) 0 ⦄ := by
  unfold packed.slots.SlotReader.fold
  have hNm : sums.val.length ≤ Usize.max := by scalar_tac
  step as ⟨rv, hrv⟩
  split
  · step with fold_weights_spec L R.weights place hw _ (Code.with_capacity_val _) as ⟨wt, gwt, hwt⟩
    have hwl : wt.val.length = R.weights.val.length := by simpa using congrArg List.length hwt
    have hW : ∀ s < (alloc.vec.Vec.len R.weights).val, ∀ h : s < wt.val.length,
        (fun s => (wAt L R place.val).getD s 0) s = L.val wt.val[s] := by
      intro s hs h
      have hs' : s < R.weights.val.length := by simpa using hs
      have e := List.getElem_of_eq hwt (i := s) (by simp; omega)
      simp only [List.getElem_map] at e
      simp only [wAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs', Option.map_some,
        Option.getD_some]
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hV : ∀ v (h : v < values.val.length), (fun v => (values.val.map L.val).getD v 0) v = L.val values.val[v] := by
      intro v h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    have hs0 : sums.val.map L.val = (List.range sums.val.length).map
        (foldT (fun n => (sums.val.map L.val).getD n 0) (fun s => (wAt L R place.val).getD s 0)
          (fun v => (values.val.map L.val).getD v 0) (alloc.vec.Vec.len R.weights).val 0 0) := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp [foldT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < sums.val.length by simpa using h1)]
    step with fold_outer_spec L values sums wt (alloc.vec.Vec.len R.weights) _ _ _ sums.val.length (by simpa using hk)
      (by simpa using hn) hNm (by simpa using hwl) gwt gv hW hV rfl gs hs0 as ⟨r, e1, e2, e3⟩
    refine ⟨e1, e2, ?_⟩
    rw [e3]
    apply List.map_congr_left
    intro n hn'
    have hn2 : n < sums.val.length := List.mem_range.1 hn'
    have hk' : 0 < R.weights.val.length := hk
    have : n / R.weights.val.length < values.val.length := by
      rw [Nat.div_lt_iff_lt_mul hk', ← hn]; exact hn2
    simp [foldT, this]
  · rename_i hne
    exact absurd ((UScalar.eq_equiv _ _).2 (by rw [hrv]; simp; exact hn)) hne
end Refine.MoulinMajorityFull.Packed
