import Refine.Pingo.Proof.Engine.Circuit.Code
/-! # The wires at the start -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
open Engine (carries)
variable {τ : Tower} {W m n : ℕ} {fair : alloc.vec.Vec small.Wire}

def init (τ : Tower) (W n : ℕ) (fair : List small.Wire) (i : ℕ) : ℕ → τ.E :=
  match first n i with | none => 0 | some none => 1 | some (some j) => val τ W fair [j]
def Upto (τ : Tower) (W m n : ℕ) (fair : List small.Wire) (D : ℕ → Prop) (ws : List small.Wire) : Prop := ws.length = maskAt n ∧
  ∀ i (h : i < ws.length), ws[i].val.length = 8 * W ∧ (first n i = none ∨ D i → IsWire τ W m ws[i] (init τ W n fair i))
theorem Upto.put {f D ws} (h : Upto τ W m n f D ws) (j : ℕ) (u) (hu : IsWire τ W m u (init τ W n f j)) {D' : ℕ → Prop} (hd : ∀ i, D' i → D i ∨ i = j) :
    Upto τ W m n f D' (ws.set j u) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  rw [List.getElem_set]
  split
  · subst_vars; exact ⟨hu.1, fun _ => hu⟩
  · exact ⟨(h.2 i _).1, fun c => (h.2 i _).2 (c.imp_right fun c => (hd i c).resolve_right fun e => by omega)⟩
theorem first_low {i : ℕ} (h : i < 226) : first n i = first 0 i := by simp only [first, if_pos h]
theorem copied (hf : ∀ u ∈ fair.val, u.val.length = 8 * W) {i j : ℕ} (e : first n i = some (some j)) (hj : j < fair.val.length) :
    IsWire τ W m fair.val[j] (init τ W n fair.val i) := by
  rw [init, e]
  exact ⟨hf _ (List.getElem_mem hj), fun k _ => by
    simp only [val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rw [getElem!_pos fair.val j hj]⟩
theorem zeros_spec (w : Usize) (hw : w.val = W) (hW : W ≤ 2 ^ 10) (k : Usize) (v : alloc.vec.Vec small.Wire) (hl : v.length + k.val < 2 ^ 20) :
    circuit.Circuit.new_loop0 ⟨0#usize, k⟩ w v ⦃ y => ∃ l, y.val = v.val ++ l ∧ l.length = k.val ∧ ∀ u ∈ l, IsWire τ W m u 0 ⦄ := by
  unfold circuit.Circuit.new_loop0
  have big := @usize_big
  refine index_loop _ (fun j (y : alloc.vec.Vec small.Wire) => ∃ l, y.val = v.val ++ l ∧ l.length = j ∧ ∀ u ∈ l, IsWire τ W m u 0) _ _ _ _ (by simp)
    ⟨[], by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨l, h1, h2, h3⟩
    simp only [circuit.Circuit.new_loop0.body, e, bind_tc_ok]
    step with zero_spec τ (n := m) w (by omega) as ⟨z, hz⟩
    have : y.val.length = v.val.length + i.val := by rw [h1]; simp [h2]
    step as ⟨u, hu⟩
    refine ⟨_, rfl, l ++ [z], by rw [hu, h1, List.append_assoc], by simp [h2], fun x hx => ?_⟩
    rcases List.mem_append.1 hx with c | c
    · exact h3 x c
    · rw [List.mem_singleton.1 c, ← hw]; exact hz
  · rintro it it' y e h
    simp only [circuit.Circuit.new_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

variable (hf : ∀ u ∈ fair.val, u.val.length = 8 * W) (hl : fair.length = 94 + n)
include hf hl
theorem tables_spec (w : Usize) (hw : w.val = W) (hW : W ≤ 2 ^ 10) (hm : m ≤ 64 * W) (ws : alloc.vec.Vec small.Wire) (h : Upto τ W m n fair.val (fun _ => False) ws.val) :
    circuit.Circuit.new_loop1 ⟨0#usize, 2#usize⟩ w fair ws ⦃ y => Upto τ W m n fair.val (· < 226) y.val ⦄ := by
  have big := @usize_big
  have hl' : fair.val.length = 94 + n := hl
  unfold circuit.Circuit.new_loop1
  refine index_loop _ (fun t (y : alloc.vec.Vec small.Wire) => Upto τ W m n fair.val (· < 113 * t) y.val) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro t it it' y ht e hy
    have ht : t.val < 2 := ht
    simp only [circuit.Circuit.new_loop1.body, e, bind_tc_ok, table_eq]
    step with one_spec τ (n := m) w (by omega) (by omega) as ⟨o, ho⟩
    step as ⟨i, ei⟩
    have len := hy.1; rw [maskAt] at len
    step as ⟨_, back, _, hb⟩
    have f0 : first n i.val = some none := by
      have : ∀ t < 2, first 0 (t * 113) = some none := by decide +kernel
      rw [first_low (by omega), ei]; exact this _ ht
    have y1 : Upto τ W m n fair.val (· ≤ 113 * t.val) (back o).val := by
      rw [hb, alloc.vec.Vec.set_val_eq]; exact hy.put _ _ (by rw [init, f0, ← hw]; exact ho) fun _ _ => by omega
    have a : circuit.Circuit.new_loop1_loop0 ⟨0#usize, 4#usize⟩ fair (back o) t ⦃ z =>
        Upto τ W m n fair.val (fun i => i ≤ 113 * t.val ∨ ∃ b < 4, i = 113 * t.val + 2 ^ b) z.val ⦄ := by
      unfold circuit.Circuit.new_loop1_loop0
      refine index_loop _ (fun k (z : alloc.vec.Vec small.Wire) => Upto τ W m n fair.val (fun i => i ≤ 113 * t.val ∨ ∃ b < k, i = 113 * t.val + 2 ^ b) z.val)
        _ _ _ _ (by simp) (by simpa using y1) ?_ ?_
      · intro b it it' z hb e hz
        have hb : b.val < 4 := hb
        have lz := hz.1; rw [maskAt] at lz
        simp only [circuit.Circuit.new_loop1_loop0.body, e, bind_tc_ok, table_eq]
        step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨x, ex⟩; step with copy_spec as ⟨x1, ex1⟩; step as ⟨i3, e3⟩
        step with Usize.ShiftLeft_spec 1#usize b (by cases System.Platform.numBits_eq <;> omega) as ⟨i4, e4, _⟩
        have v4 : i4.val = 2 ^ b.val ∧ i4.val ≤ 8 := by
          rw [e4, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by have : 2 ^ b.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega); scalar_tac)]
          exact ⟨rfl, Nat.pow_le_pow_right (n := 2) (by norm_num) (show b.val ≤ 3 by omega)⟩
        step as ⟨i5, e5⟩
        step as ⟨_, bk, _, hk⟩
        have f : first n i5.val = some (some i2.val) := by
          have : ∀ t < 2, ∀ b < 4, first 0 (t * 113 + 2 ^ b) = some (some (47 * t + b)) := by decide +kernel
          rw [first_low (by omega), e5, e3, v4.1, e2, e1]; exact this _ ht _ hb
        refine ⟨_, rfl, ?_⟩
        rw [hk, alloc.vec.Vec.set_val_eq]
        refine hz.put _ _ (by rw [ex1, ex]; exact copied hf f _) ?_
        rintro i (c | ⟨d, c1, c2⟩)
        · exact .inl (.inl c)
        · by_cases q : d = b.val
          · exact .inr (by rw [c2, q]; omega)
          · exact .inl (.inr ⟨d, by omega, c2⟩)
      · intro it it' z e hz
        simp only [circuit.Circuit.new_loop1_loop0.body, e, bind_tc_ok]; exact ⟨_, rfl, hz⟩
    step with a as ⟨y2, h2⟩
    have b : circuit.Circuit.new_loop1_loop1 ⟨0#usize, 43#usize⟩ fair y2 t ⦃ z => Upto τ W m n fair.val
        (fun i => (i ≤ 113 * t.val ∨ ∃ b < 4, i = 113 * t.val + 2 ^ b) ∨ 113 * t.val + 16 ≤ i ∧ i < 113 * t.val + 16 + 43) z.val ⦄ := by
      unfold circuit.Circuit.new_loop1_loop1
      refine index_loop _ (fun k (z : alloc.vec.Vec small.Wire) => Upto τ W m n fair.val
        (fun i => (i ≤ 113 * t.val ∨ ∃ b < 4, i = 113 * t.val + 2 ^ b) ∨ 113 * t.val + 16 ≤ i ∧ i < 113 * t.val + 16 + k) z.val)
        _ _ _ _ (by simp) ⟨h2.1, fun i hi => ⟨(h2.2 i hi).1, fun c => (h2.2 i hi).2 (c.imp_right fun c => c.resolve_right (by simp))⟩⟩ ?_ ?_
      · intro s it it' z hs e hz
        have hs : s.val < 43 := hs
        have lz := hz.1; rw [maskAt] at lz
        simp only [circuit.Circuit.new_loop1_loop1.body, e, bind_tc_ok, table_eq]
        step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨x, ex⟩; step with copy_spec as ⟨x1, ex1⟩; step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
        step as ⟨_, bk, _, hk⟩
        have f : first n i5.val = some (some i2.val) := by
          have : ∀ t < 2, ∀ s < 43, first 0 (t * 113 + 16 + s) = some (some (47 * t + 4 + s)) := by decide +kernel
          rw [first_low (by omega), e5, e4, e3, e2, e1, e0]; exact this _ ht _ hs
        refine ⟨_, rfl, ?_⟩
        rw [hk, alloc.vec.Vec.set_val_eq]
        exact hz.put _ _ (by rw [ex1, ex]; exact copied hf f _) fun i c => c.elim (fun c => .inl (.inl c)) fun c => by omega
      · intro it it' z e hz
        simp only [circuit.Circuit.new_loop1_loop1.body, e, bind_tc_ok]; exact ⟨_, rfl, hz⟩
    step with b as ⟨y3, h3⟩
    have c : circuit.Circuit.new_loop1_loop2 ⟨0#usize, 5#usize⟩ fair y3 t ⦃ z => Upto τ W m n fair.val
        (fun i => ((i ≤ 113 * t.val ∨ ∃ b < 4, i = 113 * t.val + 2 ^ b) ∨ 113 * t.val + 16 ≤ i ∧ i < 113 * t.val + 16 + 43) ∨
          ∃ b < 5, i = 113 * t.val + 59 + sta b) z.val ⦄ := by
      unfold circuit.Circuit.new_loop1_loop2
      refine index_loop _ (fun k (z : alloc.vec.Vec small.Wire) => Upto τ W m n fair.val
        (fun i => ((i ≤ 113 * t.val ∨ ∃ b < 4, i = 113 * t.val + 2 ^ b) ∨ 113 * t.val + 16 ≤ i ∧ i < 113 * t.val + 16 + 43) ∨
          ∃ b < k, i = 113 * t.val + 59 + sta b) z.val) _ _ _ _ (by simp) (by simpa using h3) ?_ ?_
      · intro s it it' z hs e hz
        have hs : s.val < 5 := hs
        have lz := hz.1; rw [maskAt] at lz
        have := blk_sta _ hs
        simp only [circuit.Circuit.new_loop1_loop2.body, e, bind_tc_ok, table_eq]
        step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step with starts_spec s hs as ⟨j, ej⟩; step as ⟨i2, e2⟩; step as ⟨x, ex⟩
        step with copy_spec as ⟨x1, ex1⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step with starts_spec s hs as ⟨j', ej'⟩; step as ⟨i5, e5⟩
        step as ⟨_, bk, _, hk⟩
        have f : first n i5.val = some (some i2.val) := by
          have : ∀ t < 2, ∀ s < 5, first 0 (t * 113 + 59 + sta s) = some (some (47 * t + 4 + sta s)) := by decide +kernel
          rw [first_low (by omega), e5, e4, e3, e2, e1, e0, ej, ej']; exact this _ ht _ hs
        refine ⟨_, rfl, ?_⟩
        rw [hk, alloc.vec.Vec.set_val_eq]
        refine hz.put _ _ (by rw [ex1, ex]; exact copied hf f _) ?_
        rintro i (c | ⟨d, c1, c2⟩)
        · exact .inl (.inl c)
        · by_cases q : d = s.val
          · exact .inr (by rw [c2, q]; omega)
          · exact .inl (.inr ⟨d, by omega, c2⟩)
      · intro it it' z e hz
        simp only [circuit.Circuit.new_loop1_loop2.body, e, bind_tc_ok]; exact ⟨_, rfl, hz⟩
    step with c as ⟨y4, h4⟩
    refine ⟨_, rfl, h4.1, fun i hi => ⟨(h4.2 i hi).1, fun q => (h4.2 i hi).2 (q.elim .inl fun q => ?_)⟩⟩
    have : ∀ t < 2, ∀ i < 113 * (t + 1), first 0 i = none ∨ ((i ≤ 113 * t ∨ ∃ b < 4, i = 113 * t + 2 ^ b) ∨ 113 * t + 16 ≤ i ∧ i < 113 * t + 16 + 43) ∨
      ∃ b < 5, i = 113 * t + 59 + sta b := by decide +kernel
    rw [first_low (by omega)]; exact this _ ht _ q
  · intro it it' y e hy
    simp only [circuit.Circuit.new_loop1.body, e, bind_tc_ok]; exact ⟨_, rfl, hy⟩

omit hf hl in
theorem extend_spec (v x : alloc.vec.Vec small.Wire) (h : v.length + x.length < 2 ^ 20) : alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend Global
    (core.iter.traits.collect.IntoIteratorVec small.Wire) v x ⦃ y => y.val = v.val ++ x.val ⦄ := by
  have big := @usize_big
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  refine spec_bind (Pₘ := fun j => j = x) ((spec_ok _).2 rfl) ?_
  intro x' hx'
  rw [hx']
  refine loop.spec_decr_nat (fun s : alloc.vec.Vec small.Wire × alloc.vec.Vec small.Wire => s.1.val.length)
    (fun s => s.2.val ++ s.1.val = v.val ++ x.val) _ _ _ ?_ rfl
  rintro ⟨j, u⟩ e
  have len : u.val.length + j.val.length = v.val.length + x.val.length := by simpa using congrArg List.length e
  simp only [alloc.vec.into_iter.IteratorIntoIter.next]
  split
  · rename_i c; simp only [bind_tc_ok]; exact (spec_ok _).2 (by simpa [c] using e)
  · rename_i a l c
    simp only [bind_tc_ok]
    rw [c] at len e
    refine spec_bind (alloc.vec.Vec.push_spec u a (by simp at len h; omega)) fun y hy => (spec_ok _).2 ?_
    simp only [alloc.vec.Vec.from_val, hy, c]
    exact ⟨by simpa using e, by simp⟩

theorem new_wires (row : params.Row) (ha : row.active.val ≤ 17) (hn : row.chain.val = n ∧ 2 ≤ n ∧ n ≤ 21) (far w : Usize) (hw : w.val = W) (hW : W ≤ 2 ^ 10)
    (hm : m ≤ 64 * W) (masks : alloc.vec.Vec small.Wire) (hk : masks.length = 13 * row.active.val) :
    circuit.Circuit.new row far w fair masks ⦃ c => c.row = row ∧ c.far = far ∧ c.words = w ∧ c.shown.val = [] ∧ ∃ ws l,
      c.wires.val = ws ++ masks.val ++ l ∧ Upto τ W m n fair.val (fun _ => True) ws ∧ l.length = below row.active.val 13 ∧ ∀ u ∈ l, IsWire τ W m u 0 ⦄ := by
  have big := @usize_big
  have hl' : fair.val.length = 94 + n := hl
  obtain ⟨n0, n1, n2⟩ := hn
  unfold circuit.Circuit.new
  simp only [chain_eq, bind_tc_ok, score_bits]
  step as ⟨i0, e0⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  refine spec_bind (zeros_spec (τ := τ) (m := m) w hw hW i3 (alloc.vec.Vec.new small.Wire) (by simp; omega)) ?_
  rintro w0 ⟨l0, g1, g2, g3⟩
  have g1 : w0.val = l0 := by simpa using g1
  have u0 : Upto τ W m n fair.val (fun _ => False) w0.val := ⟨by rw [g1, g2, maskAt]; omega, fun i hi =>
    have z := g3 _ (g1 ▸ List.getElem_mem hi)
    ⟨z.1, fun c => by rw [init, c.resolve_right id]; exact z⟩⟩
  step with tables_spec hf hl w hw hW hm w0 u0 as ⟨w1, u1⟩
  have a : circuit.Circuit.new_loop2 ⟨0#usize, row.chain⟩ fair w1 ⦃ z => Upto τ W m n fair.val (fun i => i < 226 ∨ 252 ≤ i ∧ i < 252 + n) z.val ⦄ := by
    unfold circuit.Circuit.new_loop2
    refine index_loop _ (fun k (z : alloc.vec.Vec small.Wire) => Upto τ W m n fair.val (fun i => i < 226 ∨ 252 ≤ i ∧ i < 252 + k) z.val)
      _ _ _ _ (by simp) ⟨u1.1, fun i hi => ⟨(u1.2 i hi).1, fun c => (u1.2 i hi).2 (c.imp_right fun c => c.resolve_right (by simp))⟩⟩ ?_ ?_
    · intro s it it' z hs e hz
      have lz := hz.1; rw [maskAt] at lz
      simp only [circuit.Circuit.new_loop2.body, e, bind_tc_ok, chain_eq]
      step as ⟨i1, e1⟩; step as ⟨x, ex⟩; step with copy_spec as ⟨x1, ex1⟩; step as ⟨i5, e5⟩
      step as ⟨_, bk, _, hk⟩
      have f : first n i5.val = some (some i1.val) := by
        rw [first, if_neg (by omega), if_pos (by omega), show 94 + i5.val - 252 = i1.val by omega]
      refine ⟨_, rfl, ?_⟩
      rw [hk, alloc.vec.Vec.set_val_eq]
      exact hz.put _ _ (by rw [ex1, ex]; exact copied hf f _) fun i c => by omega
    · intro it it' z e hz
      simp only [circuit.Circuit.new_loop2.body, e, bind_tc_ok]; exact ⟨_, rfl, n0 ▸ hz⟩
  step with a as ⟨w2, u2⟩
  have lz := u2.1; rw [maskAt] at lz
  step with one_spec τ (n := m) w (by omega) (by omega) as ⟨o, ho⟩
  step as ⟨i5, e5⟩
  step as ⟨_, b1, _, hb1⟩
  step as ⟨x, ex⟩; step with copy_spec as ⟨x1, ex1⟩
  have u3 : Upto τ W m n fair.val (fun i => i < 226 ∨ 252 ≤ i ∧ i ≤ 252 + n) (b1 o).val := by
    rw [hb1, alloc.vec.Vec.set_val_eq]
    refine u2.put _ _ ?_ fun i c => by omega
    rw [init, first, if_neg (by omega), if_neg (by omega), if_pos (by omega), ← hw]; exact ho
  have l3 := u3.1; rw [maskAt] at l3
  step as ⟨i7, e7⟩; step as ⟨i8, e8⟩
  step as ⟨_, b2, _, hb2⟩
  have u4 : Upto τ W m n fair.val (fun i => i < 226 ∨ 252 ≤ i ∧ i ≤ 253 + n) (b2 x1).val := by
    rw [hb2, alloc.vec.Vec.set_val_eq]
    refine u3.put _ _ ?_ fun i c => by omega
    rw [ex1, ex]; exact copied hf (by rw [first, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]) _
  have l4 := u4.1; rw [maskAt] at l4
  have hk' : masks.val.length = 13 * row.active.val := hk
  step with extend_spec (b2 x1) masks (by simp only [alloc.vec.Vec.length]; omega) as ⟨w5, e5'⟩
  step with carries_spec row ha as ⟨oo, hoo⟩
  have z : circuit.Circuit.new_loop3 ⟨0#usize, 13#usize⟩ w w5 oo ⦃ y => ∃ l, y.val = w5.val ++ l ∧ l.length = below row.active.val 13 ∧ ∀ u ∈ l, IsWire τ W m u 0 ⦄ := by
    unfold circuit.Circuit.new_loop3
    refine index_loop _ (fun k (y : alloc.vec.Vec small.Wire) => ∃ l, y.val = w5.val ++ l ∧ l.length = below row.active.val k ∧ ∀ u ∈ l, IsWire τ W m u 0)
      _ _ _ _ (by simp) ⟨[], by simp [below]⟩ ?_ ?_
    · rintro i it it' y hi e ⟨l, h1, h2, h3⟩
      simp only [circuit.Circuit.new_loop3.body, e, bind_tc_ok]
      step with carry_at oo hoo i hi as ⟨k, ek⟩
      have := below_small ha (show i.val + 1 ≤ 13 from hi); rw [below_succ] at this
      have ly : y.val.length = 253 + 2 * n + 13 * row.active.val + l.length := by rw [h1, e5']; simp; omega
      refine spec_bind (zeros_spec (τ := τ) (m := m) w hw hW k y (by simp only [alloc.vec.Vec.length]; omega)) ?_
      rintro y' ⟨l', q1, q2, q3⟩
      exact (spec_ok _).2 ⟨_, rfl, l ++ l', by rw [q1, h1, List.append_assoc], by rw [List.length_append, below_succ]; omega,
        fun u hu => (List.mem_append.1 hu).elim (h3 u) (q3 u)⟩
    · intro it it' y e hy
      simp only [circuit.Circuit.new_loop3.body, e, bind_tc_ok]; exact ⟨_, rfl, hy⟩
  refine spec_bind z ?_
  rintro w6 ⟨l, q1, q2, q3⟩
  refine (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, (b2 x1).val, l, by rw [q1, e5'], ⟨u4.1, fun i hi => ⟨(u4.2 i hi).1, fun _ => (u4.2 i hi).2 ?_⟩⟩, q2, q3⟩
  by_cases c : i < 226 ∨ 252 ≤ i ∧ i ≤ 253 + n
  · exact .inr c
  · exact .inl (by rw [first, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
end Cc

end Refine.Pingo.Eng
