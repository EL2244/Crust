import Refine.Pingo.Proof.Engine.View
/-! # The loops of take -/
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
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open ControlFlow
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ}

theorem next_cases {T : Type} (v : alloc.vec.Vec T) : v.val = [] ∧ alloc.vec.into_iter.IteratorIntoIter.next v = ok (none, v) ∨
    ∃ x, ∃ w : alloc.vec.Vec T, v.val = x :: w.val ∧ alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x, w) := by
  rcases c : v.val with _ | ⟨x, l⟩
  · exact .inl ⟨rfl, by unfold alloc.vec.into_iter.IteratorIntoIter.next; split <;> first | rfl | simp_all⟩
  · have hl : l.length ≤ Usize.max := by have := v.len_ineq; simp [c] at this; omega
    refine .inr ⟨x, alloc.vec.Vec.from l hl, by simp [alloc.vec.Vec.from], ?_⟩
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · simp_all
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (c.symm.trans ‹_›)
      rfl
theorem items_loop {T σ β : Type} (body : alloc.vec.into_iter.IntoIter T × σ → Result (ControlFlow (alloc.vec.into_iter.IntoIter T × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (v : alloc.vec.Vec T) (s : σ) (h0 : I 0 s)
    (hs : ∀ j x it it' s, v.val[j]? = some x → alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') → I j s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (j + 1) s' ⦄)
    (hd : ∀ it it' s, alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it') → I v.val.length s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (v, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (show alloc.vec.Vec T from x.1).val.length)
    (fun x => ∃ pre, v.val = pre ++ (show alloc.vec.Vec T from x.1).val ∧ I pre.length x.2) _ _ _ ?_ ⟨[], rfl, h0⟩
  rintro ⟨it, s⟩ ⟨pre, e, h⟩
  rcases next_cases it with ⟨c, x⟩ | ⟨x, w, c, hx⟩
  · refine spec_mono (hd it it s x (by rw [e, c, List.append_nil]; exact h)) ?_
    rintro _ ⟨y, rfl, hy⟩; exact hy
  · refine spec_mono (hs pre.length x it w s (by rw [e, c]; simp) hx h) ?_
    rintro _ ⟨s', rfl, hy⟩
    exact ⟨⟨pre ++ [x], by rw [e, c]; simp, by simpa using hy⟩, by dsimp only at c ⊢; rw [c]; simp⟩
theorem IsWire.mono {τ : Tower} {W n w x y} (h : IsWire τ W n w x) (e : ∀ k < n, x k = y k) : IsWire τ W n w y :=
  ⟨h.1, fun k hk => (h.2 k hk).trans (e k hk)⟩
theorem le_wide (n : ℕ) : n ≤ 64 * wide n := by unfold wide; omega

theorem fill_spec (c : Ctx R L p n) (v : R.G.View) (x : Slice U8) (m : Usize) (hm : m.val = n) (k) (waiting) (lines) (pre)
    (hk : Filled (wide n) n (pointsOf R L (after L v (bytes x.val))) k (v.len + 1) 0)
    (hw : List.Forall₂ (fun a q => IsOutput (wide n) n (pointsOf R L (after L v (bytes x.val))) a.1 q ∧ IsWire R.τ (wide n) n a.2 fun k =>
      (Rig.circuit Γ).mask ((pointsOf R L v).μ k) q) waiting.val (sentIn Γ (v.len + 1)))
    (hl : List.Forall₂ (IsLine R.τ (wide n) n) lines.val (pre.map (rowOf R (pointsOf R L (after L v (bytes x.val))))))
    (hp : pre.length + (sentIn Γ (v.len + 1)).length ≤ 2 ^ 10) (hx : (sentIn Γ (v.len + 1)).length * n ≤ 8 * x.length) (l o d i r g u s) :
    Engine.take_loop0 waiting l o d i r g u s x m k lines 0#usize ⦃ k' lines' =>
      Filled (wide n) n (pointsOf R L (after L v (bytes x.val))) k' (v.len + 1) (sentIn Γ (v.len + 1)).length ∧
      List.Forall₂ (IsLine R.τ (wide n) n) lines'.val ((pre ++ sentIn Γ (v.len + 1)).map (rowOf R (pointsOf R L (after L v (bytes x.val))))) ⦄ := by
  have big := @usize_big
  have most := c.most
  generalize hI : pointsOf R L (after L v (bytes x.val)) = I at *
  have hμ : (pointsOf R L v).μ = I.μ := hI ▸ rfl
  unfold Engine.take_loop0
  refine items_loop _ (fun j (y : circuit.Circuit × alloc.vec.Vec check.Line × Usize) => Filled (wide n) n I y.1 (v.len + 1) j ∧
    List.Forall₂ (IsLine R.τ (wide n) n) y.2.1.val ((pre ++ (sentIn Γ (v.len + 1)).take j).map (rowOf R I)) ∧ y.2.2.val = j * n) _ _ _
    ⟨hk, by simpa using hl, by simp⟩ ?_ ?_
  · rintro j ⟨out, mk⟩ it it' ⟨k, lines, b⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨j1, e1⟩ := List.getElem?_eq_some_iff.1 hj
    have j2 : j < (sentIn Γ (v.len + 1)).length := hw.length_eq ▸ j1
    have hq := List.getElem?_eq_getElem j2
    have g := hw.get j1 j2
    simp only [List.get_eq_getElem, e1] at g
    obtain ⟨⟨o1, o2, o3⟩, o4⟩ := g
    generalize (sentIn Γ (v.len + 1))[j] = q at hq o1 o2 o3 o4
    have up1 : (j + 1) * n ≤ (sentIn Γ (v.len + 1)).length * n := Nat.mul_le_mul_right _ j2
    have up2 : (sentIn Γ (v.len + 1)).length * n ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul (by omega) most
    rw [Nat.succ_mul] at up1
    have ll : lines.val.length < 2 ^ 11 := by rw [h2.length_eq]; simp; omega
    simp only [Engine.take_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with take_bits_spec x b m (by omega) (by omega) as ⟨w, hw1⟩
    have hb : IsBits (wide n) n w.val fun k => I.e k q := by
      rw [hm] at hw1
      exact ⟨hw1.1, fun k hk => (hw1.2 k hk).trans (by rw [h3, ← hI]; exact (c.new v _ hq hk).symm)⟩
    step as ⟨b1, hb1⟩
    step with add_bits_spec R.τ (le_wide n) o4 w.deref (by simpa using hb) as ⟨sh, hsh⟩
    step with plus_spec R.τ (le_wide n) o2 hsh as ⟨rest, hrest⟩
    have line (y : alloc.vec.Vec check.Line) (hy : y.val = lines.val ++ [⟨out.products, rest⟩]) : List.Forall₂ (IsLine R.τ (wide n) n) y.val
        ((pre ++ (sentIn Γ (v.len + 1)).take (j + 1)).map (rowOf R I)) := by
      rw [hy, List.take_add_one, hq, ← List.append_assoc, List.map_append]
      exact List.rel_append h2 (.cons ⟨o1, hrest.mono fun k _ => by simp only [rowOf, Pi.add_apply, hμ, add_assoc]⟩ .nil)
    rcases ho : out.out with _ | wn
    · rw [ho] at o3
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, Engine.holds, bind_tc_ok, if_true]
      step as ⟨y, hy⟩
      step with push_spec h1 hq o3.symm w hb as ⟨z, hz⟩
      exact ⟨_, rfl, hz, line y hy, by rw [hb1, h3, hm]; ring⟩
    · rw [ho] at o3
      have no : ¬ (Rig.circuit Γ).Open q := fun h => by rw [(wireNo_none q).2 h] at o3; cases o3
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨y, hy⟩
      step with set_spec h1 hq wn o3.symm sh (hsh.mono fun k _ => by simp only [Engine.Circuit.mask, if_neg no, hμ]) as ⟨z, hz⟩
      exact ⟨_, rfl, hz, line y hy, by rw [hb1, h3, hm]; ring⟩
  · rintro it it' ⟨k, lines, b⟩ e ⟨h1, h2, -⟩
    simp only [Engine.take_loop0.body, e, bind_tc_ok]
    rw [hw.length_eq] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩

theorem plan_get {P : alloc.vec.Vec Usize} {N k : ℕ} (h : nats P.val = (List.range k).map fun i => Engine.blocks N (i + 1)) :
    P.val.length = k ∧ ∀ i (hi : i < P.val.length), P.val[i].val = Engine.blocks N (i + 1) := by
  have l : P.val.length = k := by simpa [nats] using congrArg List.length h
  exact ⟨l, fun i hi => by simpa [nats] using (List.getElem_of_eq h (i := i) (by simpa [nats] using hi))⟩
theorem Ctx.offset_le (c : Ctx R L p n) : ∀ i ≤ Engine.levels (batch Γ n), offset Γ n i ≤ 14 * i
  | 0, _ => by simp [offset]
  | i + 1, h => by
    have := c.offset_le i (by omega); have := ((c.plan.2.2.2 i (by omega)).1).2
    rw [offset, Finset.sum_range_succ, ← offset, Rig.shown]; omega
theorem offset_mono {i j : ℕ} (h : i ≤ j) : offset Γ n i ≤ offset Γ n j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem Ctx.words_lt (c : Ctx R L p n) : drawnWords Γ n < 2 ^ 30 := by
  have h1 := c.offset_le _ le_rfl; have h2 := c.plan.2.1; have h3 := counts c.parts.row; have h4 := c.most
  have h5 : Γ.row.nE ≤ 21 := (by decide : ∀ r ∈ Coin.rows.take 10, r.nE ≤ 21) _ c.parts.row.2
  have h6 : rowsBelow Γ 26 ≤ 2 ^ 11 := by
    have := List.length_filter_le (fun q => decide ((Rig.circuit Γ).round q < 26)) (maskedPlaces Γ); rw [rowsBelow]; omega
  have h7 : rowsBelow Γ 26 * wide n ≤ 2 ^ 11 * 2 ^ 10 := Nat.mul_le_mul h6 (by unfold wide; omega)
  rw [drawnWords]; omega
theorem last_loop (c : Ctx R L p n) (P : alloc.vec.Vec Usize) (h : nats P.val = (List.range (Engine.levels (batch Γ n))).map fun i =>
    Engine.blocks (batch Γ n) (i + 1)) (a : Usize) (ha : a.val < 2 ^ 30) :
    Engine.take_loop1 ⟨0#usize, P.len⟩ P a ⦃ y => y.val = a.val + 4 * offset Γ n (Engine.levels (batch Γ n)) ⦄ := by
  have big := @usize_big
  obtain ⟨l, g⟩ := plan_get h
  have pl := c.plan
  unfold Engine.take_loop1
  refine index_loop _ (fun k (y : Usize) => y.val = a.val + 4 * offset Γ n k) _ _ _ _ (by simp) (by simp [offset]) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < P.val.length := by simpa using hi
    have := c.offset_le i.val (by omega); have := (pl.2.2.2 i.val (by omega)).1
    simp only [Engine.take_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [← g i.val hi, ← hb] at this
    step as ⟨b1, h1⟩; step as ⟨b2, h2⟩; step as ⟨b3, h3⟩; step as ⟨b4, h4⟩
    refine ⟨_, rfl, ?_⟩
    rw [offset, Finset.sum_range_succ, ← offset, Rig.shown, ← g i.val hi, ← hb]; omega
  · intro it it' y e hy
    simp only [Engine.take_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using hy⟩
theorem shown_loop (hw : Words64) (e : Engine) {f words} (h : IsPlanes R e.drawn f words) (hl : words < 2 ^ 32) (x : Slice U8) (M : Usize)
    (hx : 32 * M.val ≤ x.length) (ha : e.at.val + 4 * M.val ≤ words) (v : alloc.vec.Vec ext.Ext) (hv : v.val = []) :
    Engine.take_loop2 ⟨0#usize, M⟩ e x v ⦃ e' s => e' = e ∧ s.val.map (extVal R.τ) = (List.range M.val).map fun m =>
      R.τ.get (((bytes x.val).drop (32 * m)).take 32) + R.π.point (fun U => R.τ.get (read (f U) (8 * (e.at.val + 4 * m)) 32)) R.K.j ⦄ := by
  have big := @usize_big
  have : x.val.length ≤ Usize.max := x.property
  unfold Engine.take_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec ext.Ext) => s.val.map (extVal R.τ) = (List.range k).map fun m =>
    R.τ.get (((bytes x.val).drop (32 * m)).take 32) + R.π.point (fun U => R.τ.get (read (f U) (8 * (e.at.val + 4 * m)) 32)) R.K.j)
    _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro i it it' s hi he hs
    have sl : s.val.length = i.val := by simpa using congrArg List.length hs
    simp only [Engine.take_loop2.body, he, bind_tc_ok]
    step as ⟨a, h1⟩
    step as ⟨t, h2, h2'⟩
    step with decode_spec R.τ t (by omega) as ⟨y, hy⟩
    step as ⟨b, h3⟩; step as ⟨d, h4⟩
    step with element_spec hw h d (by omega) hl as ⟨z, hz⟩
    step with ext_plus_spec R.τ y z as ⟨u, hu⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', List.map_append, hs, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hu, hy, hz, h2, h4, h3, h1]
    simp [bytes]
  · intro it it' s he hs
    simp only [Engine.take_loop2.body, he, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
theorem differs_loop (τ : Tower) (g : ext.Ext) : Engine.take_loop3 ⟨0#usize, 8#usize⟩ g 0#u32 ⦃ d => (d.val = 0 ↔ extVal τ g = 0) ⦄ := by
  unfold Engine.take_loop3
  refine index_loop _ (fun k (y : ext.Ext × U32) => y.1 = g ∧ (y.2.val = 0 ↔ ∀ c < k, (g.val[c]!).val = 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨_, d⟩ hi e ⟨rfl, hd⟩
    have hi : i.val < 8 := by simpa using hi
    simp only [Engine.take_loop3.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only at hd ⊢
    rw [UScalar.val_or, Nat.or_eq_zero_iff, hd, Nat.forall_lt_succ_right, ha, getElem!_pos _ i.val (by simpa using hi)]
  · rintro it it' ⟨_, d⟩ e ⟨rfl, hd⟩
    simp only [Engine.take_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hd.trans ⟨fun h => ?_, fun h => ?_⟩⟩
    · unfold extVal planes
      exact Finset.sum_eq_zero fun c hc => by
        have := h c (Finset.mem_range.1 hc)
        dsimp only at this ⊢
        rw [this]; simp [plane, bitE]
    · refine planes_inj τ (q := fun _ => 0) (fun c _ => (_ : U32).hBounds.trans_le (by simp)) (fun _ _ => by norm_num) (h.trans ?_)
      simp [planes, plane, bitE]

end Refine.Pingo.Eng
