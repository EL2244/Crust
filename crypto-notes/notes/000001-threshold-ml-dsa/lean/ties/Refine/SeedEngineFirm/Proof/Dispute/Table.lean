import Refine.SeedEngineFirm.Proof.Dispute.Reach
/-! # The table of factors of X and Y -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {N : List (List R)} {near : Slice (alloc.vec.Vec T)}
theorem near_at (h : List.Forall₂ (C.Are ·.val) near.val N) (i : Usize) (hi : i.val < N.length) :
    Slice.index_usize near i ⦃ r => C.Are r.val N[i.val]! ⦄ := by
  have l := h.length_eq
  refine spec_mono (Slice.index_usize_spec near i (show _ < near.val.length by omega)) fun r e => ?_
  rw [e, getElem!_pos N _ hi]
  exact (List.forall₂_iff_get.1 h).2 _ _ hi
theorem ceil_spec (a n : Usize) (h : 0 < n.val) : core.num.Usize.div_ceil a n ⦃ r => r.val = upto a.val n.val ⦄ :=
  core.num.Usize.div_ceil_spec a n h
theorem leftOf_succ {k : ℕ} (hk : k < N.length) (n : ℕ) : leftOf (N.take (k + 1)) n = upto (leftOf (N.take k) n) N[k]!.length := by
  rw [List.take_succ_eq_append_getElem hk, leftOf, List.foldl_append, getElem!_pos N k hk]; rfl
theorem leftOf_le (h : ∀ w ∈ N, 0 < w.length) (n : ℕ) : leftOf N n ≤ n := by
  induction N generalizing n with
  | nil => exact le_rfl
  | cons w N ih => exact (ih (fun u hu => h u (by simp [hu])) _).trans (upto_le _ (h w (by simp)))
theorem leftOf_pos (h : ∀ w ∈ N, 0 < w.length) {n : ℕ} (hn : 0 < n) : 0 < leftOf N n := by
  induction N generalizing n with
  | nil => exact hn
  | cons w N ih => exact ih (fun u hu => h u (by simp [hu])) (upto_pos hn (h w (by simp)))
variable (W : Words64) (L : Laws C P I)
include W L
theorem wider_spec (n : Usize) {a c : Slice T} {w g} (ha : C.Are a.val w) (h0 : 0 < w.length) (hn : n.val < 2 ^ 56)
    (hc : C.Are c.val ((List.range (upto n.val w.length)).map g)) : folds.wider I n a c ⦃ r =>
      C.Are r.val ((List.range n.val).map fun i => w.getD (i / upto n.val w.length) 0 * g (i % upto n.val w.length)) ⦄ := by
  have la : a.val.length = w.length := Are.length ha
  have lc : c.val.length = upto n.val w.length := by simpa using Are.length hc
  unfold folds.wider folds.wider_loop
  refine spec_bind (ceil_spec n _ (by simpa [la])) fun s es => ?_
  have es : s.val = upto n.val w.length := by simpa [la] using es
  refine spec_mono (Proof.list_loop _ C.el _ C.good _ _ rfl ?_ ?_) fun r e => ⟨e.2, e.1⟩
  · intro i it it' x hi e lx
    have s0 : 0 < s.val := es ▸ upto_pos (by omega) h0
    have := le_mul_upto n.val h0
    simp only [folds.wider_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec _ (by omega)) fun j ej => spec_bind (slice_is ha j ?_) fun t ht => spec_bind (Usize.rem_spec _ (by omega)) fun k ek => ?_
    · rw [ej, la, Nat.div_lt_iff_lt_mul s0, es]; omega
    have hk : k.val < upto n.val w.length := by rw [ek, ← es]; exact Nat.mod_lt _ s0
    refine spec_bind (slice_is hc k (by omega)) fun t1 h1 => spec_bind (L.whole.times' ht h1) fun t2 h2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := umax W; omega)) fun x' ex => (spec_ok _).2 ⟨_, t2, rfl, ex, ?_, h2.1⟩
    rw [h2.2, getD_range_map, if_pos hk, ej, ek, es]
  · intro it it' x e
    simp [folds.wider_loop.body, e]
theorem back_spec (h : List.Forall₂ (C.Are ·.val) near.val N) (h0 : ∀ w ∈ N, 0 < w.length) (hN : N.length ≤ 64) (n : Usize) (hn : n.val < 2 ^ 56)
    (he : leftOf N n.val = 1) : folds.back I n near ⦃ r => C.Are r.val ((List.range n.val).map (backAt N n.val)) ⦄ := by
  have l := h.length_eq
  have um := umax W
  have pos : ∀ k < N.length, 0 < N[k]!.length := fun k hk => h0 _ (by rw [getElem!_pos N k hk]; exact List.getElem_mem hk)
  unfold folds.back folds.back_loop0 folds.back_loop1
  refine spec_bind L.one fun t ht => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k x => nats x.1.val = (List.range k).map (fun j => leftOf (N.take j) n.val) ∧ x.2.val = leftOf (N.take k) n.val)
    (fun x => nats x.val = (List.range N.length).map fun j => leftOf (N.take j) n.val) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun sizes hs => ?_
  · rintro k it it' ⟨x, a⟩ hk e ⟨h1, h2⟩
    have hk : k.val < N.length := by simpa [l] using hk
    have : x.val.length = k.val := by simpa using congrArg List.length h1
    simp only [folds.back_loop0.body, e, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => spec_bind (near_at h k hk) fun w hw => ?_
    have lw : w.len.val = N[k.val]!.length := by simpa using Are.length hw
    refine spec_bind (ceil_spec _ _ (lw ▸ pos _ hk)) fun a' ea => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ea, lw, leftOf_succ hk, ← h2]⟩
    rw [ex, nats_append, h1, List.range_succ, List.map_append]
    exact congrArg _ (congrArg (· :: []) h2)
  · rintro it it' ⟨x, a⟩ e ⟨h1, _⟩
    simp only [folds.back_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using h1⟩
  refine index_loop _ (fun k x => C.Are x.val ((List.range (leftOf (N.take (N.length - k)) n.val)).map
    (backAt (N.drop (N.length - k)) (leftOf (N.take (N.length - k)) n.val)))) _ _ _ _ (by simp) ?_ ?_ ?_
  · simpa [he, backAt, alloc.slice.Slice.into_vec, Array.make] using show C.Are ([] ++ [t]) ([] ++ [1]) from Are.push are_nil ht
  · intro k it it' x hk e hx
    have hk : k.val < N.length := by simpa [l] using hk
    simp only [folds.back_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i ⟨ei, _⟩ => spec_bind (Usize.sub_spec (by simp at ei; omega)) fun j ⟨ej, _⟩ => ?_
    have e1 : N.length - k.val = j.val + 1 := by simp at ei; omega
    have hj : j.val < N.length := by omega
    refine spec_bind (nats_at hs j (by simpa using hj)) fun m em => spec_bind (near_at h j hj) fun w hw => ?_
    simp only [List.getElem_map, List.getElem_range] at em
    rw [e1, leftOf_succ hj, ← em] at hx
    have := leftOf_le (fun w hw => h0 w (List.mem_of_mem_take hw)) (N := N.take j.val) n.val
    refine spec_bind (wider_spec W L m (a := w.deref) (c := x.deref) (by rwa [deref_val]) (pos _ hj) (by omega) (by rwa [deref_val])) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show N.length - (k.val + 1) = j.val by omega, ← em, List.drop_eq_getElem_cons hj, ← getElem!_pos N _ hj]
    exact hr
  · intro it it' x e hx
    simp only [folds.back_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l, leftOf] using hx⟩
theorem through_spec (h : List.Forall₂ (C.Are ·.val) near.val N) (h0 : ∀ w ∈ N, 0 < w.length) {n e : ℕ} (he : e ≤ N.length) {sizes : Slice Usize}
    (hs : nats sizes.val = (List.range e).map fun l => leftOf (N.take (l + 1)) n) (j : Usize) (hj : j.val < n) : folds.through I near sizes j ⦃ t a =>
      C.Is t (throughAt N n e j.val).1 ∧ a.val = (throughAt N n e j.val).2 ∧ a.val < leftOf (N.take e) n ⦄ := by
  have ls : sizes.val.length = e := by simpa using congrArg List.length hs
  unfold folds.through folds.through_loop
  refine spec_bind L.one fun t ht => index_loop _ (fun k x => C.Is x.2 (throughAt N n k j.val).1 ∧ x.1.val = (throughAt N n k j.val).2 ∧
    x.1.val < leftOf (N.take k) n) _ _ _ _ (by simp) ⟨ht, rfl, hj⟩ ?_ ?_
  · rintro k it it' ⟨a, c⟩ hk e' ⟨h1, h2, h3⟩
    have hk : k.val < e := by simpa [ls] using hk
    obtain ⟨s, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec sizes k (show _ < sizes.val.length by omega))
    have es : s.val = leftOf (N.take (k.val + 1)) n := by simpa [nats, ← e2, hk, ls] using congrArg (·[k.val]?) hs
    have b0 : 0 < N[k.val]!.length := h0 _ (by rw [getElem!_pos N _ (by omega)]; exact List.getElem_mem _)
    have s0 : 0 < s.val := es ▸ leftOf_pos (fun w hw => h0 w (List.mem_of_mem_take hw)) (by omega)
    have := le_mul_upto (leftOf (N.take k.val) n) b0
    rw [← leftOf_succ (by omega), ← es] at this
    simp only [folds.through_loop.body, e', bind_tc_ok, uncurry_apply_pair, e1, alloc.vec.Vec.index_slice_index]
    refine spec_bind (near_at h k (by omega)) fun w hw => spec_bind (Usize.div_spec _ (by omega)) fun i ei => ?_
    refine spec_bind (vec_is hw i (by rw [Are.length hw, ei, Nat.div_lt_iff_lt_mul s0]; exact h3.trans_le this)) fun x hx => ?_
    refine spec_bind (L.whole.times' h1 hx) fun c' hc => spec_bind (Usize.rem_spec _ (by omega)) fun a' ea => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at h2
    simp only [throughAt, List.range_succ, List.foldl_concat] at h2 hc ⊢
    rw [← h2, ← es, ← ei, ← ea]
    exact ⟨hc, rfl, ea ▸ Nat.mod_lt _ s0⟩
  · rintro it it' ⟨a, c⟩ e' hx
    simp only [folds.through_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using hx⟩
variable {G n : ℕ} {shape : folds.Shape} (h : List.Forall₂ (C.Are ·.val) near.val (nears C v)) (S : Staged C v G n shape.early.val shape.size.val shape.kept.val)
include h S
omit W in
theorem scale_of_spec (e : Usize) (he : e.val < G) :
    folds.scale_of I near shape e ⦃ r => C.Is r (scaleAt (nears C v) shape.early.val shape.size.val shape.kept.val e.val) ⦄ := by
  obtain ⟨s0, k0, g8, cases⟩ := S.cases (by omega)
  have e0 : 0 < shape.early.val := by rcases cases with k | k <;> omega
  have := S.some.1
  unfold folds.scale_of scaleAt
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (near_at h 0#usize (by simp [nears]; omega)) fun w hw => spec_bind (Usize.div_spec _ (by omega)) fun i ei => ?_
  have hw : C.Are w.val (nears C v)[0]! := hw
  refine spec_bind (vec_is hw i (by rw [Are.length hw, (S.one e0).1, nearAt_length, S.some.2 0 e0, ei, Nat.div_lt_iff_lt_mul s0]; omega)) fun t ht => ?_
  rw [ei] at ht
  rcases cases with ⟨c, -⟩ | ⟨c, -, -, s8⟩
  · rw [if_neg (by scalar_tac), if_neg (by omega), mul_one]
    exact (spec_ok _).2 ht
  rw [if_pos (by scalar_tac), if_pos c]
  refine spec_bind (near_at h 1#usize (by simp [nears]; omega)) fun w1 h1 => spec_bind (Usize.rem_spec _ (by omega)) fun j ej => ?_
  have h1 : C.Are w1.val (nears C v)[1]! := h1
  have := Nat.mod_lt e.val s0
  refine spec_bind (Usize.div_spec _ (by omega)) fun k ek => spec_bind (vec_is h1 k ?_) fun t1 h2 => by rw [ek, ej] at h2; exact L.whole.times' ht h2
  rw [Are.length h1, (show Staged C v G n 2 _ _ from c ▸ S).two.1, nearAt_length, S.some.2 1 (by omega), ek, Nat.div_lt_iff_lt_mul k0]; omega
/-- The factors of one folded group, and of the whole entries. -/
def tableOf (C : Dead R T) (v : View R) (G n early kept : ℕ) (left : Bool) : List R :=
  (List.range (C.pack * kept)).map (fun i => jointAt C v n early kept i * if left then C.basis ^ (i % C.pack) else 1) ++
    (List.range n).map fun j => reach C v (C.pack * G) n (C.pack * G + j)
theorem table_spec (hl : v.t.levels.val.length ≤ 64) (single : Usize) (e : single.val = n) (hn : n < 2 ^ 40) (hk : shape.kept.val < cap) (left : Bool) :
    folds.table I near shape single left ⦃ r => C.Are r.val (tableOf C v G n shape.early.val shape.kept.val left) ⦄ := by
  subst e
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := L.pack
  have um := umax W
  have := cap_eq
  have lN : (nears C v).length = v.t.levels.val.length := by simp [nears]
  have h0 : ∀ w ∈ nears C v, 0 < w.length := fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    have := S.blocks l (List.mem_range.1 hl)
    rw [nearAt_length]; omega
  have el := S.some.1
  have big : C.pack * shape.kept.val ≤ 256 * cap := Nat.mul_le_mul p8 hk.le
  obtain ⟨m, em, em'⟩ := spec_imp_exists (mul_ok W pk shape.kept (by rw [epk]; omega))
  rw [epk] at em'
  unfold folds.table folds.table_loop0 folds.table_loop1 folds.table_loop2 tableOf
  simp only [hpk, bind_tc_ok, em]
  refine spec_bind (index_loop _ (fun k x => nats x.1.val = (List.range k).map (fun j => leftOf ((nears C v).take (j + 1)) single.val) ∧
    x.2.val = leftOf ((nears C v).take k) single.val) (fun x => nats x.1.val = (List.range shape.early.val).map (fun j => leftOf ((nears C v).take (j + 1)) single.val) ∧
    x.2.val = leftOf ((nears C v).take shape.early.val) single.val) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨x, a⟩ hk e ⟨h1, h2⟩
    have : x.val.length = k.val := by simpa using congrArg List.length h1
    simp only [folds.table_loop0.body, e, bind_tc_ok]
    refine spec_bind (near_at h k (by omega)) fun w hw => ?_
    have lw : w.len.val = (nears C v)[k.val]!.length := by simpa using Are.length hw
    refine spec_bind (ceil_spec _ _ (lw ▸ h0 _ (by rw [getElem!_pos (nears C v) _ (by omega)]; exact List.getElem_mem _))) fun a' ea => ?_
    rw [lw, show a.val = _ from h2, ← leftOf_succ (by omega)] at ea
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, ?_, ea⟩
    rw [ex, nats_append, h1, List.range_succ, List.map_append]
    exact congrArg _ (congrArg (· :: []) ea)
  · rintro it it' ⟨x, a⟩ e hx
    simp only [folds.table_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rintro ⟨sizes, rest⟩ ⟨hs, hr⟩
  dsimp only at hs hr
  have := leftOf_le (fun w hw => h0 w (List.mem_of_mem_take hw)) (N := (nears C v).take shape.early.val) single.val
  simp only [uncurry_apply_pair]
  refine spec_bind (add_ok W m rest (by omega)) fun all ea => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨shape.early⟩ near (by have := h.length_eq; simp; omega)) fun s ⟨es, _⟩ => ?_
  rw [em', hr] at ea
  refine spec_bind (back_spec W L (N := (nears C v).drop shape.early.val) (es ▸ List.forall₂_drop _ h) (fun w hw => h0 w (List.mem_of_mem_drop hw))
    (by simp; omega) all (by omega) (ea ▸ S.ends)) fun joint hj => ?_
  have lj : joint.val.length = all.val := by simpa using Are.length hj
  have at' : ∀ i : Usize, i.val < all.val → joint.index_usize i ⦃ t => C.Is t (jointAt C v single.val shape.early.val shape.kept.val i.val) ⦄ := fun i hi =>
    spec_mono (vec_is hj i (by omega)) fun t ht => by rwa [getD_range_map, if_pos hi, ea] at ht
  refine spec_bind (index_loop _ (fun k (x : Bool × alloc.vec.Vec T) => x.1 = left ∧ C.Are x.2.val ((List.range k).map fun i =>
    jointAt C v single.val shape.early.val shape.kept.val i * if left then C.basis ^ (i % C.pack) else 1)) (fun x => C.Are x.val ((List.range m.val).map fun i =>
    jointAt C v single.val shape.early.val shape.kept.val i * if left then C.basis ^ (i % C.pack) else 1)) _ _ _ (by simp) ⟨rfl, are_nil⟩ ?_ ?_) fun o1 h1 => ?_
  · rintro k it it' ⟨_, x⟩ hk e ⟨rfl, hx⟩
    have : x.val.length = k.val := by simpa using Are.length hx
    simp only [folds.table_loop1.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, hpk, List.range_succ, List.map_append]
    split
    · next c =>
      refine spec_bind (at' k (by omega)) fun t ht => spec_bind (Usize.rem_spec _ (by omega)) fun j ej => ?_
      refine spec_bind (L.power j (by rw [ej, epk]; exact Nat.mod_lt _ p0)) fun t1 h1 => spec_bind (L.whole.times' ht h1) fun t2 h2 => ?_
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, c.symm, ex ▸ Are.push (by simp only [c, if_true] at hx; exact hx)
        (by rwa [ej, epk] at h2)⟩
    · next c =>
      refine spec_bind (at' k (by omega)) fun t ht => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => ?_
      exact (spec_ok _).2 ⟨_, rfl, by simpa using c, ex ▸ Are.push (by simp only [c, if_false, Bool.false_eq_true] at hx; exact hx) ⟨ht.1, ht.2.trans (mul_one _).symm⟩⟩
  · rintro it it' ⟨_, x⟩ e ⟨_, hx⟩
    simp only [folds.table_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rw [← em']
  refine index_loop _ (fun k x => C.Are x.val (_ ++ (List.range k).map fun j => reach C v (C.pack * G) single.val (C.pack * G + j))) _ _ _ _ (by simp)
    (by rw [show (0#usize).val = 0 from rfl, List.range_zero, List.map_nil, List.append_nil]; exact h1) ?_ ?_
  · intro k it it' x hk e hx
    have : x.val.length = m.val + k.val := by simpa using Are.length hx
    simp only [folds.table_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, hpk, em]
    refine spec_bind (through_spec W L h h0 (e := shape.early.val) (by omega) (sizes := sizes.deref) (by simpa using hs) k hk) ?_
    rintro ⟨t, a⟩ ⟨t1, t2, t3⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (add_ok W m a (by omega)) fun i ei => spec_bind (at' i (by omega)) fun c hc => spec_bind (L.whole.times' t1 hc) fun c' hc' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ex, List.range_succ, List.map_append, ← List.append_assoc]
    exact Are.push hx (by beta_reduce; rwa [S.whole hk, ← t2, ← em', ← ei])
  · intro it it' x e hx
    simp only [folds.table_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

end Refine.SeedEngineFirm.Dispute
