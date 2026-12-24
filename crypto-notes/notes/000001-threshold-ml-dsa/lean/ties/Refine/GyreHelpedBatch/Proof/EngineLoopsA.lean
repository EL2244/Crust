import Refine.GyreHelpedBatch.Proof.EngineBase
/-! # The short loops of a helper's steps -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem holds_range_get {l : List U32} {τ : ℕ → Fq} {n i : ℕ} (h : Holds l ((List.range n).map τ)) (hi : i < n) : Is l[i]! (τ i) := by
  have := h.get (i := i) (by simpa using hi)
  simpa using this
theorem holds_range_push {l : List U32} {f : ℕ → Fq} {k : ℕ} {a : U32} (h : Holds l ((List.range k).map f)) (ha : Is a (f k)) :
    Holds (l ++ [a]) ((List.range (k + 1)).map f) := by
  rw [List.range_succ, List.map_append]; exact h.push ha
theorem coins_range_push {l} {f : ℕ → Ext Fq} {k : ℕ} {a} (h : Coins l ((List.range k).map f)) (ha : IsCoin a (f k)) :
    Coins (l ++ [a]) ((List.range (k + 1)).map f) := by
  rw [List.range_succ, List.map_append]; exact List.rel_append h (.cons ha .nil)
/-- Block `t` of a list of blocks of one length. -/
theorem flat_block {β γ : Type} {κ : ℕ} (f : β → List γ) (hf : ∀ b, (f b).length = κ) : ∀ (o : List β) (t : ℕ) (ht : t < o.length),
    ((o.flatMap f).drop (κ * t)).take κ = f o[t]
  | [], _, ht => by simp at ht
  | b :: o, 0, _ => by simp [List.flatMap_cons, List.take_left' (hf b)]
  | b :: o, t + 1, ht => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf b)]
    simpa using flat_block f hf o t (by simpa using ht)
theorem flat_length {β γ : Type} {κ : ℕ} (f : β → List γ) (hf : ∀ b, (f b).length = κ) (o : List β) :
    (o.flatMap f).length = κ * o.length := by
  induction o with
  | nil => simp
  | cons b o ih => simp only [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]; ring
theorem keep_eq (k : shows.Kind) : shows.Kind.Insts.CoreCmpPartialEqKind.eq k .Keep = ok (decide (k = .Keep)) := by
  cases k <;> simp [shows.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, shows.Kind.read_discriminant]

variable [Wide] {M κ : ℕ} {P : Type} (I : shows.Program P)
/-- The lanes of show `t`, cut from the list of all lanes. -/
theorem lanes_at {o : List (Fin κ → Fq)} (lanes : alloc.vec.Vec U32) (a b : Usize) (t : ℕ) (ht : t < o.length) (ha : a.val = κ * t)
    (hb : b.val = a.val + κ) (hl : Holds lanes.val (o.flatMap ofFn)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) lanes ⟨a, b⟩ ⦃ s => Holds s.val (ofFn (o.getD t 0)) ⦄ := by
  have hn := hl.length
  rw [flat_length _ (fun _ => List.length_ofFn)] at hn
  have : κ * (t + 1) ≤ κ * o.length := Nat.mul_le_mul_left _ ht
  step as ⟨s, h1, h2⟩
  have hs := hl.slice (κ * t) κ
  rw [flat_block _ (fun _ => List.length_ofFn) o t ht] at hs
  rw [h1, List.slice, hb, Nat.add_sub_cancel_left, ha, List.getD_eq_getElem _ _ ht]
  exact hs
theorem first_loop_spec {n : Fin M → ℕ} (geo : pack.Geometry) (m i dr dc : Usize) (v : alloc.vec.Vec Usize) (hm : m.val = M) (hM : M ≤ 128)
    (hv : v.val = []) (h : ∀ (a : Fin M) (a' : Usize), a'.val = a → deal.sent geo a' i dr dc ⦃ r => r.val = n a ⦄) :
    engine.Helper.first_loop ⟨0#usize, m⟩ i geo dr dc v ⦃ r => nats r.val = ofFn n ⦄ := by
  have := Wide.max
  unfold engine.Helper.first_loop
  refine WP.spec_mono (push_loop _ (fun j r => ∀ hj : j < M, r.val = n ⟨j, hj⟩) m v hv ?_ ?_) ?_
  · intro j it it' x hj e hx
    simp only [engine.Helper.first_loop.body, e, bind_tc_ok]
    step with h ⟨j.val, by omega⟩ j rfl as ⟨c, hc⟩
    step as ⟨x', hx'⟩
    exact ⟨c, x', fun _ => hc, hx', rfl⟩
  · intro it it' x e
    simp [engine.Helper.first_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine List.ext_getElem (by simp [nats, h1, hm]) fun j a b => ?_
    have hj : j < M := by simpa using b
    have := h2 j (by omega) hj
    rw [getElem!_pos _ j (by omega)] at this
    simpa [nats] using this
theorem echo_loop_spec {n : Fin M → ℕ} (geo : pack.Geometry) (m i dr dc : Usize) (v : alloc.vec.Vec Usize) (hm : m.val = M) (hM : M ≤ 128)
    (hv : v.val = []) (h : ∀ (a : Fin M) (a' : Usize), a'.val = a → deal.sent geo a' i dr dc ⦃ r => r.val = n a ⦄) :
    engine.Helper.echo_loop ⟨0#usize, m⟩ i geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
      geo.cover geo.extract dr dc v ⦃ r => nats r.val = ofFn n ⦄ := by
  have := Wide.max
  unfold engine.Helper.echo_loop
  refine WP.spec_mono (push_loop _ (fun j r => ∀ hj : j < M, r.val = n ⟨j, hj⟩) m v hv ?_ ?_) ?_
  · intro j it it' x hj e hx
    simp only [engine.Helper.echo_loop.body, e, bind_tc_ok]
    step with h ⟨j.val, by omega⟩ j rfl as ⟨c, hc⟩
    step as ⟨x', hx'⟩
    exact ⟨c, x', fun _ => hc, hx', rfl⟩
  · intro it it' x e
    simp [engine.Helper.echo_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine List.ext_getElem (by simp [nats, h1, hm]) fun j a b => ?_
    have hj : j < M := by simpa using b
    have := h2 j (by omega) hj
    rw [getElem!_pos _ j (by omega)] at this
    simpa [nats] using this
theorem ask_loop0_spec (v : alloc.vec.Vec shows.Show) : engine.Helper.ask_loop0 ⟨0#usize, v.len⟩ v 0#usize ⦃ k => k.val = keptIn v.val ⦄ := by
  unfold engine.Helper.ask_loop0
  refine index_loop _ (fun k (c : Usize) => c.val = keptIn (v.val.take k)) _ _ _ _ (by simp) (by simp [keptIn]) ?_ ?_
  · intro j it it' c hj e hc
    have hj : j.val < v.val.length := by simpa using hj
    have hle : keptIn (v.val.take j.val) ≤ j.val := List.countP_le_length.trans (by simp)
    have hv := v.property
    simp only [engine.Helper.ask_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨s, hs⟩
    simp only [keep_eq, bind_tc_ok]
    have nx : keptIn (v.val.take (j.val + 1)) = keptIn (v.val.take j.val) + if s.kind = .Keep then 1 else 0 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj, hs, keptIn, List.countP_append]
      simp [keptIn, List.countP_cons]
    by_cases k : s.kind = .Keep
    · simp only [k, decide_true, if_true] at nx ⊢
      step as ⟨c', hc'⟩
      exact ⟨c', rfl, by omega⟩
    · simp only [k, decide_false, if_false, Bool.false_eq_true] at nx ⊢
      exact (WP.spec_ok _).2 ⟨c, rfl, by omega⟩
  · intro it it' c e hc
    simp only [engine.Helper.ask_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨c, rfl, by simpa using hc⟩
theorem folded_loop_spec {t : Fq} {ms : List Fq} {o : List (Fin κ → Fq)} (geo : pack.Geometry) (x : engine.Helper P) (n : Usize)
    (lanes out : alloc.vec.Vec U32) (hk : geo.k.val = κ) (hκ : κ ≤ 128) (hv : IsView κ x.view t) (hm : Holds x.h_masks.val ms)
    (hn : n.val = ms.length) (ho : o.length = ms.length) (hs : ms.length ≤ 2 ^ 10) (hl : Holds lanes.val (o.flatMap ofFn))
    (e : out.val = []) : engine.Helper.folded_loop geo ⟨0#usize, n⟩ x lanes out ⦃ x' r => x' = x ∧
      Holds r.val ((List.range ms.length).map fun u => kept (At κ t) (ms.getD u 0) (o.getD u 0)) ⦄ := by
  have := Wide.max
  have hml := hm.length
  unfold engine.Helper.folded_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Holds r.val ((List.range k).map fun u => kept (At κ t) (ms.getD u 0) (o.getD u 0)))
    _ _ _ _ (by simp) (by simp [e, Holds, nats]) ?_ ?_
  · intro j it it' r hj e hr
    have lr : r.val.length = j.val := by simpa using hr.length
    have hb : κ * j.val ≤ 128 * 2 ^ 10 := Nat.mul_le_mul hκ (by omega)
    simp only [engine.Helper.folded_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_get x.h_masks j (by omega) as ⟨a, ha⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with lanes_at lanes i1 i3 j.val (by omega) (by rw [h1, hk]) (by rw [h3, h2, h1, hk]) hl as ⟨s, hs⟩
    step with view_at hv s _ hs as ⟨p, hp⟩
    step with add_is (ha ▸ hm.getD (by omega)) hp as ⟨c, hc⟩
    step as ⟨r', hr'⟩
    exact ⟨r', rfl, hr' ▸ holds_range_push hr hc⟩
  · intro it it' r e hr
    simp only [engine.Helper.folded_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl, hn ▸ hr⟩
theorem fold_coin_loop_spec {l : List Fq} (n : Usize) (v : alloc.vec.Vec U32) (out) (hv : Holds v.val l) (hl : l.length = 16 * n.val)
    (e : out.val = []) : engine.Helper.fold_coin_loop ⟨0#usize, n⟩ v out ⦃ r =>
      Coins r.val ((List.range n.val).map fun p => Ext.read (l.getD · 0) (16 * p)) ⦄ := by
  have hvl := hv.length
  have hvp := v.property
  unfold engine.Helper.fold_coin_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Coins r.val ((List.range k).map fun p => Ext.read (l.getD · 0) (16 * p)))
    _ _ _ _ (by simp) (by simp [e, Coins]) ?_ ?_
  · intro j it it' r hj e hr
    have lr : r.val.length = j.val := by simpa using hr.length
    simp only [engine.Helper.fold_coin_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step with coin_at (l := l) v.deref i1 (by simpa using hv) (by omega) as ⟨c, hc⟩
    step as ⟨r', hr'⟩
    exact ⟨r', rfl, hr' ▸ coins_range_push hr (h1 ▸ hc)⟩
  · intro it it' r e hr
    simp only [engine.Helper.fold_coin_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hr⟩
theorem first_coin_loop_spec {l : List Fq} (s : Slice U32) (out) (hs : Holds s.val l) (e : out.val = []) :
    engine.Helper.first_coin_loop ⟨0#usize, s.len⟩ s out ⦃ r => Coins r.val (l.map Ext.of) ⦄ := by
  have hsl := hs.length
  have hsp := s.property
  unfold engine.Helper.first_coin_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Coins r.val ((List.range k).map fun p => Ext.of (l.getD p 0)))
    _ _ _ _ (by simp) (by simp [e, Coins]) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < s.val.length := by simpa using hj
    have lr : r.val.length = j.val := by simpa using hr.length
    simp only [engine.Helper.first_coin_loop.body, e, bind_tc_ok]
    step with slice_get s j hj as ⟨a, ha⟩
    step with coin_of (ha ▸ hs.getD hj) as ⟨c, hc⟩
    step as ⟨r', hr'⟩
    exact ⟨r', rfl, hr' ▸ coins_range_push hr hc⟩
  · intro it it' r e hr
    simp only [engine.Helper.first_coin_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    have : (List.range s.len.val).map (fun p => Ext.of (l.getD p 0)) = l.map Ext.of :=
      List.ext_getElem (by simp [hsl]) fun i a b => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using b : i < l.length)]
    exact this ▸ hr
theorem last_points_loop1_spec {τ : ℕ → Fq} {n : ℕ} {δ m} (v : alloc.vec.Vec U32) (c s : extension.Ext 16#usize)
    (hv : Holds v.val ((List.range n).map τ)) (hc : IsCoin c δ) (hs : IsCoin s m) :
    engine.Helper.last_points_loop1 ⟨0#usize, v.len⟩ v c s c ⦃ r => IsCoin r (combine m τ n δ) ⦄ := by
  have hvl : v.val.length = n := by simpa using hv.length
  unfold engine.Helper.last_points_loop1
  refine index_loop _ (fun k (r : extension.Ext 16#usize × extension.Ext 16#usize) => IsCoin r.1 (combine m τ k δ) ∧ IsCoin r.2 (δ.pow (k + 1)))
    _ _ _ _ (by simp) ⟨by simpa [combine] using hs, ?one⟩ ?two ?three
  case one =>
    have : δ.pow (0 + 1) = δ := by
      funext k
      simp only [Ext.pow, Ext.mul, Ext.act, Ext.of]
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
      simp
    show IsCoin c (δ.pow (0 + 1))
    rw [this]; exact hc
  · rintro j it it' ⟨a, p⟩ hj e ⟨ha, hp⟩
    have hj : j.val < v.val.length := by simpa using hj
    simp only [engine.Helper.last_points_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_get v j hj as ⟨u, hu⟩
    step with coin_scale hp (hu ▸ holds_range_get hv (by omega)) as ⟨e1, h1⟩
    step with coin_plus ha h1 as ⟨e2, h2⟩
    step with coin_times hp hc as ⟨e3, h3⟩
    refine ⟨(e2, e3), rfl, ?_, h3⟩
    rw [combine, Finset.sum_range_succ, ← add_assoc]
    exact h2
  · rintro it it' ⟨a, p⟩ e ⟨ha, -⟩
    simp only [engine.Helper.last_points_loop1.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa [hvl] using ha⟩
theorem last_opening_loop_spec {ps : List (Polynomial Fq)} (k : Usize) (lanes : alloc.vec.Vec U32) (hk : k.val = κ) (hκ : κ ≤ 128)
    (hp : ps.length = 64) (hl : Holds lanes.val (ps.flatMap fun Q => ofFn (toLanes κ Q))) :
    engine.Helper.last_opening_loop0 ⟨0#usize, k⟩ k lanes true ⦃ b =>
      b = true ↔ ∀ s : Fin κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s ⦄ := by
  have := Wide.max
  have hn := hl.length
  rw [flat_length _ (fun _ => List.length_ofFn), hp] at hn
  have cell (c : ℕ) (s : Fin κ) (hc : c < 64) : Is lanes.val[c * κ + s.val]! ((ps.getD c 0).eval (lanePt s)) := by
    have hb := (hl.slice (κ * c) κ)
    rw [flat_block _ (fun _ => List.length_ofFn) ps c (by omega)] at hb
    have h1 := hb.ofFn_get s
    have : κ * (c + 1) ≤ κ * 64 := Nat.mul_le_mul_left _ hc
    have hs := s.2
    rw [getElem!_pos _ _ (by simp; rw [Nat.mul_succ] at this; omega)] at h1
    rw [getElem!_pos _ _ (by rw [Nat.mul_succ] at this; rw [Nat.mul_comm c]; omega), List.getD_eq_getElem _ _ (by omega)]
    simpa [toLanes, GyreHelped.Engine.evalAt, Nat.mul_comm] using h1
  unfold engine.Helper.last_opening_loop0
  refine WP.spec_mono (all_loop _ (fun s => ∀ h : s < κ, (laneExt ps 0 ⟨s, h⟩).mul (laneExt ps 16 ⟨s, h⟩) = laneExt ps 32 ⟨s, h⟩)
    _ _ _ (by simp) ?_ ?_) ?_
  · intro s it it' x _ hs e
    have hs : s.val < κ := by omega
    simp only [engine.Helper.last_opening_loop0.body, e, bind_tc_ok, Std.lift]
    have row : engine.Helper.last_opening_loop0_loop0 ⟨0#usize, 48#usize⟩ k lanes s (Array.repeat 48#usize 0#u32) ⦃ r =>
        Holds r.val ((List.range 48).map fun c => (ps.getD c 0).eval (lanePt (⟨s.val, hs⟩ : Fin κ))) ⦄ := by
      unfold engine.Helper.last_opening_loop0_loop0
      refine WP.spec_mono (fill_loop _ (fun c w => Is w ((ps.getD c 0).eval (lanePt (⟨s.val, hs⟩ : Fin κ)))) _ _ _ (by simp) (by simp) ?_ ?_) ?_
      · intro c it it' y _ hc e _ _
        have hc : c.val < 48 := hc
        have : κ * (c.val + 1) ≤ κ * 64 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ, Nat.mul_comm κ c.val] at this
        have hb : c.val * κ ≤ 48 * 128 := Nat.mul_le_mul (by omega) hκ
        simp only [engine.Helper.last_opening_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        step with vec_get lanes i2 (by rw [h2, h1, hk]; omega) as ⟨u, hu⟩
        step as ⟨o, ho⟩
        refine ⟨u, ?_, by rw [ho]⟩
        rw [hu, h2, h1, hk]
        exact cell c.val ⟨s.val, hs⟩ (by omega)
      · intro it it' y e
        simp [engine.Helper.last_opening_loop0_loop0.body, e]
      · intro r hr
        refine holds_iff.2 ⟨by simp, fun i hi => ?_⟩
        simpa using hr.1 i (by simp) (by simpa using hi)
    step with row as ⟨r, hr⟩
    have rd (a : ℕ) (ha : a + 16 ≤ 48) : Ext.read (((List.range 48).map fun c => (ps.getD c 0).eval (lanePt (⟨s.val, hs⟩ : Fin κ))).getD · 0) a =
        laneExt ps a ⟨s.val, hs⟩ := by
      funext c
      have := c.2
      simp only [Ext.read, laneExt]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    have hr' : Holds r.to_slice.val _ := (to_slice_val r).symm ▸ hr
    step with coin_at r.to_slice 0#usize hr' (by simp) as ⟨f, hf⟩
    step with coin_at r.to_slice 16#usize hr' (by simp) as ⟨g, hg⟩
    step with coin_at r.to_slice 32#usize hr' (by simp) as ⟨h, hh⟩
    rw [rd _ (by simp)] at hf hg hh
    step with coin_times hf hg as ⟨p, hp'⟩
    have eq : (extension.Ext.Insts.CoreCmpPartialEqExt 16#usize).eq p h = ok (decide (p = h)) := by
      obtain ⟨r, e, h'⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 (Array.to_slice p)
        (Array.to_slice h) fun x y => by simp)
      have : Array.to_slice p = Array.to_slice h ↔ p = h := by
        rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
      have e' : r = decide (p = h) := by rw [Bool.eq_iff_iff, h', this]; simp
      rw [← e', ← e]
      simp [extension.Ext.Insts.CoreCmpPartialEqExt.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
    rw [ne_of_eq _ eq]
    have iff := hp'.eq_iff hh
    by_cases c : p = h
    · simp only [c, decide_true, Bool.not_true, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨_, rfl, ⟨fun h => ⟨h, fun _ => iff.1 c⟩, fun h => h.1⟩⟩
    · simp only [c, decide_false, Bool.not_false, bind_tc_ok, if_true]
      exact (WP.spec_ok _).2 ⟨_, rfl, ⟨fun h => by simp at h, fun h => absurd (iff.2 (h.2 hs)) c⟩⟩
  · intro it it' x e
    simp [engine.Helper.last_opening_loop0.body, e]
  · intro r h
    rw [h]
    exact ⟨fun h s => h.2 s.val (by simp) (by have := s.2; omega) s.2, fun h => ⟨rfl, fun s _ _ hs => h ⟨s, hs⟩⟩⟩
end Refine.GyreHelpedBatch
