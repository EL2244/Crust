import Refine.Frazil.Proof.Moved.Sums
import Refine.Frazil.Proof.Moved.Take
/-! # The draw of the masks -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)
variable {σ : Source} {p : Profile}

theorem vec_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (Q : ℕ → T → Prop) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < s.val.length → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      body (it, x) ⦃ r => ∃ v, Q i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length, Q j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ ∀ j < k, Q j x.val[j]!) _ _ _ s (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1⟩
    have hi : i.val < s.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi e h0) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [h0], fun j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j; exact hv
    · exact h1 j (by omega)
  · rintro it it' x e ⟨h0, h1⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, by simpa using h1⟩
theorem residues_spec (s : Slice U64) : keygen.moved.residues s ⦃ r => r.val.length = s.val.length ∧
    ∀ j < s.val.length, (r.val[j]!).val = (s.val[j]!).val % 2 ^ 32 ⦄ := by
  unfold keygen.moved.residues keygen.moved.residues_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  have l : v.val.length = s.val.length := by simp [hv]
  rw [← l]
  refine vec_loop _ (fun j (x : U32) => x.val = (s.val[j]!).val % 2 ^ 32) v ?_ ?_
  · intro i it it' x hi e lx
    simp only [keygen.moved.residues_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec s i (by omega)) fun a ha => ?_
    step as ⟨b, back, hb, hback⟩
    exact ⟨UScalar.cast .U32 a, by rw [UScalar.cast_val_eq, ha]; rfl, by rw [hback]⟩
  · intro it it' x e
    simp [keygen.moved.residues_loop.body, e]
theorem planes_spec (s : Slice U32) : keygen.moved.planes s ⦃ r => r.val.length = s.val.length ∧
    ∀ j < s.val.length, (r.val[j]!).val = (s.val[j]!).val ⦄ := by
  unfold keygen.moved.planes keygen.moved.planes_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  have l : v.val.length = s.val.length := by simp [hv]
  rw [← l]
  refine vec_loop _ (fun j (x : U64) => x.val = (s.val[j]!).val) v ?_ ?_
  · intro i it it' x hi e lx
    simp only [keygen.moved.planes_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec s i (by omega)) fun a ha => ?_
    step as ⟨b, back, hb, hback⟩
    exact ⟨UScalar.cast .U64 a, by rw [← ha]; scalar_tac, by rw [hback]⟩
  · intro it it' x e
    simp [keygen.moved.planes_loop.body, e]
/-- A loop that appends one vector at each turn. -/
theorem push_loop {T : Type} {g : ℕ → List ℕ} (abs : T → List ℕ) (n : Usize) (hn : n.val < 2 ^ 20)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length < 2 ^ 20 →
      body (it, x) ⦃ r => ∃ y x', abs y = g i.val ∧ x'.val = x.val ++ [y] ∧ r = .cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => r.val.map abs = (List.range n.val).map g ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec T) => x.val.map abs = (List.range k).map g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have lx : x.val.length = i.val := by simpa using congrArg List.length h
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨y, x', hy, hx, rfl⟩
    exact ⟨_, rfl, by rw [hx, List.map_append, h, List.range_succ, List.map_append]; simp [hy]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ hr => ⟨x, hr, h⟩
theorem part_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (a n : Usize) (h : a.val + n.val ≤ v.val.length) {β} (f : Slice T → Result β) (post : β → Prop)
    (hf : ∀ s : Slice T, s.val.length = n.val → (∀ j < n.val, s.val[j]! = v.val[a.val + j]!) → f s ⦃ post ⦄) (s1 : Slice T) (h1 : s1.val = v.val.drop a.val) :
    (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s1 ⟨n⟩ >>= f) ⦃ post ⦄ := by
  have l : s1.val.length = v.val.length - a.val := by simp [h1]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ s1 (by simp only [Slice.length]; omega)) fun s ⟨e, l'⟩ => ?_
  exact hf s l' fun j hj => by rw [e, List.getElem!_slice _ _ _ _ ⟨by show n.val ≤ _; omega, by show _ < n.val; omega⟩, h1, List.getElem!_drop, Nat.zero_add]
theorem from_spec {T : Type} (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s => s.val = v.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ v.slice h) fun _ h => h.1

theorem total_large (i : ℕ) : ((total σ p 0 i σ.keys.sets.val.length + 2 ^ 25 * total σ p 1 i σ.keys.sets.val.length : ℕ) : Fp) =
    σ.overM P 0 (σ.moving i) := by
  unfold Source.overM Source.form
  rw [giving_zero, total, total, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, ← mul_add, weight, if_pos rfl, weight, if_neg (by omega), if_pos rfl, Nat.mod_add_div, Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl
theorem total_long {s : ℕ} (hs : s ≤ movedLanes p) (i : ℕ) : (total σ p (2 + s) i σ.keys.sets.val.length : Fq) = σ.overQ s (σ.moving i) := by
  unfold Source.overQ Source.form
  rw [giving_zero, total, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weight, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl
theorem long_spec (G : Good σ p) {s : keygen.moved.Sums} (h : Summed σ p σ.keys.sets.val.length 0 s) (n : Usize) (hn : n.val = 1 + movedLanes p) :
    keygen.moved.draw_loop1 ⟨0#usize, n⟩ s.wide (alloc.vec.Vec.new _) ⦃ r =>
      r.val.map (nats ·.val) = (List.range (1 + movedLanes p)).map fun s => residues (reach s) fun i => σ.overQ s (σ.moving i) ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := G.lanes_le
  have := usize_big
  have l := h.sizes.1
  unfold keygen.moved.draw_loop1
  rw [← hn]
  refine push_loop (fun x : alloc.vec.Vec U32 => nats x.val) n (by omega) _ ?_ ?_
  · intro i it it' x hi e lx
    simp only [keygen.moved.draw_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [BOTH_val] at hb
    refine spec_bind (from_spec _ b (by omega)) fun s1 h1 => ?_
    have fin : ∀ c : Usize, c.val = reach i.val → (do
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) s1 ⟨c⟩
        let v2 ← keygen.moved.residues s2
        let v3 ← alloc.vec.Vec.push x v2
        ok (ControlFlow.cont (it', v3) : ControlFlow (Span × _) (alloc.vec.Vec (alloc.vec.Vec U32)))) ⦃ r => ∃ y x',
          nats y.val = residues (reach i.val) (fun j => σ.overQ i.val (σ.moving j)) ∧ x'.val = x.val ++ [y] ∧ r = .cont (it', x') ⦄ := fun c hc => by
      have hr : reach i.val ≤ 2816 ∧ ∀ j < reach i.val, 2 + i.val < if j < 1280 then 3 + movedLanes p else 3 := by
        unfold reach; split <;> refine ⟨by omega, fun j hj => by split <;> omega⟩
      refine part_spec s.wide.val b c (by omega) _ _ (fun t lt pt => ?_) s1 h1
      refine spec_bind (residues_spec t) fun y ⟨ly, py⟩ => ?_
      step as ⟨z, hz⟩
      refine ⟨y, z, residues_iff.2 ⟨by rw [nats_length]; omega, fun j hj => ?_⟩, hz, rfl⟩
      obtain ⟨b1, b2⟩ := h.long (2 + i.val) (by omega) j (by omega) (hr.2 j hj)
      have : q = 8380417 := rfl
      rw [Gr.nats_at, py j (by omega), pt j (by omega), show b.val + j = 2816 * (2 + i.val) + j by omega, ← total_long (p := p) (by omega), ← b2,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    split
    · exact fin _ (by rw [BOTH_val, reach, if_pos (by scalar_tac)])
    · refine spec_bind (places_spec 0#usize (by simp)) fun c hc => fin c (by rw [hc, reach, if_neg (by scalar_tac)]; rfl)
  · intro it it' x e
    simp [keygen.moved.draw_loop1.body, e]
theorem ring_spec (G : Good σ p) {s : keygen.moved.Sums} (h : Summed σ p σ.keys.sets.val.length 0 s) (m : Usize) (hm : m.val = σ.deg) :
    keygen.moved.draw_loop2 ⟨0#usize, p.slots⟩ m s.narrow (alloc.vec.Vec.new _) ⦃ r =>
      r.val.map (nats ·.val) = (List.range p.slots.val).map fun s => planes 2816 fun i => σ.overG 32 s (σ.moving i) ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := G.listed.sizes
  have := usize_big
  have hd := G.degree.bounds
  have l := h.sizes.2.1
  unfold keygen.moved.draw_loop2
  refine push_loop (fun x : alloc.vec.Vec U64 => nats x.val) p.slots (by omega) _ ?_ ?_
  · intro i it it' x hi e lx
    have hs : σ.deg * (i.val + 1) ≤ σ.deg * p.slots.val := Nat.mul_le_mul_left _ hi
    have hb : σ.deg * p.slots.val ≤ 8 * 9 := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_succ] at hs
    simp only [keygen.moved.draw_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    rw [BOTH_val, hm] at ha
    have e1 : a.val * i.val = 2816 * (σ.deg * i.val) := by rw [ha]; ring
    refine spec_bind (Usize.mul_spec (x := a) (y := i) (by omega)) fun b hb' => ?_
    refine spec_bind (from_spec _ b (by omega)) fun s1 h1 => ?_
    step as ⟨c, hc⟩
    rw [BOTH_val, hm] at hc
    refine part_spec s.narrow.val b c (by omega) _ _ (fun t lt pt => ?_) s1 h1
    refine spec_bind (planes_spec t) fun y ⟨ly, py⟩ => ?_
    step as ⟨z, hz⟩
    refine ⟨y, z, planes_iff.2 ⟨by rw [nats_length]; omega, fun d hd' j hj => ?_⟩, hz, rfl⟩
    rw [Gr.nats_at, py _ (by omega), pt _ (by omega), show b.val + (2816 * d + j) = 2816 * (σ.deg * i.val + d) + j by omega,
      h.ring _ (by omega) j hj, overG_along G hi j le_rfl, coords_along G.degree (by norm_num) _ hd']
    rfl
  · intro it it' x e
    simp [keygen.moved.draw_loop2.body, e]

variable [X : Ext]
theorem pass_spec (R : Real X σ.aes) (G : Good σ p) {o} (ho : IsOver σ p o) (count n : Usize) (hc : count.val = σ.keys.sets.val.length)
    (hn : n.val = (count.val + 7) / 8) (x) (hx : Opens x σ.keys σ.title) (s : keygen.moved.Sums) (hr : Room σ p s) (hs : Summed σ p 0 0 s) :
    keygen.moved.draw_loop0 ⟨0#usize, n⟩ x o.p o.q o.ring o.m count s ⦃ Summed σ p σ.keys.sets.val.length 0 ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := usize_big
  have := (Sources.sets_facts G.fit).1
  unfold keygen.moved.draw_loop0
  refine index_loop _ (fun f (r : seed_engine.pieces.Pieces × keygen.moved.Sums) => Opens r.1 σ.keys σ.title ∧ Room σ p r.2 ∧
    ∃ k ≤ 8 * f % 4096, (count.val ≤ 8 * f → k = 0) ∧ Summed σ p (min (8 * f) count.val) k r.2) _ _ _ _ (by simp)
    ⟨hx, hr, 0, by simp, by simp, by simpa using hs⟩ ?_ ?_
  · rintro f it it' ⟨y, t⟩ hf e ⟨h1, h2, k, k1, -, h3⟩
    dsimp only at h1 h2 h3
    simp only [keygen.moved.draw_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [side_val] at ha
    refine spec_bind (read_spec R G ho t h2 y h1 a (by omega)) fun ⟨t1, y1⟩ ⟨g1, g2, g3, g4, g5, g6⟩ => ?_
    have s1 : Summed σ p a.val k t1 := by
      rw [show min (8 * f.val) count.val = a.val by omega] at h3
      exact ⟨by rw [g3, g4, g5]; exact h3.sizes, by rw [g3, g5]; exact h3.large, by rw [g3]; exact h3.long, by rw [g4]; exact h3.ring⟩
    refine spec_bind (summed_add G t1 g2 s1 (by omega) (min_le_right ..) g6) fun t2 ⟨r2, s2⟩ => ?_
    rw [show a.val + min (σ.keys.sets.val.length - a.val) 8 = min (8 * (f.val + 1)) count.val by omega] at s2
    have fold : keygen.moved.Sums.fold t2 ⦃ t3 => Room σ p t3 ∧ ∃ k ≤ 8 * (f.val + 1) % 4096, (count.val ≤ 8 * (f.val + 1) → k = 0) ∧
        Summed σ p (min (8 * (f.val + 1)) count.val) k t3 ⦄ := spec_mono (fold_spec t2 s2) fun t3 ⟨e1, e2, e3, s3⟩ =>
      ⟨⟨e1 ▸ r2.words, e2 ▸ r2.x, e3 ▸ r2.w⟩, 0, Nat.zero_le _, fun _ => rfl, s3⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    rw [side_val] at hc'
    have span : keygen.moved.SPAN ⦃ r => r.val = 4096 ⦄ := by
      have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
      unfold keygen.moved.SPAN keygen.moved.MOST
      step as ⟨r, hr⟩
      rw [hr, Nat.mod_eq_of_lt]; · rfl
      have := usize_big; scalar_tac
    refine spec_bind span fun d hd => ?_
    step as ⟨m, hm⟩
    split
    · exact spec_bind fold fun t3 h => (spec_ok _).2 ⟨_, rfl, g1, h⟩
    · step as ⟨b', hb'⟩
      step as ⟨c', hc''⟩
      rw [side_val] at hc''
      split
      · exact spec_bind fold fun t3 h => (spec_ok _).2 ⟨_, rfl, g1, h⟩
      · have : ¬ c.val % 4096 = 0 := by simp_all
        exact (spec_ok _).2 ⟨_, rfl, g1, r2, k + 8, by omega, fun h => by scalar_tac, s2⟩
  · rintro it it' ⟨y, t⟩ e ⟨-, -, k, -, k2, h3⟩
    simp only [keygen.moved.draw_loop0.body, e, bind_tc_ok]
    obtain rfl := k2 (by omega)
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show min (8 * n.val) count.val = σ.keys.sets.val.length by omega] at h3⟩
omit X in
theorem zero_at {ty : UScalarTy} {z : UScalar ty} (hz : z.val = 0) (n i : ℕ) : ((List.replicate n z)[i]!).val = 0 := Residue.replicate_zero hz n i
theorem draw_spec (R : Real X σ.aes) (G : Good σ p) (rid : Array U8 64#usize) (ht : σ.title = digest "frazil/move" (bytes rid.val)) :
    keygen.moved.draw p σ.keys rid ⦃ x => σ.Covers x ∧ σ.Masked p x ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have H := Sources.hands R.words _ _ R.cipher _ G.fit
  have := G.lanes_le
  have := G.listed.sizes
  have hd := G.degree.bounds
  have := usize_big
  have hb : σ.deg * p.slots.val ≤ 8 * 9 := Nat.mul_le_mul (by omega) (by omega)
  unfold keygen.moved.draw
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
  refine spec_bind (digest_spec "frazil/move" _ (by unfold Label; decide)) fun a ha => ?_
  have ha : bytes a.val = σ.title := by rw [ha, ht]; simp [joined, parts]
  refine spec_bind (H.1 a) fun x hx => ?_
  rw [ha] at hx
  refine spec_bind (new_spec G) fun o ho => ?_
  have lq := ho.long.1
  have hm := ho.m
  step as ⟨wide, hwide⟩
  rw [vec_len_val] at hwide
  refine spec_bind (Usize.mul_spec (x := o.m) (y := p.slots) (by rw [hm]; omega)) fun narrow hnarrow => ?_
  rw [hm] at hnarrow
  refine spec_bind (H.2 x _ hx).1 fun u hu => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (clone_array core.clone.CloneU32 fun _ => rfl) _)) fun v1 ⟨hv1, _⟩ => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array core.clone.CloneU32 (fun _ => rfl) _)) fun v2 ⟨hv2, _⟩ => ?_
  step as ⟨i4, h4⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v3 ⟨hv3, _⟩ => ?_
  step as ⟨i5, h5⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v4 ⟨hv4, _⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v5 ⟨hv5, _⟩ => ?_
  step as ⟨i6, h6⟩
  rw [BOTH_val] at h1 h2 h4 h5 hv5
  rw [tile_val] at h2
  rw [side_val] at h6
  refine spec_bind (pass_spec R G ho u.len i6 (by simp [hu]) (by omega) x hx _
    ⟨by rw [hv, List.length_replicate, h1], by rw [hv1, List.length_replicate, h2], by simp [hv2, columns]; omega⟩
    ⟨⟨by simp [hv3]; omega, by simp [hv4]; omega, by rw [hv5, List.length_replicate]⟩, fun i _ => ?_, fun v _ i _ _ => ?_, fun v _ i _ => ?_⟩) fun s hs => ?_
  · simp only [hv3, hv5, resP, zero_at (z := 0#u64) rfl, total]; simp [Large.P_pos]
  · simp only [hv3, zero_at (z := 0#u64) rfl, total]; simp
  · simp only [hv4, zero_at (z := 0#u32) rfl, total]; simp
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (long_spec G hs _ (by rw [vec_len_val, lq])) fun long hlong => ?_
  refine spec_bind (ring_spec G hs _ hm) fun ring hring => ?_
  refine (spec_ok _).2 ⟨residues_iff.2 ⟨by rw [nats_length, hs.sizes.2.2], fun i hi => ?_⟩, hlong, hring⟩
  obtain ⟨b1, b2, b3, b4⟩ := hs.large i hi
  rw [total_large, show (s.wide.val.val[i]!).val = 0 by omega, show (s.wide.val.val[2816 + i]!).val = 0 by omega] at b4
  rw [Gr.nats_at, ← b4, Nat.mul_zero, Nat.add_zero, Nat.cast_zero, add_zero, resP, ZMod.val_natCast, Nat.mod_eq_of_lt b1]

end Refine.Frazil.Moved
