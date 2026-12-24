import Refine.GraupelKeygen.Proof.LateForms
import Refine.MoulinUnaided.Proof.Rounds
/-! # src/late.rs: the loops of rounds 26, 28 and 29 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X in
theorem vec_get {T : Type} (v : alloc.vec.Vec T) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e, hx]
omit X in
theorem add_from_spec (x part : Slice U64) (a : Usize) {n m : ℕ} {f g : ℕ → Fp} (hx : Holding x.val (upTo n f))
    (hp : Holding part.val (upTo m g)) (h : a.val + m ≤ n) : late.add_from x a part ⦃ y =>
      Holding y.val (upTo n fun i => f i + if a.val ≤ i ∧ i < a.val + m then g (i - a.val) else 0) ⦄ := by
  have lx := holding_len hx; have lp := holding_len hp
  unfold late.add_from late.add_from_loop
  refine index_loop _ (fun k (y : Slice U64) => Holding y.val (upTo n fun i => f i + if a.val ≤ i ∧ i < a.val + k then g (i - a.val) else 0))
    _ _ _ _ (by simp) (holding_congr hx fun i _ => by rw [if_neg (by simp), add_zero]) ?_ ?_
  · intro i it it' y hi e hy
    have ly := holding_len hy
    have hi' : i.val < m := by simpa [lp] using hi
    unfold late.add_from_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    have h1 := holding_at hy (i := j.val) (by omega)
    have h2 := holding_at hp (i := i.val) (by omega)
    refine spec_bind (fp_add (hu ▸ h1) (hw ▸ h2)) fun r hr => ?_
    step as ⟨j', hj'⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy']
    simp only [Slice.set_val_eq]
    refine holding_set hy _ ?_ fun k _ c => ?_
    · rw [hj', if_pos (by omega), Nat.add_sub_cancel_left]
      rwa [hj, if_neg (by omega), add_zero] at hr
    · congr 1; exact if_congr (by omega) rfl rfl
  · intro it it' y e hy
    unfold late.add_from_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lp] using hy⟩

omit X in
theorem project_loop_spec (x y : alloc.vec.Vec U64) (b : Usize) (hb : b.val = 1024) {z f : ℕ → Fp} (hx : Holding x.val (upTo At.long z))
    (hy : Holding y.val (upTo 1024 f)) : late.Late.project_loop0 ⟨0#usize, b⟩ x y ⦃ r =>
      Holding (alloc.vec.Vec.val r) (upTo 1024 fun k => f k + z (At.m2 + k)) ⦄ := by
  have lx := holding_len hx
  unfold late.Late.project_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Holding y.val (upTo 1024 fun i => f i + if i < k then z (At.m2 + i) else 0))
    _ _ _ _ (by simp) (holding_congr hy fun i _ => by rw [if_neg (by simp), add_zero]) ?_ ?_
  · intro i it it' y hi e hy
    have ly := holding_len hy
    unfold late.Late.project_loop0.body
    simp only [e, plumb]
    step as ⟨u, hu⟩
    step as ⟨r, r1, r2⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    have h1 := holding_at hy (i := i.val) (by omega)
    have h2 := holding_at hx (i := j.val) (by simp only [At.long] at lx; omega)
    refine spec_bind (fp_add (hu ▸ h1) (hw ▸ h2)) fun r hr => ?_
    step as ⟨o, back, ho, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback]
    simp only [alloc.vec.Vec.set_val_eq]
    refine holding_set hy _ ?_ fun k _ c => ?_
    · rw [if_pos (by omega)]
      rwa [if_neg (by omega), add_zero, show j.val = At.m2 + i.val by simp only [At.m2]; omega] at hr
    · congr 1; exact if_congr (by omega) rfl rfl
  · intro it it' y e hy
    unfold late.Late.project_loop0.body
    simp only [e, plumb]
    exact (spec_ok _).2 ⟨_, rfl, holding_congr hy fun i hi => by rw [if_pos (by omega)]⟩
omit X in
theorem project_loops : late.Late.project_loop1 = late.Late.project_loop0 := rfl

omit X in
theorem constant_spec (s : late.Late) (st : Late) (hp : s.channel.place.val = st.ch.place) {a : U64} {x : Fp} (ha : Word a x) :
    late.Late.constant s a ⦃ r => Word r (st.one * x) ⦄ := by
  unfold late.Late.constant Late.one Late.least
  split
  · rename_i h; rw [← hp, h]; simpa using ha
  · rename_i h
    have : st.ch.place ≠ 0 := fun e => h (by scalar_tac)
    simpa [this] using fp_zero

theorem distance_spec (s : late.Late) (st : Late) (hp : s.channel.place.val = st.ch.place) (x : Slice U64) {z : ℕ → Fp}
    (hx : Holding x.val (upTo At.long z)) : late.Late.distance s x ⦃ u => Holding (alloc.vec.Vec.val u) (upTo 128 fun j =>
      z (At.gamma + j) - (rounded j : Fp) * z (At.a + j) - if j = 0 then st.one * 116906 else 0) ⦄ := by
  have lx := holding_len hx
  simp only [At.long] at lx
  have g : draws.places.GAMMA.val = 128 := by simp [draws.places.GAMMA]
  unfold late.Late.distance late.Late.distance_loop
  simp only [plumb]
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U64) => Holding y.val (upTo k fun j => z (At.gamma + j) - (rounded j : Fp) * z (At.a + j)))
    (fun y : alloc.vec.Vec U64 => Holding y.val (upTo 128 fun j => z (At.gamma + j) - (rounded j : Fp) * z (At.a + j)))
    _ _ _ (by simp) rfl ?_ ?_) fun y hy => ?_
  · intro i it it' y hi e hy
    have ly := holding_len hy
    unfold late.Late.distance_loop.body
    simp only [e, plumb]
    step as ⟨r, r1, r2⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step as ⟨r', r1', r2'⟩
    step as ⟨k, hk⟩
    step as ⟨w, hw⟩
    have h1 := holding_at hx (i := j.val) (by omega)
    have h2 := holding_at hx (i := k.val) (by omega)
    refine spec_bind (fp_mul hc (hw ▸ h2)) fun m hm => spec_bind (fp_sub (hu ▸ h1) hm) fun d hd => ?_
    refine spec_bind (secret_push _ y d (by have := usize_big; omega)) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy']
    refine holding_push hy ?_
    rwa [show j.val = At.gamma + i.val by simp only [At.gamma]; omega, show k.val = At.a + i.val by simp only [At.a]; omega] at hd
  · intro it it' y e hy
    unfold late.Late.distance_loop.body
    simp only [e, plumb]
    exact (spec_ok _).2 ⟨_, rfl, g ▸ hy⟩
  have ly := holding_len hy
  step as ⟨u, hu⟩
  step as ⟨c, hc⟩
  have h0 := holding_at hy (i := 0) (by omega)
  refine spec_bind (constant_spec s st hp hc) fun d hd => spec_bind (fp_sub (hu ▸ h0) hd) fun w hw => ?_
  step as ⟨o, back, ho, hback⟩
  rw [hback]
  simp only [alloc.vec.Vec.set_val_eq]
  exact holding_set hy _ (by simpa using hw) fun k _ c => by rw [if_neg (by simpa using c), sub_zero]

omit X in
/-- The totals and the shares after the parts. -/
theorem sum_digits_loop_spec (parts : alloc.vec.Vec (alloc.vec.Vec U64 × alloc.vec.Vec U64)) (t x : alloc.vec.Vec U64) {f g : ℕ → Fp}
    (ht : t.val = []) (hx : Holding x.val (upTo 4364 f)) (hp : Holding (parts.val.flatMap (·.1.val)) (upTo 4364 g))
    (few : (parts.val.flatMap (·.2.val)).length ≤ 248) :
    late.Late.sum_digits_loop ⟨0#usize, parts.len⟩ t x 0#usize parts ⦃ r => r.1.val = parts.val.flatMap (·.2.val) ∧
      Holding (alloc.vec.Vec.val r.2) (upTo 4364 fun d => f d + g d) ⦄ := by
  have lp := holding_len hp
  unfold late.Late.sum_digits_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => y.1.val = (parts.val.take k).flatMap (·.2.val) ∧
      y.2.2.val = ((parts.val.take k).flatMap (·.1.val)).length ∧ Holding y.2.1.val (upTo 4364 fun d => f d + if d < y.2.2.val then g d else 0))
    _ _ _ _ (by simp) ⟨by simpa using ht, by simp, holding_congr hx fun i _ => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro i it it' ⟨t, x, a⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < parts.val.length := by simpa using hi
    have split {α : Type} (F : alloc.vec.Vec U64 × alloc.vec.Vec U64 → List α) : parts.val.flatMap F =
        (parts.val.take i.val).flatMap F ++ F parts.val[i.val] ++ (parts.val.drop (i.val + 1)).flatMap F := by
      conv_lhs => rw [← List.take_append_drop i.val parts.val, List.drop_eq_getElem_cons hi']
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have more {α : Type} (F : alloc.vec.Vec U64 × alloc.vec.Vec U64 → List α) :
        (parts.val.take (i.val + 1)).flatMap F = (parts.val.take i.val).flatMap F ++ F parts.val[i.val] := by
      rw [List.take_succ_eq_append_getElem hi', List.flatMap_append, List.flatMap_singleton]
    have l1 := congrArg List.length (split (·.1.val))
    have l2 := congrArg List.length (split (·.2.val))
    simp only [List.length_append] at l1 l2
    have part : Holding parts.val[i.val].1.val (upTo parts.val[i.val].1.val.length fun k => g (a.val + k)) := by
      have := holding_slice hp (a := a.val) (b := a.val + parts.val[i.val].1.val.length) (by omega)
      rw [Nat.add_sub_cancel_left, split (·.1.val), List.slice, h2, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left,
        List.take_left] at this
      rwa [h2]
    have at' := vec_get parts hi'
    generalize parts.val[i.val] = P at *
    obtain ⟨p1, p2⟩ := P
    unfold late.Late.sum_digits_loop.body
    simp only [e, plumb, at']
    dsimp only at l1 l2 part
    refine spec_bind (add_from_spec _ _ a (n := 4364) h3 (m := p1.val.length) (by simpa using part) (by omega)) fun y hy => ?_
    step as ⟨a', ha'⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) t _ (by have := usize_big; simp only [deref_val]; rw [h1]; omega)) fun t' ht' => ?_
    have ea : a'.val = a.val + p1.val.length := by simpa using ha'
    refine (spec_ok _).2 ⟨_, rfl, by simp [ht', more, h1], by simp only [more, List.length_append]; omega, holding_congr hy fun d _ => ?_⟩
    dsimp only
    by_cases c : d < a.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg c, add_zero]
      by_cases c' : d < a'.val
      · rw [if_pos (by omega), if_pos c', show a.val + (d - a.val) = d by omega]
      · rw [if_neg (by omega), if_neg c']
  · rintro it it' ⟨t, x, a⟩ e ⟨h1, h2, h3⟩
    unfold late.Late.sum_digits_loop.body
    simp only [e, plumb]
    have all : parts.val.take (parts.len).val = parts.val := by simp
    rw [all] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, holding_congr h3 fun i hi => by rw [if_pos (by dsimp only at h2 ⊢; omega)]⟩

omit X in
/-- One turn of a loop that writes vector after vector. -/
theorem write_turn (w : Wide) {v : moulin_core.pack.Vector} {fs : List Form} {vs : List (List ℕ)} {k : ℕ} (h : k < fs.length) (h' : k < vs.length)
    (hv : formOf v = fs[k]) (sane : fs[k].Sane ∧ fs[k].bits ≤ 38) (short : len fs < 2 ^ 29)
    (all : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits) fs vs)
    (out : alloc.vec.Vec U8) (ho : bytes out.val = write (fs.take k) (vs.take k)) (x : Slice U64) (hx : nats x.val = vs[k]) :
    moulin_core.pack.Vector.write_words v out x ⦃ r => bytes r.val = write (fs.take (k + 1)) (vs.take (k + 1)) ⦄ := by
  have hk := List.forall₂_iff_get.1 all |>.2 k h h'
  simp only [List.get_eq_getElem] at hk
  have b : v.bits.val = fs[k].bits := congrArg Form.bits hv
  have c : v.count.val = fs[k].count := congrArg Form.count hv
  have l1 : (write (fs.take (k + 1)) (vs.take (k + 1))).length = len (fs.take (k + 1)) :=
    write_length (List.forall₂_take _ (all.imp fun _ _ h => h.1))
  have l2 : len (fs.take (k + 1)) ≤ len fs := by
    conv_rhs => rw [← List.take_append_drop (k + 1) fs]
    simp only [len, List.map_append, List.sum_append]; omega
  rw [write_succ h h', List.length_append, ← ho, bytes_length] at l1
  have l3 : (Wire.pack fs[k].bits vs[k]).length = (formOf v).len := by
    have := write_length (fs := [fs[k]]) (vs := [vs[k]]) (.cons hk.1 .nil)
    simpa [write, len, hv] using this
  refine spec_mono (write_words (hv ▸ sane_fine w sane.1) (by omega) out (by rw [← nats_length, hx, hk.1, c])
    (by rw [hx, b]; exact hk.2) (by rw [w]; omega)) fun r hr => ?_
  rw [hr, write_succ h h', ho, hx, b]
end Refine.GraupelKeygen
