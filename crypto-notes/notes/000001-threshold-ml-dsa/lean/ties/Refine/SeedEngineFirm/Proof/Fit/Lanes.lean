import Refine.SeedEngineFirm.Proof.Fit.Others
/-! # The four fields of one value -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {t : keys.Terms} (W : Words64) (h : Valid t)

/-- The first word holds the residue y, and the others are zero. -/
def First (p : ℕ) (a : k.K) (y : ZMod p) : Prop := ∃ x : U64, a.val = [x, 0#u64, 0#u64, 0#u64] ∧ x.val < p ∧ (x.val : ZMod p) = y
variable {p : ℕ}
theorem First.get {a y} {β : Type} {f : U64 → Result β} {post : β → Prop} (h : First p a y) (k : ∀ x : U64, x.val < p → (x.val : ZMod p) = y → f x ⦃ post ⦄) :
    (do let x ← Array.index_usize a 0#usize; f x) ⦃ post ⦄ := by
  obtain ⟨x, e, h1, h2⟩ := h
  step as ⟨z, hz⟩
  obtain rfl : z = x := by simpa [e] using hz
  exact k z h1 h2
theorem First.get32 {a y} {β : Type} {f : U32 → Result β} {post : β → Prop} (h : First p a y) (hp : p < 2 ^ 32)
    (k : ∀ x : U32, x.val < p ∧ (x.val : ZMod p) = y → f x ⦃ post ⦄) :
    (do let x ← Array.index_usize a 0#usize; let z ← lift (UScalar.cast .U32 x); f z) ⦃ post ⦄ :=
  h.get fun x h1 h2 => by
    simp only [Std.lift, bind_tc_ok]
    exact k _ (by rw [cast32 (by omega)]; exact ⟨h1, h2⟩)
theorem first_wide {x : U64} {y} (h : x.val < p ∧ (x.val : ZMod p) = y) : firm.fit.wide x ⦃ r => First p r y ⦄ := (spec_ok _).2 ⟨x, rfl, h⟩
theorem first_number {x : U32} {y} (h : x.val < p ∧ (x.val : ZMod p) = y) : firm.fit.number x ⦃ r => First p r y ⦄ := by
  simp only [firm.fit.number, Std.lift, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, by rwa [U32.cast_U64_val_eq]⟩
theorem first_zero (hp : 1 < p) : First p k.K.ZERO 0 := ⟨0#u64, by simp [k.K.ZERO], by simp; omega, by simp⟩
theorem first_one (hp : 1 < p) : First p k.K.ONE 1 := ⟨1#u64, by simp [k.K.ONE, Array.make], by simpa using hp, by simp⟩
theorem First.null {a y} (h : First p a y) : a = Array.repeat 4#usize 0#u64 ↔ y = 0 := by
  obtain ⟨x, e, h1, rfl⟩ := h
  rw [ZMod.natCast_eq_zero_iff]
  refine ⟨fun c => ?_, fun c => Aeneas.Std.Array.ext _ _ ?_⟩
  · rw [c, Array.repeat_val] at e
    obtain rfl : 0#u64 = x := (List.cons.inj e).1
    simp
  · obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_dvd_of_lt c h1)
    simp [e]
theorem holder32 (hp : 40 < p) (j : Usize) (hj : j.val < 32) :
    (do let i ← lift (UScalar.cast .U32 j); let i1 ← i + 1#u32; firm.fit.number i1) ⦃ r => First p r ((j.val + 1 : ℕ) : ZMod p) ⦄ := by
  have c := cast32 (x := j) (by omega)
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  exact first_number ⟨by omega, by rw [hi, c]⟩
theorem one_cell {T B : Type} [Inhabited T] {Is : T → B → Prop} {a y} (h : Is a y) : Cells Is [a] (1#usize : Usize).val fun _ => y :=
  Cells.fill h 1
theorem small_count : (1#usize : Usize).val < cap := by rw [cap_eq]; decide

def laneQ : Lane t .Long Fq where
  Is := First q
  zero := first_zero (by decide)
  one := first_one (by decide)
  sub ha hb := ha.get32 (by decide) fun x hx => hb.get32 (by decide) fun y hy => spec_bind (subQ_spec x y hx hy) fun _ => first_number
  mul ha hb := ha.get32 (by decide) fun x hx => hb.get32 (by decide) fun y hy => spec_bind (mulQ_spec x y hx hy) fun _ => first_number
  inverse ha := ha.get32 (by decide) fun x hx => spec_bind (Residue.inverseQ_spec' x hx) fun _ => first_number
  null := First.null
  ring := .Residue
  chart := chartQ W h 1#usize small_count
  short := rfl
  lane := rfl
  point j hj := holder32 (by decide) j (by have := sizes h; omega)
  single a y ha := ha.get32 (by decide) fun x hx => by
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, by rw [flat_res]; exact one_cell hx⟩
def laneS : Lane t .Short Fs where
  Is := First 1021
  zero := first_zero (by decide)
  one := first_one (by decide)
  sub ha hb := ha.get32 (by decide) fun x hx => hb.get32 (by decide) fun y hy => spec_bind (fp.sub_spec x y hx hy) fun _ => first_number
  mul ha hb := ha.get32 (by decide) fun x hx => hb.get32 (by decide) fun y hy => spec_bind (fp.mul_spec x y hx hy) fun _ => first_number
  inverse ha := ha.get32 (by decide) fun x hx => spec_bind (fp.inverse_spec' x hx) fun _ => first_number
  null := First.null
  ring := .Short
  chart := chartS W h 1#usize small_count
  short := rfl
  lane := rfl
  point j hj := holder32 (by decide) j (by have := sizes h; omega)
  single a y ha := ha.get32 (by decide) fun x hx => by
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, by rw [flat_res]; exact one_cell hx⟩
def laneG : Lane t .Large Large.Fp where
  Is := First Large.P
  zero := first_zero (by decide)
  one := first_one (by decide)
  sub ha hb := ha.get fun x a b => hb.get fun y c d => spec_bind (Large.subP x y ⟨a, b⟩ ⟨c, d⟩) fun _ => first_wide
  mul ha hb := ha.get fun x a b => hb.get fun y c d => spec_bind (Large.mulP x y ⟨a, b⟩ ⟨c, d⟩) fun _ => first_wide
  inverse ha := ha.get fun x a b => spec_bind (Large.inverseP x ⟨a, b⟩) fun _ => first_wide
  null := First.null
  ring := .Large
  chart := chartG W h 1#usize small_count
  short := rfl
  lane := rfl
  point j hj := holder32 (by decide) j (by have := sizes h; omega)
  single a y ha := ha.get fun x a b => by
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, by rw [row_wide]; exact one_cell ⟨a, b⟩⟩
abbrev asField : _root_.Field K := isField_K.toField
def laneK {e} (he : IsSmall e (degreeOf t)) : @Lane t (.Big e) K asField :=
  letI := asField
  { Is := (elK · = ·)
    zero := elK_zero
    one := elK_one
    sub := fun ha hb => spec_mono (plusK_spec _ _) fun _ k => by rw [k, ha, hb]; exact (CharTwo.sub_eq_add _ _).symm
    mul := fun ha hb => spec_mono (timesK_spec _ _) fun _ k => by rw [k, ha, hb]
    inverse := fun ha => spec_mono (inverseK_spec _) fun _ k => by rw [k, ha]; exact Ring.inverse_eq_inv _
    null := fun {a _} ha => by
      have z : Array.repeat 4#usize 0#u64 = k.K.ZERO := by unfold k.K.ZERO; rfl
      rw [z, ← ha, ← elK_zero]; exact elK_inj.eq_iff.symm
    ring := .K
    chart := chartK W h 1#usize small_count
    short := rfl
    lane := rfl
    point := fun j hj => by
      have s := sizes h
      have c := cast8 (x := j) (by omega)
      simp only [firm.fit.Field.holder, Std.lift, bind_tc_ok]
      step as ⟨i, hi⟩
      exact embedK_spec e i he (isE_point s.2.1 hj (by omega))
    single := fun a y ha => by
      simp only [firm.fit.Field.single, Std.lift, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, one_cell ha⟩ }

/-! ## One coordinate of each point -/
theorem valued {ring count} {A : Type} [_root_.Field A] {fd} (C : Chart t ring count A) (N : Lane t fd A) (ex : C.Exact) (hx : C.x = N.chart.x)
    (hr : ∀ n, ring ≠ .Z n ∧ ring ≠ .L n)
    (hco : ∀ d u (p : Usize), C.Has d u → p.val < C.len → firm.fit.coordinate t ring count d p ⦃ r => N.Is r (u p.val) ⦄) : Valued C N := by
  rintro H T d v p hH hT - hd ⟨i, hi, bad, e⟩
  obtain rfl := e ex
  have := @usize_big
  have main : firm.fit.coordinates t (ring, count) H d T p ⦃ y => List.Forall₂ (fun a l => N.Is a (v l p.val)) y.val (listed T.val) ⦄ := by
    simp only [firm.fit.coordinates, firm.fit.coordinates_loop, uncurry_apply_pair]
    step as ⟨all, ha⟩
    refine part_loop _ (fun l (x : alloc.vec.Vec k.K) => List.Forall₂ (fun a l => N.Is a (v l p.val)) x.val l) _ ha hT _ (by simp) _ .nil ?_ ?_
    · intro i it it' x l hi e' hi' m hl e hv
      simp only [firm.fit.coordinates_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi,
        slice_at d i (hd.length_eq ▸ hi')]
      refine part_turn T _ (mem_members.1 m).1 fun _ => ?_
      step with hco _ _ p (along_at hd hi') ‹_› as ⟨z, hz⟩
      step with alloc.vec.Vec.push_spec x _ (by rw [hv.length_eq]; omega) as ⟨w, hw⟩
      exact ⟨_, rfl, hw ▸ List.rel_append hv (.cons (e' ▸ hz) .nil)⟩
    · intro it it' v e hv
      simp only [firm.fit.coordinates_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  have e : firm.fit.values t (ring, count) H d T p = firm.fit.coordinates t (ring, count) H d T p := by
    cases ring <;> first | exact absurd rfl (hr _).1 | exact absurd rfl (hr _).2 | simp [firm.fit.values]
  rw [e]
  exact spec_mono main fun y hy => ⟨_, hy, hx ▸ bad, fun S _ k => hx ▸ k _ hi⟩
include W in
theorem flat_cell {ring count} (hr : ring = .Residue ∨ ring = .F ∨ ring = .Short ∨ ring = .P26) {len} (hl : len < 2 ^ 60) (d u) (i : Usize)
    (hd : Flat (fun x (y : ZMod p) => x.val < p ∧ (x.val : ZMod p) = y) len d u) (hi : i.val < len) :
    firm.fit.coordinate t ring count d i ⦃ r => First p r (u i.val) ⦄ := by
  have := umax W
  have main : (do let v ← firm.fit.flat d; let x ← v.index_usize i; firm.fit.number x) ⦃ r => First p r (u i.val) ⦄ := by
    step with flat_spec d (by rw [hd.2.2.1]; omega) as ⟨v, hv⟩
    rw [vec_at v i (by rw [hv, hd.2.2.1]; omega), bind_tc_ok, hv]
    exact first_number (hd.2.2.2 _ hi)
  rcases hr with rfl | rfl | rfl | rfl <;> simpa only [firm.fit.coordinate, alloc.vec.Vec.index_slice_index] using main
include W in
theorem long_cell {ring count} (hr : ring = .Large ∨ ring = .Large6) {len} (hl : len < 2 ^ 60) (d u) (i : Usize) (hd : Long len d u) (hi : i.val < len) :
    firm.fit.coordinate t ring count d i ⦃ r => First Large.P r (u i.val) ⦄ := by
  have := umax W
  have main : (do let v ← firm.fit.words d; let x ← v.index_usize i; firm.fit.wide x) ⦃ r => First Large.P r (u i.val) ⦄ := by
    step with row_spec d (by rw [hd.2.2.1]; omega) as ⟨v, hv⟩
    rw [vec_at v i (by rw [hv, hd.2.2.1]; omega), bind_tc_ok, hv]
    exact first_wide (hd.2.2.2 _ hi)
  rcases hr with rfl | rfl <;> simpa only [firm.fit.coordinate, alloc.vec.Vec.index_slice_index] using main
/-- A loop that sets bit c of a byte to g c. -/
theorem bits_loop {e m} (he : IsSmall e m) (g : ℕ → Bool) (body : Span × U8 → Result (ControlFlow (Span × U8) U8))
    (hs : ∀ (c : Usize) it it' x, c.val < m → nextOf it = ok (some c, it') → ∃ f : Result U64, f ⦃ b => b.val = (g c.val).toNat ⦄ ∧ body (it, x) = do
      let b ← f; let s ← UScalar.cast .U8 b <<< c; ok (cont (it', x ||| s)))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    (do let s ← loop body (⟨0#usize, e.m⟩, 0#u8); k.K.embed e s) ⦃ r => elK r = ∑ c ∈ range m, ((g c).toNat : K) * zeta m ^ c ⦄ := by
  have hb := he.1.bounds
  refine spec_bind (index_loop body (fun i (x : U8) => ∀ j, x.val.testBit j = (decide (j < i) && g j)) (fun x => ∀ j, x.val.testBit j = (decide (j < m) && g j))
    _ _ _ (by simp) (by simp) ?_ ?_) fun x hx => ?_
  · intro c it it' x hc nx k
    obtain ⟨f, hf, e⟩ := hs c it it' x (he.2.1 ▸ hc) nx
    have := he.2.1
    rw [e]
    step with hf as ⟨b, eb⟩
    have c8 : (UScalar.cast .U8 b).val = (g c.val).toNat := by rw [cast8 (by have := (g c.val).toNat_le; omega), eb]
    step as ⟨s, es⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, k, es, c8, U8.size, U8.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases z : j = c.val
    · subst z; cases g c.val <;> simp; omega
    · have : (decide (j ≥ c.val) && (g c.val).toNat.testBit (j - c.val)) = false := by
        by_cases k : j ≥ c.val
        · rw [Nat.testBit_lt_two_pow ((g c.val).toNat_le.trans_lt (Nat.one_lt_two_pow (by omega))), Bool.and_false]
        · simp [k]
      rw [this, Bool.and_false, Bool.or_false, show decide (j < c.val) = decide (j < c.val + 1) from decide_eq_decide.2 (by omega)]
  · intro it it' x nx k
    rw [hd it it' x nx]
    exact (spec_ok _).2 ⟨_, rfl, he.2.1 ▸ k⟩
  · have lt : x.val < 2 ^ m := Nat.lt_pow_two_of_testBit _ fun j hj => by rw [hx]; simp; omega
    refine embedK_spec e x he ⟨lt, (digits_eq _ lt).trans (sum_congr rfl fun c hc => ?_)⟩
    rw [hx, decide_eq_true (mem_range.1 hc), Bool.true_and]
theorem low_bit {a b : U64} {x : ℕ} {j : ℕ} (ha : a.val = x >>> j) (hb : b.val = (a &&& 1#u64).val) : b.val = (x.testBit j).toNat := by
  rw [hb, UScalar.val_and, ha]; exact Gr.bit_val x j
include h in
theorem bit_cell (count : Usize) (a : alloc.vec.Vec U64) {x} (ha : Planes (degreeOf t) (degreeOf t) count.val a.val x) (i : Usize)
    (hi : i.val < count.val) : firm.fit.coordinate t .Bit count (.Words a) i ⦃ r => elK r = x.getD i.val 0 ⦄ := by
  simp only [firm.fit.coordinate, store.Data.words, bind_tc_ok, firm.fit.bit_of_planes, firm.fit.bit_of_planes_loop]
  step with small_spec t h as ⟨e, he⟩
  step as ⟨w, hw⟩
  have hw : w.val = (count.val + 63) / 64 := by simpa using hw
  rw [← ha.lane_getD (by omega), ← hw]
  have l := ha.words
  have := a.property
  refine bits_loop he (fun c => bit a.val (64 * (c * w.val) + i.val)) _ (fun c it it' x lt nx => ⟨do
    let p ← c * w; let q ← i / 64#usize; let s ← p + q; let y ← a.deref.index_usize s; let r ← i % 64#usize; let z ← y >>> r; lift (z &&& 1#u64), ?_, ?_⟩)
    fun it it' x nx => by simp [firm.fit.bit_of_planes_loop.body, nx]
  · have := Gr.plane_le (count := w.val) lt
    rw [← hw] at l
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨s, hs⟩
    rw [slice_at a.deref s (by rw [deref_val]; omega), bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨z, hz⟩
    refine (spec_ok _).2 ((low_bit hz rfl).trans ?_)
    rw [bit_eq, deref_val, hr, show (64 * (c.val * w.val) + i.val) / 64 = s.val by omega, Nat.mul_add_mod]
  · simp [firm.fit.bit_of_planes_loop.body, nx, lift]

end Refine.SeedEngineFirm.Proof.Fit
