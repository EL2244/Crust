import Refine.LargeEngine.Proof.Laws.Turns
import Refine.SeedEngine.Proof.Fq.Residues
/-! # Residues: scalars and calls lane by lane -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnQ
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Q.Insts

abbrev R := ZMod (size .Q)
/-- The word r is the residue y. -/
def Is (r : U32) (y : R) : Prop := r.val < q ∧ (r.val : R) = y
theorem add_is {x y} (a b : U32) (ha : Is a x) (hb : Is b y) : mldsa.ring.add a b ⦃ r => Is r (x + y) ⦄ := addQ_spec a b ha hb
theorem sub_is {x y} (a b : U32) (ha : Is a x) (hb : Is b y) : mldsa.ring.sub a b ⦃ r => Is r (x - y) ⦄ := subQ_spec a b ha hb
theorem mul_is {x y} (a b : U32) (ha : Is a x) (hb : Is b y) : mldsa.ring.mul a b ⦃ r => Is r (x * y) ⦄ := mulQ_spec a b ha hb
theorem reduce_is (a : U64) : seed_engine.fq.reduce_word a ⦃ r => Is r a.val ⦄ :=
  spec_mono (reduce_word_spec a) fun r h => ⟨h ▸ Nat.mod_lt _ (by decide), h ▸ ZMod.natCast_mod _ q⟩
theorem add_returns (a b : U32) : mldsa.ring.add a b ⦃ _ => True ⦄ := by
  unfold mldsa.ring.add mldsa.ring.reduce_once
  simp only [lift, bind_tc_ok]
  exact spec_mono (Refine.Mldsa.fix_sign _) fun _ _ => trivial
theorem lane_eq (l : List U32) (i : ℕ) : lane .Q l i = (l[i]!).val := nats_getD l i
theorem is_at {l : List U32} (h : Reduced .Q l) (i : ℕ) : Is l[i]! (see .Q l i) :=
  ⟨lane_eq l i ▸ h i, by rw [see, lane_eq]⟩
theorem reduced_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < q) : Reduced .Q l := fun i => by
  rw [lane_eq]
  by_cases c : i < l.length
  · exact h i c
  · rw [getElem!_neg l i c]; decide
theorem became {l r : List U32} {f : ℕ → R} (hl : r.length = l.length) (h : ∀ i < l.length, Is r[i]! (f i)) : Became .Q l r f :=
  ⟨hl, reduced_of fun i hi => (h i (hl ▸ hi)).1, fun i hi => by
    rw [see, lane_eq]; exact (h i (by simpa [per] using hi)).2⟩
theorem plane {count : ℕ} {r : List U32} {f : ℕ → ℤ} (hl : r.length = count) (h : ∀ i < count, Is r[i]! (f i)) : Plane .Q count r f :=
  ⟨by simpa [wordsFor, per] using hl, reduced_of fun i hi => (h i (hl ▸ hi)).1, fun i hi => by rw [see, lane_eq]; exact (h i hi).2,
    fun i hi => by rw [lane_eq, getElem!_neg r i (by omega)]; rfl⟩
theorem words_eq (n : ℕ) : wordsFor .Q n = n := by simp [wordsFor, per]
theorem narrow {a : U64} (h : a.val < q) : (UScalar.cast .U32 a).val = a.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans h (by decide))
theorem widen (a : U32) : (UScalar.cast .U64 a).val = a.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans a.hBounds (by decide))
theorem scalar_is {a : U64} {x : ℤ} : IsScalar .Q a x ↔ a.val < q ∧ (a.val : R) = x := by
  show a.val < q ∧ (((a.val : ℕ) : ℤ) : R) = x ↔ _
  rw [Int.cast_natCast]
theorem cast_is {a : U64} {x : ℤ} (h : IsScalar .Q a x) : Is (UScalar.cast .U32 a) x := by
  rw [scalar_is] at h; rwa [Is, narrow h.1]
theorem is_cast {r : U32} {x : ℤ} (h : Is r x) : IsScalar .Q (UScalar.cast .U64 r) x := by rwa [scalar_is, widen]

theorem add (a b x y) (ha : IsScalar .Q a x) (hb : IsScalar .Q b y) : Large_engineBaseBaseU32.add a b ⦃ r => IsScalar .Q r (x + y) ⦄ := by
  unfold Large_engineBaseBaseU32.add
  simp only [lift, bind_tc_ok]
  exact spec_bind (add_is _ _ (cast_is ha) (cast_is hb)) fun r h => (spec_ok _).2 (is_cast (by rwa [Int.cast_add]))
theorem neg (a x) (ha : IsScalar .Q a x) : Large_engineBaseBaseU32.neg a ⦃ r => IsScalar .Q r (-x) ⦄ := by
  unfold Large_engineBaseBaseU32.neg
  simp only [lift, bind_tc_ok]
  exact spec_bind (sub_is (x := 0) _ _ ⟨by decide, by simp⟩ (cast_is ha)) fun r h =>
    (spec_ok _).2 (is_cast (by rwa [Int.cast_neg, ← zero_sub]))
theorem mul (a b x y) (ha : IsScalar .Q a x) (hb : IsScalar .Q b y) : Large_engineBaseBaseU32.mul a b ⦃ r => IsScalar .Q r (x * y) ⦄ := by
  unfold Large_engineBaseBaseU32.mul
  simp only [lift, bind_tc_ok]
  exact spec_bind (mul_is _ _ (cast_is ha) (cast_is hb)) fun r h => (spec_ok _).2 (is_cast (by rwa [Int.cast_mul]))
theorem unit (a x) (ha : IsScalar .Q a x) : Large_engineBaseBaseU32.unit a ⦃ r => (r = true ↔ IsUnit (x : ZMod (pub .Q))) ⦄ := by
  unfold Large_engineBaseBaseU32.unit
  rw [spec_ok]
  obtain ⟨h, e⟩ := scalar_is.1 ha
  have e : (a.val : Fq) = x := e
  show _ ↔ IsUnit (x : Fq)
  rw [isUnit_iff_ne_zero, ← e, Ne, ZMod.natCast_eq_zero_iff, bne_iff_ne, Ne, UScalar.eq_equiv]
  exact not_congr ⟨fun c => by rw [c]; exact dvd_zero _, fun c => Nat.eq_zero_of_dvd_of_lt c h⟩
theorem inverse (a x) (ha : IsScalar .Q a x) : Large_engineBaseBaseU32.inverse a ⦃ r => ∃ y, IsScalar .Q r y ∧
    (base.Ring.Q = .Q ∨ IsUnit (x : ZMod (pub .Q)) → (y : ZMod (pub .Q)) = Ring.inverse (x : ZMod (pub .Q))) ⦄ := by
  unfold Large_engineBaseBaseU32.inverse
  simp only [lift, bind_tc_ok]
  refine spec_bind (inverseQ_spec _ (cast_is ha).1) fun r h => (spec_ok _).2 ⟨r.val, is_cast ⟨h.1, by simp⟩, fun _ => ?_⟩
  have e : res (UScalar.cast .U32 a) = x := (cast_is ha).2
  rw [Int.cast_natCast]
  exact e ▸ h.2
theorem of (a : U64) (h : a.val < q) : Large_engineBaseBaseU32.of a ⦃ r => IsScalar .Q r (scalar .Q a) ⦄ := (spec_ok _).2 ⟨h, rfl⟩

theorem add_scaled (out x : Slice U32) (a s) (hl : out.val.length ≤ x.val.length) (ho : Reduced .Q out.val) (hx : Reduced .Q x.val)
    (ha : IsScalar .Q a s) : Large_engineBaseBaseU32.add_scaled out x a ⦃ r =>
      Became .Q out.val r.val fun i => see .Q out.val i + s * see .Q x.val i ⦄ := by
  unfold Large_engineBaseBaseU32.add_scaled Large_engineBaseBaseU32.add_scaled_loop
  refine spec_mono (slice_loop _ (fun i v => Is v (see .Q out.val i + s * see .Q x.val i)) 0 _ out (by simp) ?_ ?_)
    fun r h => became h.1 fun i hi => by simpa using h.2.1 i (by simpa using hi)
  · intro i it it' y hi e h0 hy
    have hi : i.val < out.val.length := by simpa using hi
    simp only [Large_engineBaseBaseU32.add_scaled_loop.body, e, bind_tc_ok, lift, Nat.zero_add] at hy ⊢
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (mul_is _ _ (is_at hx _) (cast_is ha)) fun m hm => ?_
    refine spec_bind (add_is _ _ (hy ▸ is_at ho _) hm) fun v hv => ?_
    refine spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, v, rfl, hz, by rwa [mul_comm]⟩
  · intro it it' y e
    simp only [Large_engineBaseBaseU32.add_scaled_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem add_product (out x y : Slice U32) (hl : out.val.length ≤ x.val.length) (hl' : out.val.length ≤ y.val.length)
    (ho : Reduced .Q out.val) (hx : Reduced .Q x.val) (hy : Reduced .Q y.val) : Large_engineBaseBaseU32.add_product out x y ⦃ r =>
      Became .Q out.val r.val fun i => see .Q out.val i + see .Q x.val i * see .Q y.val i ⦄ := by
  unfold Large_engineBaseBaseU32.add_product Large_engineBaseBaseU32.add_product_loop
  refine spec_mono (slice_loop _ (fun i v => Is v (see .Q out.val i + see .Q x.val i * see .Q y.val i)) 0 _ out (by simp) ?_ ?_)
    fun r h => became h.1 fun i hi => by simpa using h.2.1 i (by simpa using hi)
  · intro i it it' w hi e h0 hw
    have hi : i.val < out.val.length := by simpa using hi
    simp only [Large_engineBaseBaseU32.add_product_loop.body, e, bind_tc_ok, Nat.zero_add] at hw ⊢
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    refine spec_bind (mul_is _ _ (is_at hx _) (is_at hy _)) fun m hm => ?_
    refine spec_bind (add_is _ _ (hw ▸ is_at ho _) hm) fun v hv => ?_
    refine spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, v, rfl, hz, hv⟩
  · intro it it' y e
    simp only [Large_engineBaseBaseU32.add_product_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem add_lanes (out x : Slice U32) (a b len : Usize) (h1 : a.val + len.val ≤ per .Q * out.val.length)
    (h2 : b.val + len.val ≤ per .Q * x.val.length) (ho : Reduced .Q out.val) (hx : Reduced .Q x.val) :
    Large_engineBaseBaseU32.add_lanes out a x b len ⦃ r => Became .Q out.val r.val fun i =>
      see .Q out.val i + if a.val ≤ i ∧ i < a.val + len.val then see .Q x.val (b.val + (i - a.val)) else 0 ⦄ := by
  simp only [per, one_mul] at h1 h2
  have := out.property
  have := x.property
  unfold Large_engineBaseBaseU32.add_lanes Large_engineBaseBaseU32.add_lanes_loop
  refine spec_mono (slice_loop _ (fun i v => Is v (see .Q out.val (a.val + i) + see .Q x.val (b.val + i))) a.val _ out h1 ?_ ?_)
    fun r h => became h.1 fun i hi => ?_
  · intro i it it' w hi e h0 hw
    simp only [Large_engineBaseBaseU32.add_lanes_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    step as ⟨k, hk⟩
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    rw [hj, hk, hw]
    refine spec_bind (add_is _ _ (is_at ho _) (is_at hx _)) fun v hv => ?_
    step as ⟨j', hj'⟩
    refine spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, v, rfl, hj' ▸ hz, hv⟩
  · intro it it' y e
    simp only [Large_engineBaseBaseU32.add_lanes_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · split
    · have := h.2.1 (i - a.val) (by omega)
      rwa [show a.val + (i - a.val) = i by omega] at this
    · rw [h.2.2 i (by omega), add_zero]; exact is_at ho i
theorem get (x : Slice U32) (i : Usize) (h : i.val < per .Q * x.val.length) :
    Large_engineBaseBaseU32.get x i ⦃ r => r.val = lane .Q x.val i.val % 2 ^ 64 ⦄ := by
  unfold Large_engineBaseBaseU32.get
  refine spec_bind (slice_at _ _ (by simpa [per] using h)) ?_; rintro _ rfl
  rw [spec_ok, lane_eq, UScalar.cast_val_eq]; rfl
theorem put (x : Slice U32) (i : Usize) (v : U64) (h : i.val < per .Q * x.val.length) :
    Large_engineBaseBaseU32.put x i v ⦃ r => r.val.length = x.val.length ∧ (Reduced .Q x.val → (base.Ring.Q = .Q → v.val < q) →
      Became .Q x.val r.val fun j => see .Q x.val j + if j = i.val then (v.val : ZMod (size .Q)) else 0) ⦄ := by
  have h : i.val < x.val.length := by simpa [per] using h
  unfold Large_engineBaseBaseU32.put
  refine spec_bind (slice_at _ _ h) ?_; rintro _ rfl
  simp only [lift, bind_tc_ok]
  obtain ⟨w, e, -⟩ := spec_imp_exists (add_returns x.val[i.val]! (UScalar.cast .U32 v))
  rw [e, bind_tc_ok]
  refine spec_mono (slice_put _ _ _ h) fun r hr => ⟨by simp [hr], fun hx hv => became (by simp [hr]) fun j hj => ?_⟩
  have := add_is (y := v.val) _ (UScalar.cast .U32 v) (is_at hx i.val) (by rw [Is, narrow (hv trivial)]; exact ⟨hv trivial, rfl⟩)
  rw [e, spec_ok] at this
  rw [hr, get_set _ _ _ h]
  split
  · rename_i c; rwa [c]
  · rw [add_zero]; exact is_at hx j

end Refine.LargeEngine.Proof.OnQ
