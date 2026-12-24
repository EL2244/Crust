import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Statement.Supply
/-! Steps on whole planes, and the numbers of valid terms. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

/-! ## Planes -/
section
variable {n m : ℕ} {l r : List (UScalar ty)} {f g : ℕ → ℤ}
theorem room (h : Plane ρ n l f) : n ≤ per ρ * l.length := h.length ▸ Points.lanes_le ρ n
theorem plane_see (h : Plane ρ n l f) (i : ℕ) : see ρ l i = if i < n then (f i : ZMod (size ρ)) else 0 := by
  split
  · exact h.inside i ‹_›
  · exact Points.see_outside h (by omega)
theorem plane_congr (h : Plane ρ n l f) (e : ∀ i < n, (f i : ZMod (size ρ)) = g i) : Plane ρ n l g :=
  { h with inside := fun i hi => (h.inside i hi).trans (e i hi) }
theorem holds_congr {x : Planes Self (UScalar ty)} {a b : Grid} (h : Holds ρ x a) (hp : b.planes = a.planes) (hc : b.count = a.count)
    (e : ∀ c < a.planes, ∀ i < a.count, (a.val c i : ZMod (size ρ)) = b.val c i) : Holds ρ x b := by
  obtain ⟨p, n, f⟩ := a
  obtain ⟨p', n', f'⟩ := b
  cases hp; cases hc
  exact Points.holds_congr h e
theorem holds_eq {x : Planes Self (UScalar ty)} {a b : Grid} (h : Holds ρ x a) (hp : b.planes = a.planes) (hc : b.count = a.count)
    (e : ∀ c < a.planes, ∀ i < a.count, a.val c i = b.val c i) : Holds ρ x b := holds_congr h hp hc fun c hc i hi => by rw [e c hc i hi]
/-- Planes with one plane. -/
theorem one_plane {x : Planes Self (UScalar ty)} {a : Grid} (h : Holds ρ x a) (e : a.planes = 1) : Plane ρ a.count x.data.val (a.val 0) := by
  have := h.plane 0 (by omega)
  rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by rw [h.length, e]; omega)] at this
theorem of_one_plane {x : Planes Self (UScalar ty)} {a : Grid} (h : Holds ρ x a) (e : a.planes = 1) {v : alloc.vec.Vec (UScalar ty)}
    (hv : Plane ρ a.count v.val f) : Holds ρ ({ x with data := v } : Planes Self (UScalar ty)) ⟨1, a.count, fun _ => f⟩ :=
  ⟨h.planes.trans e, h.count, ⟨by norm_num, h.caps.2⟩, by simp [hv.length], fun c hc => by
    obtain rfl : c = 0 := by simp at hc; omega
    rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le hv.length.le]⟩
theorem plane_zeros {z : UScalar ty} (hz : z.val = 0) (h : l = List.replicate (wordsFor ρ n) z) : Plane ρ n l fun _ => 0 := by
  have e (i : ℕ) : lane ρ l i = 0 := by
    have (j : ℕ) : (nats l).getD j 0 = 0 := by
      subst h
      by_cases c : j < wordsFor ρ n <;> simp [nats, List.getD_eq_getElem?_getD, c, hz]
    cases ρ <;> simp only [lane, this] <;> simp
  exact ⟨by simp [h], fun i => e i ▸ by have := one_lt_size ρ; omega, fun i _ => by simp [see, e], fun i _ => e i⟩
theorem lane_val (h : Plane ρ n l f) {i : ℕ} (hi : i < n) : lane ρ l i = (f i % size ρ).toNat := by
  have := one_lt_size ρ
  have : NeZero (size ρ) := ⟨by omega⟩
  have e := congrArg ZMod.val (h.inside i hi)
  rw [see, ZMod.val_natCast, Nat.mod_eq_of_lt (h.reduced i)] at e
  rw [e, ← ZMod.val_intCast, Int.toNat_natCast]
end

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ]
include L
theorem add_lanes_plane {n m : ℕ} {f g : ℕ → ℤ} (out x : Slice (UScalar ty)) (a b len : Usize) (ho : Plane ρ n out.val f)
    (hx : Plane ρ m x.val g) (ha : a.val + len.val ≤ n) (hb : b.val + len.val ≤ m) (hn : n < 2 ^ 62) (hm : m < 2 ^ 62) :
    B.add_lanes out a x b len ⦃ r => Plane ρ n r.val fun i => f i + if a.val ≤ i ∧ i < a.val + len.val then g (b.val + (i - a.val)) else 0 ⦄ := by
  refine spec_mono (L.add_lanes out x a b len (ha.trans (room ho)) (hb.trans (room hx)) (by omega) (by omega) ho.reduced hx.reduced)
    fun r h => Points.plane_became ho h (fun i hi => ?_) fun i hi => ?_
  · rw [ho.inside i hi]
    split
    · rw [hx.inside _ (by omega), Int.cast_add]
    · simp
  · rw [Points.see_outside ho hi, if_neg (by omega), add_zero]
theorem add_scaled_plane {n : ℕ} {f g : ℕ → ℤ} (out x : Slice (UScalar ty)) {a : U64} {s : ℤ} (ho : Plane ρ n out.val f)
    (hx : Plane ρ n x.val g) (ha : IsScalar ρ a s) : B.add_scaled out x a ⦃ r => Plane ρ n r.val fun i => f i + s * g i ⦄ := by
  refine spec_mono (L.add_scaled out x a s (by rw [ho.length, hx.length]) ho.reduced hx.reduced ha)
    fun r h => Points.plane_became ho h (fun i hi => ?_) fun i hi => ?_
  · rw [ho.inside i hi, hx.inside i hi]; push_cast; rfl
  · rw [Points.see_outside ho hi, Points.see_outside hx hi, mul_zero, add_zero]
theorem add_product_plane {n : ℕ} {f g k : ℕ → ℤ} (out x y : Slice (UScalar ty)) (ho : Plane ρ n out.val f)
    (hx : Plane ρ n x.val g) (hy : Plane ρ n y.val k) : B.add_product out x y ⦃ r => Plane ρ n r.val fun i => f i + g i * k i ⦄ := by
  refine spec_mono (L.add_product out x y (by rw [ho.length, hx.length]) (by rw [ho.length, hy.length]) ho.reduced hx.reduced hy.reduced)
    fun r h => Points.plane_became ho h (fun i hi => ?_) fun i hi => ?_
  · rw [ho.inside i hi, hx.inside i hi, hy.inside i hi]; push_cast; rfl
  · rw [Points.see_outside ho hi, Points.see_outside hx hi, zero_mul, add_zero]
/-- A word that get gives or neg makes stands for y. -/
def Word (ρ : Ring) (v : U64) (y : ℤ) : Prop := Good ρ v ∧ (v.val : ZMod (size ρ)) = y
theorem get_plane (ne : ρ ≠ .Huge) {n : ℕ} {f : ℕ → ℤ} (x : Slice (UScalar ty)) (i : Usize) (hx : Plane ρ n x.val f) (hi : i.val < n) :
    B.get x i ⦃ r => Word ρ r (f i.val) ⦄ := by
  refine spec_mono (L.get x i (hi.trans_le (room hx))) fun r h => ?_
  have hr := hx.reduced i.val
  have e : r.val = lane ρ x.val i.val := by
    rw [h, Nat.mod_eq_of_lt]
    cases ρ <;> simp only [size, q] at hr <;> first | omega | exact absurd rfl ne
  refine ⟨?_, by rw [e]; exact hx.inside _ hi⟩
  cases ρ <;> simp only [Good, size, q] at hr ⊢ <;> omega
omit L in
theorem Word.scalar (ne : ρ ≠ .Huge) {v : U64} {y : ℤ} (h : Word ρ v y) : IsScalar ρ v v.val := by
  refine ⟨h.1, ?_⟩
  cases ρ <;> first | rfl | exact absurd rfl ne
omit L in
theorem word_of (ne : ρ ≠ .Huge) {v : U64} {y : ℤ} (h : IsScalar ρ v y) : Word ρ v y := by
  refine ⟨h.1, ?_⟩
  have := to_size h.2
  cases ρ <;> first | exact_mod_cast this | exact absurd rfl ne
theorem neg_word (ne : ρ ≠ .Huge) {v : U64} {y : ℤ} (h : Word ρ v y) : B.neg v ⦃ r => Word ρ r (-y) ⦄ :=
  spec_mono (L.neg ne v _ (h.scalar ne)) fun r hr => ⟨hr.1, by rw [(word_of ne hr).2]; push_cast; rw [h.2]⟩
theorem put_plane {n : ℕ} {f : ℕ → ℤ} (x : Slice (UScalar ty)) (i : Usize) {v : U64} {y : ℤ} (hx : Plane ρ n x.val f) (hi : i.val < n)
    (hv : Word ρ v y) : B.put x i v ⦃ r => Plane ρ n r.val fun j => f j + if j = i.val then y else 0 ⦄ := by
  refine spec_mono (L.put x i v (hi.trans_le (room hx))) fun r h =>
    Points.plane_became hx (h.2 hx.reduced fun e => by subst e; exact hv.1) (fun j hj => ?_) fun j hj => ?_
  · rw [hx.inside j hj, hv.2]
    split <;> simp
  · rw [Points.see_outside hx hj, if_neg (by omega), add_zero]
theorem clear_plane {n : ℕ} (x : Slice (UScalar ty)) {z : UScalar ty} (hz : z.val = 0) (hx : x.val.length = wordsFor ρ n) :
    core.slice.Slice.fill B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst x z ⦃ r => Plane ρ n r.val fun _ => 0 ⦄ :=
  spec_mono (core.slice.Slice.fill.spec _ x z (Base.clone_spec B z)) fun r h => plane_zeros hz (by rw [h.2, Slice.length, hx])
omit L in
theorem copy_plane {n : ℕ} {f g : ℕ → ℤ} (x y : Slice (UScalar ty)) (hx : Plane ρ n x.val f) (hy : Plane ρ n y.val g) :
    core.slice.Slice.copy_from_slice B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst x y ⦃ r => Plane ρ n r.val g ⦄ := by
  step as ⟨r, h⟩
  · simp [hx.length, hy.length]
  · rwa [h]
theorem draw_plane (st : mldsa.keccak.Stream) (s : Source) (out : Slice (UScalar ty)) (count bits : Usize) {v s'} (hs : From st s)
    (hb : bits.val = bitsOf ρ) (hc : count.val < 2 ^ 56) (ho : out.val.length = wordsFor ρ count.val)
    (h : drawPlane ρ (bitsOf ρ) count.val s = some (v, s')) :
    B.draw st out count bits ⦃ st' r => From st' s' ∧ Plane ρ count.val r.val fun i => (v.getD i 0 : ℕ) ⦄ :=
  L.draw st s out count bits v s' hs (by rw [hb]; cases ρ <;> simp [Width, bitsOf]) hc ho (hb ▸ h)
omit L in
theorem width (ρ : Ring) : Width ρ (bitsOf ρ) := by cases ρ <;> simp [Width, bitsOf]
omit L in
theorem one_scalar (ρ : Ring) : IsScalar ρ 1#u64 1 := by cases ρ <;> simp [IsScalar, Good, scalar, q]
/-- A plane as a text holds it. -/
theorem put_text {t : text.Text} {l : Bits} (ht : Wrote t l) (x : Slice (UScalar ty)) (count bits : Usize) {f : ℕ → ℤ}
    (hx : Plane ρ count.val x.val f) (hb : bits.val = bitsOf ρ) (hl : l.length < 2 ^ 60) (hc : count.val < 2 ^ 52) :
    text.Text.put B t x count bits ⦃ r => Wrote r (l ++ planeText ρ count.val f) ⦄ := by
  refine spec_mono (Text.put_spec B t l ht x count bits hl (hb ▸ width ρ) hc (room hx)) fun r h => ?_
  convert h using 2
  simp only [planeText, Grid.text, Grid.shown, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, hb]
  refine List.flatMap_congr fun i hi => ?_
  rw [lane_val hx (List.mem_range.1 hi), low]
  simp only [toBits]
  exact List.map_congr_left fun j hj => by rw [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.1 hj), Bool.true_and]
omit L in
theorem planeText_length (ρ : Ring) (n : ℕ) (f : ℕ → ℤ) : (planeText ρ n f).length = n * bitsOf ρ := by
  simp [planeText, Grid.text, Grid.shown, List.length_flatMap, toBits, Function.comp_def]
omit L in
theorem bits_le (ρ : Ring) : 1 ≤ bitsOf ρ ∧ bitsOf ρ ≤ 104 := by cases ρ <;> simp [bitsOf]

/-! ## Terms -/
omit L in
theorem number_ge {t : Terms} (h : Valid t) : ∀ j < t.n.val, j ≤ numberAt t j ∧ numberAt t j ≤ numberAt t (t.n.val - 1) := by
  have up : ∀ j < t.n.val, j ≤ numberAt t j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun hj => Nat.succ_le_of_lt ((ih (by omega)).trans_lt (h.rising j hj))
  have mono : ∀ k j, j + k < t.n.val → numberAt t j ≤ numberAt t (j + k) := fun k j => by
    induction k with
    | zero => simp
    | succ k ih => exact fun hk => (ih (by omega)).trans (h.rising (j + k) hk).le
  exact fun j hj => ⟨up j hj, by simpa [show j + (t.n.val - 1 - j) = t.n.val - 1 by omega] using mono (t.n.val - 1 - j) j (by omega)⟩
omit L in
/-- The sizes of valid terms. -/
theorem sizes {t : Terms} (h : Valid t) : 1 ≤ t.f.val ∧ 1 ≤ t.slots.val ∧ 2 * (t.f.val + t.slots.val) ≤ t.n.val + 1 ∧ t.n.val + t.slots.val ≤ 256 ∧
    t.n.val ≤ 254 := by
  have := h.corrupt; have := h.slots; have := h.majority; have := h.apart
  simp only [deg] at *
  omega
omit L in
theorem point_lt {t : Terms} (h : Valid t) {j : ℕ} (hj : j < t.n.val) : t.base.val + numberAt t j < 256 := by
  have := (number_ge h j hj).2; have := h.apart.1; omega

end Refine.LargeEngine.Proof.Supply
