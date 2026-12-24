import Refine.LargeEngine.Proof.Matrices.Cells
import Refine.SeedEngine.Proof.Gr.Base
/-! # The inverse of a matrix modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Huge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss

theorem nats_getD {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l).getD i 0 = (l[i]!).val := by
  rw [← Refine.SeedEngine.Proof.Gr.nats_at, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
variable {R : Type} [CommRing R]
theorem add128 (h : (2 : R) ^ 128 = 0) (x y : U128) : ((core.num.U128.wrapping_add x y).val : R) = x.val + y.val :=
  Refine.SeedEngine.Proof.Gr.wadd (ty := .U128) h x y
theorem mul128 (h : (2 : R) ^ 128 = 0) (x y : U128) : ((core.num.U128.wrapping_mul x y).val : R) = x.val * y.val :=
  Refine.SeedEngine.Proof.Gr.wmul (ty := .U128) h x y
theorem sub128 (h : (2 : R) ^ 128 = 0) (x y : U128) : ((core.num.U128.wrapping_sub x y).val : R) = x.val - y.val :=
  Refine.SeedEngine.Proof.Gr.wsub (ty := .U128) h x y
/-- 2^128 is zero, and the odd numbers are the units. -/
structure Two (R : Type) [CommRing R] : Prop where
  zero : (2 : R) ^ 128 = 0
  unit : ∀ a : ℕ, IsUnit (a : R) ↔ ¬ 2 ∣ a
theorem two_zmod : Two (ZMod (2 ^ 128)) :=
  ⟨by exact_mod_cast ZMod.natCast_self (2 ^ 128), fun _ => ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by norm_num)⟩
/-- The word a holds the value y. -/
def Word (R : Type) [CommRing R] (a : U128) (y : R) : Prop := (a.val : R) = y
theorem Word.mul (h : Two R) {a b x y} (ha : Word R a x) (hb : Word R b y) : Word R (core.num.U128.wrapping_mul a b) (x * y) := by
  rw [Word, mul128 h.zero, ha, hb]
theorem Word.sub (h : Two R) {a b x y} (ha : Word R a x) (hb : Word R b y) : Word R (core.num.U128.wrapping_sub a b) (x - y) := by
  rw [Word, sub128 h.zero, ha, hb]
theorem vswap {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (p q : Usize) (hp : p.val < v.val.length) (hq : q.val < v.val.length) :
    ∃ s : Slice T, core.slice.Slice.swap v.slice p q = ok s ∧ s.val = (v.val.set p.val v.val[q.val]!).set q.val v.val[p.val]! := by
  refine ⟨(v.slice.set p v.val[q.val]!).set q v.val[p.val]!, ?_, by simp only [Slice.set_val_eq]; rfl⟩
  rw [core.slice.Slice.swap, sget v.slice p hp, bind_tc_ok, sget v.slice q hq, bind_tc_ok, sput v.slice p _ hp, bind_tc_ok,
    sput _ q _ (by rw [Slice.set_val_eq, List.length_set]; exact hq)]
  rfl

variable (two : Two R) {n r c : Usize} {s t : alloc.vec.Vec U128} {A C M : ℕ → ℕ → R} (hn : n.val < 2 ^ 16)
include hn
theorem unit_spec (h : Sq (Word R) n.val s.val fun _ _ => 0) :
    huge.invert_loop0 ⟨0#usize, n⟩ n s ⦃ r => Sq (Word R) n.val r.val fun i j => if i = j then 1 else 0 ⦄ := by
  unfold huge.invert_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U128) => Sq (Word R) n.val x.val fun i j => if i = j ∧ i < k then 1 else 0)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' x hi e hx
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hi hi
    rw [← hx.1] at l1
    simp only [huge.invert_loop0.body, e, e1, e2, vput _ _ l1, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    refine (hx.set hi hi hp1 (y := 1) (by simp [Word])).congr fun a _ l _ => ?_
    split_ifs <;> first | rfl | omega
  · rintro it it' x e hx
    simp only [huge.invert_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i hi l _ => by simp [hi]⟩
include two
theorem pivot_spec (h : Sq (Word R) n.val s.val A) (hc : c.val < n.val) : huge.invert_loop1_loop0 n s c c ⦃ p =>
    c.val ≤ p.val ∧ p.val < n.val ∧ (p.val + 1 < n.val → IsUnit (A p c)) ∧ ∀ i, c.val ≤ i → i < p.val → ¬ IsUnit (A i c) ⦄ := by
  unfold huge.invert_loop1_loop0
  refine loop.spec_decr_nat (fun p => n.val - p.val)
    (fun p => c.val ≤ p.val ∧ p.val < n.val ∧ ∀ i, c.val ≤ i → i < p.val → ¬ IsUnit (A i c)) _ _ _ ?_ ⟨le_rfl, hc, fun _ _ _ => by omega⟩
  rintro p ⟨h1, hp, h3⟩
  obtain ⟨p', e3, hp'⟩ := add_eq (a := p) (b := 1#usize) (by simp; omega)
  have hp' : p'.val = p.val + 1 := by simpa using hp'
  obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hp hc
  rw [← h.1] at l1
  simp only [huge.invert_loop1_loop0.body, e1, e2, e3, vget _ _ l1, lift, bind_tc_ok]
  have hu : IsUnit (A p c) ↔ ¬ 2 ∣ (s.val[p1.val]!).val := h.at hp hc hp1 ▸ two.unit _
  have ha : (s.val[p1.val]! &&& 1#u128).val = (s.val[p1.val]!).val % 2 := by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  split
  · have : p'.val < n.val := by scalar_tac
    split
    · have z : (s.val[p1.val]! &&& 1#u128).val = 0 := by rw [‹s.val[p1.val]! &&& 1#u128 = 0#u128›]; rfl
      refine spec.ret ⟨⟨by omega, by omega, fun i hi hi' => ?_⟩, by omega⟩
      by_cases q : i = p.val
      · rw [q, hu]; omega
      · exact h3 i hi (by omega)
    · have z : (s.val[p1.val]! &&& 1#u128).val ≠ 0 := fun q => ‹¬ s.val[p1.val]! &&& 1#u128 = 0#u128› (UScalar.eq_of_val_eq q)
      exact spec.ret ⟨h1, hp, fun _ => by rw [hu]; omega, h3⟩
  · have : ¬ p'.val < n.val := by scalar_tac
    exact spec.ret ⟨h1, hp, fun q => by omega, h3⟩
theorem newton_spec (h : Sq (Word R) n.val s.val A) (hr : r.val < n.val) (hc : c.val < n.val) {f} (hf : Word R f (A r c)) :
    huge.invert_loop1_loop1 ⟨0#usize, 6#usize⟩ n s c r f ⦃ g => ∃ u, Word R g u ∧ (IsUnit (A r c) → A r c * u = 1) ⦄ := by
  unfold huge.invert_loop1_loop1
  obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hr hc
  rw [← h.1] at l1
  refine index_loop _ (fun k (g : U128) => ∃ u, Word R g u ∧ 1 - A r c * u = (1 - A r c * A r c) ^ 2 ^ k)
    _ _ _ _ (by simp) ⟨_, hf, by simp⟩ ?_ ?_
  · rintro i it it' g - e ⟨u, hu, eu⟩
    simp only [huge.invert_loop1_loop1.body, e, e1, e2, vget _ _ l1, lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, _, hu.mul two (Word.sub two (x := 2) (by simp [Word]) ((h.at hr hc hp1).mul two hu)), ?_⟩
    rw [pow_succ, pow_mul, ← eu]; ring
  · rintro it it' g e ⟨u, hu, eu⟩
    simp only [huge.invert_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, u, hu, fun q => ?_⟩
    rw [← hf, two.unit] at q
    obtain ⟨m, hm⟩ : ∃ m, f.val = 2 * m + 1 := ⟨f.val / 2, by omega⟩
    have : 1 - A r c * A r c = 2 ^ 2 * -((m : R) * (m + 1)) := by rw [← hf, hm]; push_cast; ring
    rw [this, mul_pow, ← pow_mul, show 2 * 2 ^ (6#usize : Usize).val = 128 by simp, two.zero, zero_mul] at eu
    exact (sub_eq_zero.1 eu).symm
omit hn in
theorem bring_cell {l : List U128} {n k c r p q : ℕ} {f} {y : R} (hc : c < n) (hr : r < n) (hk : k < n) (hp : p = c * n + k) (hq : q = r * n + k)
    (h : Sq (Word R) n l fun i j => if j < k then brought c r y C i j else C i j) (hf : Word R f y) {l' : List U128}
    (e : l' = (l.set p l[q]!).set q l[p]!) :
    Sq (Word R) n (l'.set p (core.num.U128.wrapping_mul l'[p]! f)) fun i j => if j < k + 1 then brought c r y C i j else C i j := by
  have h' := e ▸ (h.set hc hk hp (h.at hr hk hq)).set hr hk hq (h.at hc hk hp)
  refine (h'.set hc hk hp ((h'.at hc hk hp).mul two hf)).congr fun i _ j _ => ?_
  simp only [brought, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega | simp_all
theorem bring_spec (ha : Sq (Word R) n.val s.val A) (hb : Sq (Word R) n.val t.val C) (hr : r.val < n.val) (hc : c.val < n.val) {f y}
    (hf : Word R f y) : huge.invert_loop1_loop2 ⟨0#usize, n⟩ n s t c r f ⦃ z =>
      Sq (Word R) n.val z.1.val (brought c.val r.val y A) ∧ Sq (Word R) n.val z.2.val (brought c.val r.val y C) ⦄ := by
  unfold huge.invert_loop1_loop2
  refine index_loop _ (fun k (x : alloc.vec.Vec U128 × alloc.vec.Vec U128) =>
      Sq (Word R) n.val x.1.val (fun i j => if j < k then brought c.val r.val y A i j else A i j) ∧
      Sq (Word R) n.val x.2.val fun i j => if j < k then brought c.val r.val y C i j else C i j) _ _ _ _
    (by simp) ⟨by simpa using ha, by simpa using hb⟩ ?_ ?_
  · rintro k it it' ⟨x, z⟩ hk e ⟨hx, hz⟩
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hc hk
    obtain ⟨a2, p2, e3, e4, hp2, l2⟩ := place hn hr hk
    obtain ⟨x', ex, hx'⟩ := vswap x p1 p2 (hx.1 ▸ l1) (hx.1 ▸ l2)
    obtain ⟨z', ez, hz'⟩ := vswap z p1 p2 (hz.1 ▸ l1) (hz.1 ▸ l2)
    have l3 : p1.val < (⟨x'⟩ : alloc.vec.Vec U128).val.length := by rw [vec_mk_val, hx', List.length_set, List.length_set, hx.1]; exact l1
    have l4 : p1.val < (⟨z'⟩ : alloc.vec.Vec U128).val.length := by rw [vec_mk_val, hz', List.length_set, List.length_set, hz.1]; exact l1
    simp only [huge.invert_loop1_loop2.body, e, e1, e2, e3, e4, ex, ez, lift, alloc.vec.Vec.deref_mut, vget _ _ l3, vget _ _ l4,
      vput _ _ l3, vput _ _ l4, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨(_, _), rfl, ?_, ?_⟩ <;> simp only [alloc.vec.Vec.set_val_eq, vec_mk_val]
    exacts [bring_cell two hc hr hk hp1 hp2 hx hf hx', bring_cell two hc hr hk hp1 hp2 hz hf hz']
  · rintro it it' ⟨x, z⟩ e ⟨hx, hz⟩
    simp only [huge.invert_loop1_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i _ l hl => if_pos hl, hz.congr fun i _ l hl => if_pos hl⟩
theorem row_spec (ha : Sq (Word R) n.val s.val A) (hb : Sq (Word R) n.val t.val C) (hr : r.val < n.val) (hc : c.val < n.val) {f y}
    (hf : Word R f y) (b : Usize) (hb' : b.val ≤ n.val) (ne : 0 < b.val → r.val ≠ c.val) :
    huge.invert_loop1_loop3_loop0 ⟨0#usize, b⟩ n s t c r f ⦃ z =>
      Sq (Word R) n.val z.1.val (fun i j => if i = r.val ∧ j < b.val then A i j - y * A c j else A i j) ∧
      Sq (Word R) n.val z.2.val fun i j => if i = r.val ∧ j < b.val then C i j - y * C c j else C i j ⦄ := by
  unfold huge.invert_loop1_loop3_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U128 × alloc.vec.Vec U128) =>
      Sq (Word R) n.val x.1.val (fun i j => if i = r.val ∧ j < k then A i j - y * A c j else A i j) ∧
      Sq (Word R) n.val x.2.val fun i j => if i = r.val ∧ j < k then C i j - y * C c j else C i j) _ _ _ _
    (by simp) ⟨by simpa using ha, by simpa using hb⟩ ?_ ?_
  · rintro k it it' ⟨x, z⟩ hk' e ⟨hx, hz⟩
    have hk : k.val < n.val := by omega
    have ne := ne (by omega)
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hr hk
    obtain ⟨a2, p2, e3, e4, hp2, l2⟩ := place hn hc hk
    simp only [huge.invert_loop1_loop3_loop0.body, e, e1, e2, e3, e4, lift, vget x _ (hx.1 ▸ l1), vget x _ (hx.1 ▸ l2),
      vget z _ (hz.1 ▸ l1), vget z _ (hz.1 ▸ l2), vput x _ (hx.1 ▸ l1), vput z _ (hz.1 ▸ l1), bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨(_, _), rfl, ?_, ?_⟩ <;> simp only [alloc.vec.Vec.set_val_eq]
    · refine (hx.set hr hk hp1 ((hx.at hr hk hp1).sub two (hf.mul two (hx.at hc hk hp2)))).congr fun i _ l _ => ?_
      split_ifs <;> first | rfl | omega | simp_all
    · refine (hz.set hr hk hp1 ((hz.at hr hk hp1).sub two (hf.mul two (hz.at hc hk hp2)))).congr fun i _ l _ => ?_
      split_ifs <;> first | rfl | omega | simp_all
  · rintro it it' ⟨x, z⟩ e h
    simp only [huge.invert_loop1_loop3_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, h⟩
theorem clear_spec (ha : Sq (Word R) n.val s.val A) (hb : Sq (Word R) n.val t.val C) (hc : c.val < n.val) :
    huge.invert_loop1_loop3 ⟨0#usize, n⟩ n s t c ⦃ y => Sq (Word R) n.val y.1.val (cleared c.val A A) ∧
      Sq (Word R) n.val y.2.val (cleared c.val A C) ⦄ := by
  unfold huge.invert_loop1_loop3
  refine index_loop _ (fun k (x : alloc.vec.Vec U128 × alloc.vec.Vec U128) =>
      Sq (Word R) n.val x.1.val (fun i j => if i < k then cleared c.val A A i j else A i j) ∧
      Sq (Word R) n.val x.2.val fun i j => if i < k then cleared c.val A C i j else C i j) _ _ _ _
    (by simp) ⟨by simpa using ha, by simpa using hb⟩ ?_ ?_
  · rintro i it it' ⟨x, z⟩ hi e ⟨hx, hz⟩
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hi hc
    have hf := hx.at hi hc hp1
    simp only [lt_self_iff_false, if_false] at hf
    obtain ⟨b, eb, hb⟩ : ∃ b : Usize, (if i = c then ok (it', 0#usize) else do
        let i3 ← if x.val[p1.val]! = 0#u128 then ok 0#usize else ok n
        ok (it', i3) : Result (Span × Usize)) = ok (it', b) ∧ (b.val = 0 ∧ (i.val = c.val ∨ A i c = 0) ∨ b = n ∧ i.val ≠ c.val) := by
      split
      · exact ⟨_, rfl, .inl ⟨rfl, .inl (by scalar_tac)⟩⟩
      · split
        · exact ⟨_, bind_tc_ok .., .inl ⟨rfl, .inr (by rw [← hf, ‹x.val[p1.val]! = 0#u128›]; simp)⟩⟩
        · exact ⟨_, bind_tc_ok .., .inr ⟨rfl, by scalar_tac⟩⟩
    simp only [huge.invert_loop1_loop3.body, e, e1, e2, vget x _ (hx.1 ▸ l1), bind_tc_ok, Std.uncurry_apply_pair]
    rw [eb]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (row_spec two hn hx hz hi hc hf b (by rcases hb with ⟨q, -⟩ | ⟨rfl, -⟩ <;> omega)
      (by rcases hb with ⟨q, -⟩ | ⟨-, q⟩ <;> omega)) ?_
    rintro ⟨x', z'⟩ ⟨h1, h2⟩
    refine spec.ret ⟨(x', z'), rfl, h1.congr fun a _ l _ => ?_, h2.congr fun a _ l _ => ?_⟩ <;> simp only [cleared] <;>
      rcases hb with ⟨q, u | u⟩ | ⟨rfl, u⟩ <;> split_ifs <;>
      first | rfl | omega | (rw [show a = i.val by omega]; done) | (rw [show a = i.val by omega, u]; ring)
  · rintro it it' ⟨x, z⟩ e ⟨hx, hz⟩
    simp only [huge.invert_loop1_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i hi l _ => if_pos hi, hz.congr fun i hi l _ => if_pos hi⟩
theorem columns_spec [IsLocalRing R] (ha : Sq (Word R) n.val s.val M) (hb : Sq (Word R) n.val t.val fun i j => if i = j then 1 else 0) :
    huge.invert_loop1 ⟨0#usize, n⟩ n s t ⦃ y => ∃ C, Sq (Word R) n.val y.val C ∧ (IsUnit (sq n.val M) → (sq n.val M)⁻¹ = sq n.val C) ⦄ := by
  unfold huge.invert_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U128 × alloc.vec.Vec U128) => ∃ A C, Sq (Word R) n.val x.1.val A ∧
    Sq (Word R) n.val x.2.val C ∧ (IsUnit (sq n.val M) → Part n.val k M A C)) _ _ _ _ (by simp) ⟨_, _, ha, hb, fun _ => Part.start⟩ ?_ ?_
  · rintro c it it' ⟨x, z⟩ hc e ⟨A, C, hx, hz, P⟩
    simp only [huge.invert_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (pivot_spec two hn hx hc) fun p ⟨h1, hp, h3, h4⟩ => ?_
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hp hc
    simp only [e1, e2, vget x _ (hx.1 ▸ l1), bind_tc_ok]
    refine spec_bind (newton_spec two hn hx hp hc (hx.at hp hc hp1)) fun f ⟨u, hf, hu⟩ => spec_bind (bring_spec two hn hx hz hp hc hf) ?_
    rintro ⟨x1, z1⟩ ⟨g1, g2⟩
    refine spec_bind (clear_spec two hn g1 g2 hc) ?_
    rintro ⟨x2, z2⟩ ⟨g3, g4⟩
    refine spec.ret ⟨(x2, z2), rfl, _, _, g3, g4, fun q => (P q).step h1 hp (hu ?_)⟩
    obtain ⟨i, q1, q2, q3⟩ := (P q).pivot hc q
    by_cases w : p.val + 1 < n.val
    · exact h3 w
    · by_cases v : i < p.val
      · exact absurd q3 (h4 i q1 v)
      · rwa [show p.val = i by omega]
  · rintro it it' ⟨x, z⟩ e ⟨A, C, -, hz, P⟩
    simp only [huge.invert_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, C, hz, fun q => (P q).inv⟩
omit two hn
theorem invert_spec (a : Slice U128) (n : Usize) (hn : n.val < 2 ^ 16) (ha : a.val.length = n.val * n.val) :
    huge.invert a n ⦃ r => r.val.length = n.val * n.val ∧
    let M := matOf (nats a.val) n.val n.val
    (IsUnit (M.modulo (2 ^ 128)) → ∀ i < n.val, ∀ k < n.val, (matOf (nats r.val) n.val n.val).val i k = (M.inverse (2 ^ 128)).val i k) ⦄ := by
  have : IsLocalRing (ZMod (2 ^ 128)) := local_zmod Nat.prime_two (by norm_num)
  obtain ⟨k, ek, hk⟩ := mul_eq (a := n) (b := n) (square_lt hn)
  unfold huge.invert
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => ?_
  have hm : Sq (Word (ZMod (2 ^ 128))) n.val v.val fun i j => ((matOf (nats a.val) n.val n.val).val i j : ZMod (2 ^ 128)) := by
    have : v.val = a.val := by rw [hv]; rfl
    rw [this]
    exact ⟨ha, fun i _ j _ => by simp only [Word, matOf, nats_getD, Int.cast_natCast]⟩
  simp only [ek, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ⟨ho, _⟩ => ?_
  refine spec_bind (unit_spec (R := ZMod (2 ^ 128)) hn (Sq.replicate (by simp [Word]) (hk ▸ ho))) fun o' ho' => ?_
  refine spec_mono (columns_spec two_zmod hn hm ho') fun r ⟨C, hC, hi⟩ => ⟨hC.1, fun u i hi' j hj => ?_⟩
  have e : ((matOf (nats a.val) n.val n.val).modulo (2 ^ 128))⁻¹ ⟨i, hi'⟩ ⟨j, hj⟩ = C i j := congrFun (congrFun (hi u) ⟨i, hi'⟩) ⟨j, hj⟩
  have w : C i j = ((r.val[i * n.val + j]!).val : ZMod (2 ^ 128)) := (hC.2 i hi' j hj).symm
  have lt : (r.val[i * n.val + j]!).val < 2 ^ 128 := UScalar.hBounds _
  rw [Mat.inverse]
  dsimp only
  rw [dif_pos ⟨hi', hj⟩, e]
  simp only [matOf, nats_getD, w, ZMod.val_natCast, Nat.mod_eq_of_lt lt]

end Refine.LargeEngine.Proof.Huge
