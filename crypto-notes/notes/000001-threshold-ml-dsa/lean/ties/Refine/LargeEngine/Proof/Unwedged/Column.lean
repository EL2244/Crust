import Refine.LargeEngine.Proof.Trios.Small
/-! One column of the first list, with its mirror image. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

theorem spot_iff {a s d i : ℕ} (hi : i < s) : a = d * s + i ↔ a / s = d ∧ a % s = i :=
  ⟨fun e => e ▸ ⟨block_div d hi, block_mod d hi⟩, fun ⟨e, e'⟩ => by rw [← e, ← e', Nat.div_add_mod']⟩
theorem span_iff {a s d m : ℕ} (hs : 0 < s) (hm : m ≤ s) : d * s ≤ a ∧ a < d * s + m ↔ a / s = d ∧ a % s < m := by
  constructor
  · rintro ⟨h, h'⟩
    have := (spot_iff (a := a) (d := d) (i := a - d * s) (s := s) (by omega)).1 (by omega)
    omega
  · rintro ⟨rfl, h⟩
    have := Nat.div_add_mod' a s
    omega
theorem upTo_lt {words s d : ℕ} (hs : 0 < s) : d < upTo words s ↔ d * s < words := by
  rw [upTo, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hs, Nat.succ_mul]
  omega
/-- A plane that comes back with the values d added. -/
theorem back_add {m n k : ℕ} {g : ℕ → ℕ → ℤ} {back : Slice (UScalar ty) → Planes Self (UScalar ty)} {u : Slice (UScalar ty)} {d : ℕ → ℤ}
    (h : ∀ y f, Plane ρ n y.val f → Holds ρ (back y) (Grid.setPlane ⟨m, n, g⟩ k f)) (hu : Plane ρ n u.val fun i => g k i + d i) :
    Holds ρ (back u) ⟨m, n, fun r a => g r a + if r = k then d a else 0⟩ :=
  (h u _ hu).congr_int rfl rfl fun r _ a _ => by
    rw [setPlane_val]
    split <;> simp [*]
/-- The values of a deal lie in the list. -/
theorem listed_room {words s i d : ℕ} (hs : 0 < s) (hd : d * s < words) : d * i + min i (words - d * s) ≤ listedAt words s i := by
  have e := Nat.div_add_mod' words s
  have := Nat.mod_lt words hs
  rcases Nat.lt_trichotomy d (words / s) with c | c | c
  · have := succ_mul_le (n := s) c
    have := succ_mul_le (n := i) c
    unfold listedAt; omega
  · unfold listedAt; subst c; omega
  · have := succ_mul_le (n := s) c
    omega
theorem listed_le {words s i : ℕ} (hi : i ≤ s) : listedAt words s i ≤ words := by
  have e := Nat.div_add_mod' words s
  have := Nat.mul_le_mul_left (words / s) hi
  unfold listedAt; omega
/-- What column c of receiver number i adds at plane r and lane a. -/
def mirror (T : ℕ → ℕ) (w s i c : ℕ) (v : ℕ → ℤ) (r a : ℕ) : ℤ := (if r = T i * w + c ∧ a % s < i then v (a / s * i + a % s) else 0) -
  ∑ t ∈ range i, if r = T t * w + c ∧ a % s = i then v (a / s * i + t) else 0

variable [L : Laws B ρ] (ne : ρ ≠ .Huge) {tied : Slice Usize} {s words i c w : Usize} (hi : i.val < s.val) (hl : s.val ≤ tied.val.length)
  (hs : s.val ≤ 256)
  {planes : ℕ} (hT : ∀ t < s.val, (nats tied.val).getD t 0 * w.val + c.val < planes)
include L ne hi hl hs hT
omit hs in
theorem image_spec {out : Planes Self (UScalar ty)} {g : Grid} (ho : Holds ρ out g) (hp : g.planes = planes) {v : alloc.vec.Vec (UScalar ty)}
    {n : ℕ} {f : ℕ → ℤ} (hv : Plane ρ n v.val f) (hn : n < 2 ^ 44) (d e : Usize) (he : e.val ≤ i.val)
    (h : 0 < e.val → d.val * s.val + i.val < g.count ∧ d.val * i.val + i.val ≤ n) :
    wedge.take_column_loop0_loop0 B ⟨0#usize, e⟩ s i c out tied w v d ⦃ r => Holds ρ r ⟨g.planes, g.count, fun r a => g.val r a -
      ∑ t ∈ range e.val, if r = (nats tied.val).getD t 0 * w.val + c.val ∧ a = d.val * s.val + i.val then f (d.val * i.val + t) else 0⟩ ⦄ := by
  have big := Calls.wide
  have caps := ho.caps
  unfold wedge.take_column_loop0_loop0
  refine index_loop _ (fun k x => Holds ρ x ⟨g.planes, g.count, fun r a => g.val r a -
    ∑ t ∈ range k, if r = (nats tied.val).getD t 0 * w.val + c.val ∧ a = d.val * s.val + i.val then f (d.val * i.val + t) else 0⟩)
    _ _ _ _ (by simp) (ho.congr_int rfl rfl (by simp)) ?_ ?_
  · rintro t it it' x ht nx p
    have := h (by omega)
    have lt := hT t.val (by omega)
    simp only [wedge.take_column_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget tied t (by omega)]
    rw [nats_getD!] at lt
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with Calls.Planes.plane_mut_spec B x _ p as ⟨pl, back, h1, h2⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (get_plane B ne v.deref i7 (by simpa using hv) (by omega)) fun y hy => spec_bind (neg_word B ne hy) fun z hz =>
      spec_bind (put_plane B pl i5 h1 (by omega) hz) fun u hu => (spec_ok _).2 ⟨_, rfl, (back_add h2 hu).congr_int rfl rfl fun r _ a _ => ?_⟩
    simp only [sum_range_succ, nats_getD!, e3, e2, e5, e4, e7, e6, ite_and]
    split_ifs <;> ring
  · rintro it it' x nx p
    simp only [wedge.take_column_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
theorem deals_spec {out list : Planes Self (UScalar ty)} {g : Grid} (ho : Holds ρ out g) (hp : g.planes = planes) (hc : g.count = words.val)
    {f : ℕ → ℤ} (hv : Plane ρ (listedAt words.val s.val i.val) list.data.val f) (e : Usize) (he : e.val = upTo words.val s.val) :
    wedge.take_column_loop0 B ⟨0#usize, e⟩ s words i c out tied w list ⦃ r => Holds ρ r ⟨g.planes, g.count, fun r a => g.val r a +
      mirror ((nats tied.val).getD · 0) w.val s.val i.val c.val f r a⟩ ⦄ := by
  have big := Calls.wide
  have caps := ho.caps
  have le := listed_le (words := words.val) hi.le
  unfold wedge.take_column_loop0
  refine index_loop _ (fun k x => Holds ρ x ⟨g.planes, g.count, fun r a => g.val r a +
    if a / s.val < k then mirror ((nats tied.val).getD · 0) w.val s.val i.val c.val f r a else 0⟩)
    _ _ _ _ (by simp) (ho.congr_int rfl rfl (by simp)) ?_ ?_
  · rintro d it it' x hd nx p
    rw [he, upTo_lt (by omega)] at hd
    have room := listed_room (i := i.val) (by omega) hd
    have lt := hT i.val hi
    simp only [wedge.take_column_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget tied i (by omega)]
    rw [nats_getD!] at lt
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with Calls.Planes.plane_mut_spec B x _ p as ⟨pl, back, h1, h2⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have e8 : i8.val = min i.val (words.val - d.val * s.val) := by rw [e8, min_val, e7, e6]
    refine spec_bind (add_lanes_plane B pl list.data.deref i4 i5 i8 h1 (by simpa using hv) (by omega) (by omega) (by omega)
      (by omega)) fun u hu => ?_
    step as ⟨i9, e9⟩
    refine spec_bind (Usize.add_spec (by omega)) fun i10 e10 => ?_
    refine spec_bind (Pₘ := fun (y : _ × Usize) => y.1 = back u ∧ y.2.val = if d.val * s.val + i.val < words.val then i.val else 0) ?_
      fun ⟨x1, m⟩ ⟨q1, q2⟩ => ?_
    · split <;> rename_i z <;> refine (spec_ok _).2 ⟨rfl, ?_⟩
      · rw [if_pos (by scalar_tac)]
      · rw [if_neg (by scalar_tac)]; rfl
    dsimp only at q1 q2
    subst q1
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (image_spec B ne hi hl hT (back_add h2 hu) hp hv (by omega) d m (by split at q2 <;> omega) fun z => ?_) fun x2 p2 =>
      (spec_ok _).2 ⟨_, rfl, p2.congr_int rfl rfl fun r _ a ha => ?_⟩
    · split at q2 <;> dsimp only <;> omega
    simp only [hc] at ha
    have s1 : i4.val ≤ a ∧ a < i4.val + i8.val ↔ a / s.val = d.val ∧ a % s.val < i.val := by
      rw [← span_iff (by omega) hi.le]; omega
    simp only [spot_iff hi, q2, e3, e2, mirror, nats_getD!, s1]
    have ea := Nat.div_add_mod' a s.val
    by_cases z : a / s.val = d.val
    · rw [z] at ea
      simp only [z, lt_irrefl, Nat.lt_succ_self, if_true, if_false, true_and, e5, show a - i4.val = a % s.val by omega, ← ite_and, add_zero]
      by_cases y : a % s.val = i.val
      · rw [if_pos (show _ < words.val by omega)]; ring
      · simp only [y, and_false, if_false, sum_const_zero]; ring
    · simp only [z, false_and, and_false, if_false, sum_const_zero, ite_self, show a / s.val < d.val + 1 ↔ a / s.val < d.val by omega]; ring
  · rintro it it' x nx p
    simp only [wedge.take_column_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p.congr_int rfl rfl fun r _ a ha => ?_⟩
    have := Nat.div_mul_le_self a s.val
    dsimp only at ha ⊢
    rw [if_pos (by rw [he, upTo_lt (by omega)]; omega)]

end Refine.LargeEngine.Proof.Wedge
