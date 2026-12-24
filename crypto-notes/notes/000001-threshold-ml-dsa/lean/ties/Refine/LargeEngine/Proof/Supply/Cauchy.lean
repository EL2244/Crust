import Refine.LargeEngine.Proof.Supply.Pools
import Refine.LargeEngine.Proof.Lanes
import Refine.SeedEngine.Proof.Small
/-! The Cauchy matrix of the mix. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
open Refine.SeedEngine.Proof

/-- The points of bits in K. -/
def red : Pt .Bit →+* K := redG (n := 1) eight le_rfl
theorem red_digits (a : ℕ) : red (digits (zed .Bit) a) = inE 8 a := redG_inG eight le_rfl a
theorem red_inj {x y : Pt .Bit} (e : red x = red y) : x = y := by
  have z : red (x - y) = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨u, hu⟩ : (2 : Pt .Bit) ∣ x - y := ker_G (n := 1) eight le_rfl z
  rw [← sub_eq_zero, hu, two_bit, zero_mul]
theorem bit_inverse {a b r : ℕ} (ha : a < 256) (hb : b < 256) (ne : a ≠ b) (e : inE 8 r = Ring.inverse (inE 8 (a ^^^ b))) :
    digits (zed .Bit) r = Ring.inverse (digits (zed .Bit) a - digits (zed .Bit) b) := by
  have u := (unit_digits (ρ := .Bit) (by simp) ha hb ne).map red
  have d : red (digits (zed .Bit) a - digits (zed .Bit) b) = inE 8 (a ^^^ b) := by
    rw [map_sub, Rings.inE_xor, CharTwo.sub_eq_add, red_digits, red_digits]
  refine (inverse_eq (red_inj ?_)).symm
  rw [map_mul, map_one, d, red_digits, e]
  exact Ring.mul_inverse_cancel _ (d ▸ u)
theorem prime_coords (ρ : Ring) : coords (primeOf ρ) = coords ρ := by cases ρ <;> rfl
theorem prime_of_ne {ρ : Ring} (h : ρ ≠ .Q) : primeOf ρ = .Bit := by cases ρ <;> first | rfl | exact absurd rfl h

variable [W : Fact Words64]
theorem reciprocal_spec (ρ : Ring) (a b : Usize) (ha : a.val < 256) (hb : b.val < 256) (ne : a.val ≠ b.val) :
    supply.reciprocal ρ a b ⦃ r => IsElem (primeOf ρ) r (Ring.inverse (label (primeOf ρ) a.val - label (primeOf ρ) b.val)) ⦄ := by
  unfold supply.reciprocal
  simp only [Ring.eq_eq, bind_tc_ok, decide_eq_true_eq, lift]
  split
  · subst_vars
    have c (x : Usize) (h : x.val < 256) : IsScalar .Q (UScalar.cast .U64 x) x.val := by
      have : (UScalar.cast .U64 x).val = x.val := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
      exact this ▸ scalar_Q (by rw [this, q]; omega)
    refine spec_bind (lawsQ.neg (by simp) _ _ (c b hb)) fun u hu => spec_bind (lawsQ.add (by simp) _ _ _ _ (c a ha) hu) fun v hv =>
      spec_bind (lawsQ.inverse (by simp) _ _ hv) fun x ⟨y, hy, e⟩ => spec_mono (points.constant_spec x y hy) fun r hr => ?_
    rw [inverse_Q (e (.inl rfl))] at hr
    rw [← sub_eq_add_neg, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hr
    exact hr
  · rename_i nq
    rw [prime_of_ne nq]
    have lt : a.val ^^^ b.val < 2 ^ 8 := Nat.xor_lt_two_pow ha hb
    have e : (UScalar.cast .U8 (a ^^^ b)).val = a.val ^^^ b.val := by rw [UScalar.cast_val_eq, UScalar.val_xor, Nat.mod_eq_of_lt (by simpa using lt)]
    refine spec_bind (inE_holds.1 16#usize) fun s hs => spec_bind ((inE_holds.2 s 8 hs).2.1 _ _ ⟨e ▸ lt, rfl⟩).2.1 fun x hx => ?_
    have e' : (UScalar.cast .Usize x).val = x.val := by simp
    refine spec_mono (points.digits_spec _ (e' ▸ hx.1)) fun r hr => ?_
    have := hr .Bit (by simp)
    rwa [e', bit_inverse ha hb ne (e ▸ hx.2)] at this

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ]
omit W in
theorem cauchy_spec (hp : p.Ok) (rows : Usize) (hr : rows.val = upTo p.count p.groups) (a : U64) :
    supply.cauchy B p.t rows a ⦃ r => IsMat p.ρ r (p.cauchy.keep rows.val) ⦄ := by
  have := Calls.wide
  have s := sizes hp.1
  have z := sized hp
  have w := coords_pos p.ρ
  have := z.rows
  let y (k : ℕ) : List (Pt (primeOf p.ρ)) := (List.range k).map fun i =>
    Ring.inverse (label (primeOf p.ρ) (i / p.t.f.val) - label (primeOf p.ρ) (p.t.n.val - p.t.f.val + i % p.t.f.val))
  have cap : p.rows * p.t.f.val ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  unfold supply.cauchy
  step as ⟨o, ho⟩
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨i, hi⟩
  have hi : i.val = p.rows := by rw [hi, hr, hw]; exact z.head.2
  have : i.val * p.t.f.val ≤ 256 * 256 := hi ▸ cap
  step as ⟨k, hk⟩
  rw [hi] at hk
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Element => AreElems _ v.val (y k.val)) ?_ fun v hv => ?_
  · unfold supply.cauchy_loop
    refine index_loop _ (fun j (v : alloc.vec.Vec Element) => AreElems _ v.val (y j)) _ _ _ _ (by simp) (by simp [y, AreElems]) ?_ ?_
    · rintro j it it' v hj nx h
      have l := h.length_eq
      simp only [y, List.length_map, List.length_range] at l
      have d : j.val / p.t.f.val < p.rows := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have m := Nat.mod_lt j.val s.1
      simp only [supply.cauchy_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring]
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      step as ⟨a3, h3⟩
      refine spec_bind (reciprocal_spec p.ρ a1 a3 (by omega) (by omega) (by omega)) fun e he => ?_
      step as ⟨v1, hv1⟩
      have : AreElems _ v1.val (y (j.val + 1)) := by
        rw [hv1]
        simp only [y, List.range_succ, List.map_append, List.map_singleton]
        exact List.rel_append h (.cons (by rwa [h1, h3, h2, ho] at he) .nil)
      split
      · step as ⟨x⟩
        step as ⟨b, hb⟩
        simp only [hb, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, this⟩
      · exact (spec_ok _).2 ⟨_, rfl, this⟩
    · rintro it it' v nx h
      simp only [supply.cauchy_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have l : (y k.val).length = p.rows * p.t.f.val := by simp [y, hk]
  have e : p.cauchy = expand (primeOf p.ρ) (y k.val) p.t.f.val := by rw [hk]; rfl
  have dv : p.t.f.val ∣ (y k.val).length := l ▸ Dvd.intro_left _ rfl
  have q : (y k.val).length / p.t.f.val = p.rows := by rw [l, Nat.mul_div_cancel _ s.1]
  simp only [Ring.eq_eq, bind_tc_ok, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun m => IsMat p.ρ m p.cauchy) ?_ fun m hm => spec_mono (Matrix.keep_spec m _ hm rows ?_) fun _ h => h.1
  · rw [e]
    split
    · rename_i c
      generalize y k.val = y at *
      revert y
      rw [c]
      exact fun (y : List (Pt .Q)) (hv : AreElems .Q _ y) _ _ dv (q : y.length / _ = _) =>
        spec_mono (points.expand_spec (ρ := .Q) _ (by simp) _ _ y (by simpa using hv) s.1 (by omega) dv (by omega)) fun _ h => h.1
    · rename_i c
      generalize y k.val = y at *
      revert y
      rw [prime_of_ne c]
      exact fun y hv _ _ dv q => spec_mono (points.expand_spec _ (by simp) _ _ y (by simpa using hv) s.1 (by omega) dv (by omega)) fun _ h =>
        h.1.of_bit h.2 (fun r _ c _ => by
          have := coord_nonneg (ρ := .Bit) (y.getD (r / coords .Bit * p.t.f.val + c / coords .Bit) 0 * zed .Bit ^ (c % coords .Bit)) (r % coords .Bit)
          have := coord_lt (ρ := .Bit) (y.getD (r / coords .Bit * p.t.f.val + c / coords .Bit) 0 * zed .Bit ^ (c % coords .Bit)) (r % coords .Bit)
          simp only [expand, pub] at *; omega) _
  · rw [e, hr]
    simp only [expand, q, prime_coords]
    rw [Nat.mul_comm]; exact z.head.1

end Refine.LargeEngine.Proof.Supply
