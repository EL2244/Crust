import Refine.LargeEngine.Proof.Relay.Read
import Refine.LargeEngine.Proof.Relay.Rooted
import Refine.LargeEngine.Proof.Supply.Kit
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof Calls
namespace Places

theorem or_bit {y x i : ℕ} (h : y < 2 ^ i) : y ||| (x &&& 2 ^ i) = y + x % 2 ^ (i + 1) / 2 ^ i * 2 ^ i := by
  rw [Nat.and_two_pow, Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add,
    Nat.toNat_testBit, Nat.mul_comm, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem root_spec [Fact Words64] (theta parity : U64) (m : Usize) (θ e : ℤ) (h1 : 1 ≤ m.val) (hm : m.val ≤ 64)
    (hθ : (theta.val : ℤ) ≡ θ [ZMOD 2 ^ m.val]) (he : (parity.val : ℤ) = e % 2) :
    relay.root theta parity m ⦃ y => (y.val : ℤ) = liftRoot θ e m.val ⦄ := by
  unfold relay.root relay.root_loop
  refine index_loop _ (fun k (y : U64) => 1 ≤ k ∧ (y.val : ℤ) = liftRoot θ e k) _ _ _ _ h1 ⟨le_rfl, by simpa [liftRoot] using he⟩
    (fun i it it' y hi n ⟨k1, hy⟩ => ?_) fun it it' y n h => ?_
  · simp only [relay.root_loop.body, n, bind_tc_ok, lift]
    step as ⟨b, hb⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have lt : y.val < 2 ^ i.val := by have := (rooted_holds θ e i.val k1).2.1; rw [← hy] at this; exact_mod_cast this
    have hb' : b.val = 2 ^ i.val := by
      have := Nat.pow_lt_pow_right (show 1 < 2 by omega) (show i.val < 64 by omega)
      rw [hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits]
      omega
    rw [root_succ _ _ _ k1, ← hy, UScalar.val_or, UScalar.val_and, hb', or_bit lt]
    push_cast
    congr 3
    have d : (2 : ℤ) ^ (i.val + 1) ∣ 2 ^ 64 := pow_dvd_pow _ (by omega)
    refine Int.ModEq.trans (Int.ModEq.of_dvd d ?_) ((Int.ModEq.refl _).sub (hθ.of_dvd (pow_dvd_pow _ (by omega))))
    have := theta.hBounds
    simp only [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq,
      UScalarTy.numBits, Int.ModEq, ← Nat.cast_mul] at this ⊢
    generalize y.val * y.val = s
    omega
  · simp only [relay.root_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
theorem iota_spec [Fact Words64] (y : U64) : base.odd_inverse (~~~ core.num.U64.wrapping_mul y 2#u64) ⦃ r =>
    r.val = (Ring.inverse (-1 - 2 * ((y.val : ℤ) : ZMod (2 ^ 64)))).val ⦄ := by
  refine spec_mono (odd_inverse_spec _) fun r h => ?_
  have v : (~~~ core.num.U64.wrapping_mul y 2#u64).val = 2 ^ 64 - 1 - y.val * 2 % 2 ^ 64 := by
    have : (core.num.U64.wrapping_mul y 2#u64).val = y.val * 2 % 2 ^ 64 := by
      rw [core.num.U64.wrapping_mul_val_eq, Scalar.size_eq]; rfl
    rw [← this]; exact BitVec.toNat_not
  rw [v] at h
  have k := h (Nat.odd_iff.2 (by omega))
  have a : ((2 ^ 64 - 1 - y.val * 2 % 2 ^ 64 : ℕ) : ZMod (2 ^ 64)) = -1 - 2 * ((y.val : ℤ) : ZMod (2 ^ 64)) := by
    have : ((2 ^ 64 - 1 - y.val * 2 % 2 ^ 64 : ℕ) : ℤ) ≡ -1 - 2 * y.val [ZMOD (2 ^ 64 : ℕ)] := by unfold Int.ModEq; omega
    exact_mod_cast (ZMod.intCast_eq_intCast_iff ..).2 this
  have p : (-1 - 2 * ((y.val : ℤ) : ZMod (2 ^ 64))) * (r.val : ZMod (2 ^ 64)) = 1 := by
    rw [← a, ← Nat.cast_mul, ← ZMod.natCast_mod, k, Nat.cast_one]
  have : Ring.inverse (-1 - 2 * ((y.val : ℤ) : ZMod (2 ^ 64))) = r.val := by
    generalize (-1 - 2 * ((y.val : ℤ) : ZMod (2 ^ 64))) = u at p
    rw [← one_mul (r.val : ZMod (2 ^ 64)), ← Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ p), mul_assoc, p, mul_one]
  rw [this, ZMod.val_cast_of_lt r.hBounds]

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ]
/-- A word added to one lane, outside residues. -/
theorem put_lane (ne : ρ ≠ .Q) {n : ℕ} {f : ℕ → ℤ} (x : Slice (UScalar ty)) (i : Usize) (v : U64) (hx : Plane ρ n x.val f) (hi : i.val < n) :
    B.put x i v ⦃ r => Plane ρ n r.val fun j => f j + if j = i.val then (v.val : ℤ) else 0 ⦄ :=
  spec_mono (Base.put_spec B x i v (hi.trans_le hx.room)) fun r h => hx.add (h.2 hx.reduced fun e => absurd e ne)
    (fun j _ => by split <;> simp) fun j hj _ => if_neg (by omega)
theorem get_lane {n : ℕ} {f : ℕ → ℤ} (x : Slice (UScalar ty)) (i : Usize) (hx : Plane ρ n x.val f) (hi : i.val < n) :
    B.get x i ⦃ r => r.val = low ρ 64 (f i.val) ⦄ :=
  spec_mono (Base.get_spec B x i (hi.trans_le hx.room)) fun r h => by rw [h, hx.low hi]
theorem low_modEq {k m : ℕ} (x : ℤ) (hm : m ≤ k) (hd : (2 : ℤ) ^ m ∣ size ρ) : (low ρ k x : ℤ) ≡ x [ZMOD 2 ^ m] := by
  rw [low]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := size_pos ρ; omega))]
  exact ((Int.mod_modEq _ _).of_dvd (pow_dvd_pow 2 hm)).trans ((Int.mod_modEq _ _).of_dvd hd)
/-- The roots so far: whole planes under v, and lanes under i of plane v. -/
def upto (g : Grid) (n v i : ℕ) : Grid := { g with val := fun c j => if c < v ∨ c = v ∧ j % n < i then g.val c j else 0 }
theorem roots_spec [Fact Words64] (hρ : ρ = .Small ∨ ρ = .Wide) (theta : Planes Self (UScalar ty)) (e : Planes base.Bit U64)
    (sizes : Slice Usize) (θ E : Grid) (ht : Holds ρ theta θ) (he : Holds .Bit e E) (hp : E.planes = θ.planes) (hc : E.count = θ.count)
    (hn : θ.count < 2 ^ 43) (hl : sizes.val.length = θ.count) (hs : ∀ m ∈ sizes.val, 1 ≤ m.val ∧ m.val ≤ bitsOf ρ) :
    relay.roots B theta e sizes ⦃ r => Holds ρ r (rootsOf θ E (nats sizes.val)) ⦄ := by
  have w := Calls.wide
  have c := ht.count
  have ne : ρ ≠ .Q := by rcases hρ with rfl | rfl <;> simp
  set G := rootsOf θ E (nats sizes.val)
  unfold relay.roots relay.roots_loop0
  have : 2 * theta.count.val ≤ Usize.max := by omega
  step as ⟨n, hn'⟩
  step with Calls.Planes.new_spec B _ n (ht.planes ▸ ht.caps.1) (by omega) as ⟨out, ho⟩
  refine index_loop _ (fun v x => Holds ρ x (upto G θ.count v 0)) _ _ _ _ (by simp)
    (ho.congr_int ht.planes.symm (by simp [upto, G, rootsOf, hn', c]) (by simp [upto])) (fun v it it' x hv nx hx => ?_) fun it it' x nx hx => ?_
  · rw [ht.planes] at hv
    simp only [relay.roots_loop0.body, nx, bind_tc_ok, relay.roots_loop0_loop0]
    refine spec_bind (index_loop _ (fun i x => Holds ρ x (upto G θ.count v.val i)) (fun x => Holds ρ x (upto G θ.count (v.val + 1) 0))
      _ _ _ (by simp) hx (fun i it it' x hi nx hx => ?_) fun it it' x nx hx => ?_) fun x hx => by simpa using hx
    · rw [c] at hi
      simp only [relay.roots_loop0_loop0.body, nx, bind_tc_ok, lift]
      step with Calls.Planes.plane_spec B theta θ ht v hv as ⟨s, hs1⟩
      step with get_lane B s i hs1 hi as ⟨t, ht1⟩
      step with Calls.Planes.plane_spec base.Bit.Insts.Large_engineBaseBaseU64 e E he v (hp ▸ hv) as ⟨s', hs2⟩
      step with get_lane base.Bit.Insts.Large_engineBaseBaseU64 s' i hs2 (hc ▸ hi) as ⟨p, hp1⟩
      step as ⟨m, hm⟩
      have hm' := hs m (hm ▸ List.getElem_mem _)
      have bits : bitsOf ρ ≤ 64 ∧ 2 ^ bitsOf ρ ∣ size ρ := by rcases hρ with rfl | rfl <;> simp [bitsOf, size]
      step with root_spec t p m (θ.val v.val i.val) (E.val v.val i.val) hm'.1 (by omega) (by
        rw [ht1]
        exact low_modEq _ (show m.val ≤ 64 by omega) ((pow_dvd_pow (2 : ℤ) hm'.2).trans (by exact_mod_cast bits.2))) (by
        rw [hp1, low]; simp only [size]; omega) as ⟨y, hy⟩
      step with Calls.Planes.plane_mut_spec B x _ hx v hv as ⟨a, back, ha, hb⟩
      step with put_lane B ne a i y ha (show _ < 2 * θ.count by omega) as ⟨a', ha'⟩
      step with Calls.Planes.plane_mut_spec B _ _ (hb _ _ ha') v hv as ⟨b, back', hb1, hb2⟩
      step as ⟨j, hj⟩
      step with iota_spec y as ⟨z, hz⟩
      step with put_lane B ne b j z hb1 (show _ < 2 * θ.count by omega) as ⟨b', hb'⟩
      refine ⟨_, rfl, (hb2 _ _ hb').congr_int rfl rfl fun k _ l hl => ?_⟩
      have hl : l < 2 * θ.count := hl
      have mi : (nats sizes.val).getD i.val 0 = m.val := by rw [nats_getD_of_lt (by omega), hm]
      simp only [setPlane_val, upto]
      by_cases u : k = v.val
      · subst u
        simp only [if_true, lt_irrefl, false_or, true_and]
        by_cases q : l < θ.count
        · rw [Nat.mod_eq_of_lt q, if_neg (show ¬ l = j.val by omega)]
          by_cases r : l = i.val
          · subst r
            simp [G, rootsOf, Nat.mod_eq_of_lt q, q, hy, ← mi]
          · simp only [r, if_false, add_zero]
            split_ifs <;> first | rfl | omega
        · have md : l % θ.count = l - θ.count := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [md, if_neg (show ¬ l = i.val by omega)]
          by_cases r : l = j.val
          · rw [if_pos r, if_neg (by omega), if_pos (by omega)]
            simp only [G, rootsOf, md, if_neg q, show l - θ.count = i.val by omega, mi, ← hy, hz, add_zero, zero_add]
          · simp only [r, if_false, add_zero]
            split_ifs <;> first | rfl | omega
      · simp [u, G]
    · simp only [relay.roots_loop0_loop0.body, nx, bind_tc_ok]
      refine ⟨_, rfl, hx.congr_int rfl rfl fun k _ l hl => ?_⟩
      have hl : l < 2 * θ.count := hl
      have := Nat.mod_lt l (show 0 < θ.count by omega)
      simp only [upto, c]
      split_ifs <;> first | rfl | omega
  · simp only [relay.roots_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hx.congr_int rfl rfl fun k hk l _ => if_pos (.inl (ht.planes ▸ hk))⟩

end Places
end Refine.LargeEngine
