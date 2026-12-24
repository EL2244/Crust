import Refine.RimeEarned.Proof.Groups.Copies
import Refine.RimeEarned.Proof.Groups.Deal.Grid
/-! # Part -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
omit [rime_earned.Ext] in
theorem Deal.sample_lt {v₁ v₂ : ℕ} (hf : Gauss.Fits (v₁, 1) (v₂, 1) ρ.l ρ.k) {f y} (h : y ∈ sample ρ (v₁, v₂) f) : Small y := by
  intro p
  unfold sample at h
  dsimp only at h
  split_ifs at h with c
  · cases h
  · cases h
    dsimp only
    split_ifs
    · exact (Gauss.lane_le hf.1 _ _ _ _).trans_lt (Gauss.bound_lt hf.1)
    · exact (Gauss.lane_le hf.2.1 _ _ _ _).trans_lt (Gauss.bound_lt hf.2.1)
theorem Deal.ceil_spec (a b : U128) (hb : 0 < b.val) (ha : a.val ≤ 2 ^ 64) :
    core.num.U128.div_ceil a b ⦃ r => r.val = a.val / b.val + if 0 < a.val % b.val then 1 else 0 ⦄ := by
  refine spec_mono (Rust.roundUp_spec a b hb) fun r hr => hr.trans ?_
  have e := Nat.div_add_mod' a.val b.val
  have l := Nat.mod_lt a.val hb
  split_ifs <;> exact Nat.div_eq_of_lt_le (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)
theorem Deal.named_spec (s : U32) : groups.copies.named s ⦃ a => bytes a.val = le 8 s.val ⦄ := by
  unfold groups.copies.named
  simp only [lift, bind_tc_ok]
  exact (spec_ok _).2 (u64_to_le _)
theorem Deal.part_loop (own noise : alloc.vec.Vec SignedPoly) {a b} (ha : Holds 15 own.val a) (hb : Holds 15 noise.val b)
    (sa : Small a) (sb : Small b) (u : ℕ) (hu : u = 224 ∨ u = 288) (e : Usize) (he : e.val = 3840)
    (up : U64) (hup : up.val = u * 2 ^ 22 + u / 2) (inv : U128) (hinv : inv.val = 2 ^ 64 / u + 1) :
    groups.copies.Source.part_loop ⟨0#usize, e⟩ own noise up inv ⦃ r => Holds 15 r.val fun p => (a p + b p + u / 2) / u ⦄ := by
  have la : own.val.length = 15 := ha.1
  have lb : noise.val.length = 15 := hb.1
  unfold groups.copies.Source.part_loop
  refine grid_loop (·.val) _ (fun p (z : I32) => z.val = (a p + b p + u / 2) / u) (fun _ _ => True) _ _ _ (by rw [he, la]) trivial ?_ ?_
  · rintro p it it' x hp en hl hc -
    have lx : x.val.length = 15 := hl.trans la
    have a1 : (cell own.val p.val).val = a p.val := ha.2 _ (by omega)
    have b1 : (cell noise.val p.val).val = b p.val := hb.2 _ (by omega)
    have s1 := abs_lt.1 (sa p.val)
    have s2 := abs_lt.1 (sb p.val)
    unfold groups.copies.Source.part_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    refine spec_bind (vec_index x i (by omega)) fun y hy => ?_
    step as ⟨i1, h1⟩
    refine spec_bind (array_index y i1 (by show _ < 256; omega)) fun i2 h2 => ?_
    have h2 : i2.val = a p.val := by rw [← a1, ← hc, h2, hy, hi, h1]; rfl
    step as ⟨i3, h3⟩
    refine spec_bind (vec_index noise i3 (by omega)) fun y1 hy1 => ?_
    step as ⟨i4, h4⟩
    refine spec_bind (array_index y1 i4 (by show _ < 256; omega)) fun i5 h5 => ?_
    have h5 : i5.val = b p.val := by rw [← b1, h5, hy1, h3, h4]; rfl
    have e0 : (core.num.I32.wrapping_add i2 i5).val = a p.val + b p.val := by rw [add32 _ _ (by rw [abs_lt]; omega), h2, h5]
    have e7 : (UScalar.hcast .I64 up).val = (u * 2 ^ 22 + u / 2 : ℕ) := by
      rw [UScalar.hcast_val_eq, hup]; exact b64 (by rw [abs_lt]; omega)
    have e8 : (core.num.I64.wrapping_add (core.convert.num.FromI64I32.from (core.num.I32.wrapping_add i2 i5)) (UScalar.hcast .I64 up)).val =
        a p.val + b p.val + (u * 2 ^ 22 + u / 2 : ℕ) := by
      have : (core.convert.num.FromI64I32.from (core.num.I32.wrapping_add i2 i5)).val = a p.val + b p.val := by rw [← e0]; simp
      rw [add64 _ _ (by rw [this, e7, abs_lt]; omega), this, e7]
    generalize core.num.I64.wrapping_add _ _ = w at e8
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (IScalar.hcast .U64 w).val = n ∧ (n : ℤ) = w.val := ⟨_, rfl, by
      rw [IScalar.hcast_val_eq]; show ((_ % 2 ^ 64 : ℤ).toNat : ℤ) = _; omega⟩
    have e10 : (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from (IScalar.hcast .U64 w)) inv).val = n * (2 ^ 64 / u + 1) := by
      rw [core.num.U128.wrapping_mul_val_eq, Scalar.size_eq, hinv, ← hn]
      show (IScalar.hcast .U64 w).val * _ % 2 ^ 128 = _
      rw [hn]; exact Nat.mod_eq_of_lt (by rcases hu with rfl | rfl <;> omega)
    step as ⟨i11, h11⟩
    have h11 : i11.val = n / u := by
      rw [h11, e10, Nat.shiftRight_eq_div_pow]
      have := Nat.div_add_mod n u
      have := Nat.mod_lt n (show 0 < u by omega)
      refine Nat.div_eq_of_lt_le ?_ ?_ <;> rcases hu with rfl | rfl <;> omega
    have e12 : (UScalar.hcast .I32 i11).val = (n / u : ℕ) := by
      rw [UScalar.hcast_val_eq, h11]; exact b32 (by rw [abs_lt]; rcases hu with rfl | rfl <;> omega)
    step as ⟨i13, h13⟩
    have h13 : i13.val = 2 ^ 22 := by rw [h13, show I32.size = 4294967296 by simp [I32.size, I32.numBits]]; decide
    step as ⟨i15, h15⟩
    refine spec_bind (vec_mut x i15 (by omega)) fun ⟨z, back⟩ ⟨hz, hback⟩ => ?_
    dsimp only at hz hback ⊢
    step as ⟨i16, h16⟩
    step as ⟨z', hz'⟩
    refine ⟨_, _, i16, ?_, h16, by rw [hback, hz', hz, h15], rfl⟩
    rw [sub32 _ _ (by rw [e12, h13, abs_lt]; rcases hu with rfl | rfl <;> omega), e12, h13]
    rcases hu with rfl | rfl <;> omega
  · rintro it it' x en hl h -
    unfold groups.copies.Source.part_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl.trans la, fun p hp => h p (by omega)⟩
theorem part_call {x i s k} (h : Knows x i s k) (secret : Array U8 64#usize) : groups.copies.Source.part x i s secret
    ⦃ (Option.Rel (fun r y => Holds 15 r.val y ∧ Within 3840 (2 ^ 15) y) · (k.part (bytes secret.val))) ⦄ := by
  have := @usize_big
  have c := h.source.cls
  have n := c.three.nums
  have hi := h.party
  have hm : m k.ρ = 7 ∨ m k.ρ = 9 := by omega
  unfold groups.copies.Source.part
  simp only [lift, bind_tc_ok, wipe.Wiped.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (class_polys c) fun polys hp => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun own lo => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun noise ln => ?_
  refine spec_bind (hx_spec _ "centre" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (h0.part _ (by simp)) fun x1 h1 => spec_bind (one_shl i (by omega)) fun b hb => ?_
  refine spec_bind (Deal.named_spec b) fun a ha => spec_bind (h1.part _ (by simp)) fun x2 h2 => ?_
  refine spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_bind h3.stream fun d hd => spec_bind (class_m c) fun i6 h6 => ?_
  obtain ⟨sh, e1, e2⟩ := h.source.noise
  obtain ⟨lt, e1⟩ := List.getElem?_eq_some_iff.1 e1
  step as ⟨sh', hs⟩
  obtain rfl : sh' = sh := by rw [hs, ← e1]; simp only [h6]
  refine spec_bind (class_l c) fun l hl => ?_
  simp only [List.nil_append, List.cons_append, Array.val_to_slice, h.source.names.2, ha, hb, hi.1] at hd
  refine spec_bind (sample_spec c.three (v := (8192 * m k.ρ ^ 2, 8192 * m k.ρ ^ 2)) e2 l hl hd _ (by show noise.val.length = 15; omega))
    fun ⟨good, s6⟩ ⟨g1, g2, g3⟩ => ?_
  refine spec_bind (one_shl i (by omega)) fun b1 hb1 => spec_bind (one_shl i (by omega)) fun b2 hb2 => ?_
  rw [hi.1] at hb1 hb2
  have sz : size (2 ^ k.i) = 1 := size_pow (by omega)
  refine spec_bind (copy_spec h b1 b2 (by rw [hb1, sz]; omega) (by
    rw [hb2, sz, Nat.testBit_two_pow_self]; exact ⟨Nat.pow_lt_pow_right (by norm_num) hi.2, rfl, by omega⟩) _
    (by show own.val.length = 15; omega)) fun ⟨fine, s8⟩ ⟨f1, f2, f3⟩ => ?_
  rw [hb1, hb2] at f2 f3
  show (if fine = true then _ else _) ⦃ _ ⦄
  unfold Seeds.part
  rcases e3 : k.copy (2 ^ k.i) (2 ^ k.i) with _ | y
  · have : ¬ fine = true := by rw [f2, e3]; simp
    rw [if_neg this, spec_ok]
    cases sample k.ρ _ _ <;> exact .none
  rw [if_pos (by rw [f2, e3]; rfl)]
  rcases e4 : sample k.ρ (8192 * m k.ρ ^ 2, 8192 * m k.ρ ^ 2) (Hx "centre" [k.salt, le 8 (2 ^ k.i), bytes secret.val]) with _ | z
  · have : ¬ good = true := by rw [g2, e4]; simp
    rw [if_neg this, spec_ok]
    exact .none
  rw [if_pos (by rw [g2, e4]; rfl)]
  have sy : Small y := by
    have := c.three.fits.1 1 (by simp; omega)
    rw [Seeds.copy, sz] at e3
    exact sample_lt this e3
  have sz' : Small z := sample_lt c.three.fits.2 e4
  refine spec_bind (class_m c) fun i10 h10 => ?_
  have g5 : groups.class.GRID.val = 5 := by unfold groups.class.GRID; rfl
  have c10 := usize_cast_u64 i10
  step as ⟨unit, hu⟩
  have hu : unit.val = 32 * m k.ρ := by
    rw [hu, c10, h10, g5, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]; omega
  step as ⟨i12, h12⟩
  have h12 : i12.val = 32 * m k.ρ * 2 ^ 22 := by
    rw [h12, hu, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
  step as ⟨i13, h13⟩
  have b12 : i12.val < 2 ^ 32 ∧ i13.val < 2 ^ 32 := by omega
  step as ⟨up, hup⟩
  step as ⟨i14, h14⟩
  have h14 : i14.val = 2 ^ 64 := by rw [h14]; simp [U128.size, U128.numBits]
  have c15 : (core.convert.num.FromU128U64.from unit).val = 32 * m k.ρ := hu
  refine spec_bind (ceil_spec _ _ (by omega) h14.le) fun inv hinv => ?_
  step as ⟨i16, h16⟩
  refine spec_bind (Deal.part_loop _ _ (f3 y e3) (g3 z e4) sy sz' (32 * m k.ρ) (by omega) i16 (by omega) up (by rw [hup, h12, h13, hu])
    inv (by rw [hinv, h14, c15]; rcases hm with e | e <;> rw [e] <;> norm_num)) fun r hr => (spec_ok _).2 (.some ⟨?_, fun p _ => ?_⟩)
  · refine hr.congr fun p _ => ?_
    rcases hm with e | e <;> rw [e] <;> norm_num
  · have := abs_lt.1 (sy p); have := abs_lt.1 (sz' p)
    rw [abs_le]
    rcases hm with e | e <;> simp only [e] <;> omega
end Refine.RimeEarned.Groups
