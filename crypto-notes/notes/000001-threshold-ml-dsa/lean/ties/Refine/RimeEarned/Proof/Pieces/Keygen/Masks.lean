import Refine.RimeEarned.Proof.Pieces.Base
import Refine.RimeEarned.Proof.Signed
import Refine.Mldsa.Proof.Scalar
/-! # Masks of ten bytes, mod q -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

/-- The k polynomials hold the values Z mod q. -/
def Mods (k : ℕ) (z : List Poly) (Z : ℕ → ℤ) : Prop := z.length = k ∧ ∀ p < 256 * k, (((z[p / 256]!).val[p % 256]!).val : ℤ) = Z p % q
omit [rime_earned.Ext] in section
theorem q_eq : q = 8380417 := rfl
theorem num_succ (l : List U8) (i n : ℕ) (h : i < l.length) : num (bytes l) i (n + 1) = l[i].val + 256 * num (bytes l) (i + 1) n := by
  rw [num, part, List.drop_eq_getElem_cons (by simpa using h), List.take_succ_cons, number_cons]
  simp [bytes, num, part]
theorem or_shift (a b k : ℕ) (h : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem num_ten (l : List U8) (i : ℕ) (h : i + 10 ≤ l.length) : num (bytes l) i 10 = num (bytes l) i 5 + 2 ^ 40 * num (bytes l) (i + 5) 5 := by
  have z (j) : num (bytes l) j 0 = 0 := by simp [num, part, number]
  rw [num_succ l i 9 (by omega), num_succ l _ 8 (by omega), num_succ l _ 7 (by omega), num_succ l _ 6 (by omega), num_succ l _ 5 (by omega),
    num_succ l i 4 (by omega), num_succ l _ 3 (by omega), num_succ l _ 2 (by omega), num_succ l _ 1 (by omega), num_succ l _ 0 (by omega), z]
  simp only [Nat.add_assoc, Nat.reduceAdd]; omega
theorem Mods.red {k z Z} (h : Mods k z Z) {l : ℕ} (hl : l < k) : Red z[l]! := fun j hj => by
  have := h.2 (256 * l + j) (by omega)
  rw [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega, q_eq] at this
  rw [q_eq]; omega
theorem Mods.congr {k z Z Y} (h : Mods k z Z) (e : ∀ p < 256 * k, Z p % q = Y p % q) : Mods k z Y := ⟨h.1, fun p hp => (h.2 p hp).trans (e p hp)⟩
theorem mod_of_cast {r : ℕ} {z : ℤ} (hr : r < q) (h : (r : Fq) = (z : Fq)) : (r : ℤ) = z % q := by
  have := (ZMod.intCast_eq_intCast_iff' (r : ℤ) z q).1 (by simpa using h)
  rw [← this, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
theorem cast_of_mod {r : ℕ} {z : ℤ} (h : (r : ℤ) = z % q) : (r : Fq) = (z : Fq) := by
  have : ((r : ℤ) : Fq) = ((z % q : ℤ) : Fq) := by rw [h]
  rwa [ZMod.intCast_mod, Int.cast_natCast] at this
end
theorem byte_shift (x : U8) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n ≤ 32) :
    (core.convert.num.FromU64U8.from x <<< k : Result U64) ⦃ r => r.val = x.val * 2 ^ n ⦄ := by
  have hx : x.val < 256 := by scalar_tac
  have p : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hn
  step as ⟨r, hr⟩
  rw [hr, hk, Int.toNat_natCast, Nat.shiftLeft_eq, core.convert.num.FromU64U8.from_val_eq, U64.size, U64.numBits]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; nlinarith)
theorem half_spec (b : Slice U8) (i : Usize) (h : i.val + 5 ≤ b.val.length) :
    keygen.half b i ⦃ r => r.val = num (bytes b.val) i.val 5 ∧ r.val < 2 ^ 40 ⦄ := by
  have := b.property
  have z (j) : num (bytes b.val) j 0 = 0 := by simp [num, part, number]
  unfold keygen.half
  simp only [lift, bind_tc_ok]
  step as ⟨a0, e0⟩
  step as ⟨j1, f1⟩
  step as ⟨a1, e1⟩
  refine spec_bind (byte_shift a1 _ 8 rfl (by omega)) fun s1 g1 => ?_
  step as ⟨j2, f2⟩
  step as ⟨a2, e2⟩
  refine spec_bind (byte_shift a2 _ 16 rfl (by omega)) fun s2 g2 => ?_
  step as ⟨j3, f3⟩
  step as ⟨a3, e3⟩
  refine spec_bind (byte_shift a3 _ 24 rfl (by omega)) fun s3 g3 => ?_
  step as ⟨j4, f4⟩
  step as ⟨a4, e4⟩
  refine spec_bind (byte_shift a4 _ 32 rfl (by omega)) fun s4 g4 => ?_
  have b0 : a0.val < 256 := by scalar_tac
  have b1 : a1.val < 256 := by scalar_tac
  have b2 : a2.val < 256 := by scalar_tac
  have b3 : a3.val < 256 := by scalar_tac
  have b4 : a4.val < 256 := by scalar_tac
  rw [spec_ok, UScalar.val_or, UScalar.val_or, UScalar.val_or, UScalar.val_or, g1, g2, g3, g4, core.convert.num.FromU64U8.from_val_eq,
    or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega), or_shift _ _ 32 (by omega),
    num_succ _ _ 4 (by omega), num_succ _ _ 3 (by omega), num_succ _ _ 2 (by omega), num_succ _ _ 1 (by omega), num_succ _ _ 0 (by omega), z]
  simp only [f1, f2, f3, f4] at e1 e2 e3 e4
  simp only [Nat.add_assoc, Nat.reduceAdd, ← e0, ← e1, ← e2, ← e3, ← e4]
  omega
theorem add_mask_spec (b : Slice U8) {c : ℕ} (hc : c ≤ 8) (hb : b.val.length = 2560 * c) (up : Bool) (z : Slice Poly) {Z} (hz : Mods c z.val Z) :
    keygen.add_mask b up z ⦃ r => Mods c r.val fun p => Z p + (if up then 1 else -1) * (num (bytes b.val) (10 * p) 10 : ℤ) ⦄ := by
  have := usize_big
  unfold keygen.add_mask keygen.add_mask_loop
  have lz := hz.1
  step as ⟨n, hn⟩
  replace hn : n.val = 256 * c := by simpa [lz] using hn
  refine index_loop _ (fun k (r : Slice Poly) => Mods c r.val fun p =>
    if p < k then Z p + (if up then 1 else -1) * (num (bytes b.val) (10 * p) 10 : ℤ) else Z p) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro p it it' r hp e h
    have hp : p.val < 256 * c := by omega
    have lr := h.1
    simp only [keygen.add_mask_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    refine spec_bind (half_spec b i1 (by omega)) fun hi2 ⟨e2, l2⟩ => ?_
    refine spec_bind (Mldsa.reduce_spec _ (by omega)) fun i3 e3 => ?_
    step as ⟨i4, h4⟩
    refine spec_bind (half_spec b i4 (by omega)) fun lo ⟨e5, l5⟩ => ?_
    step as ⟨i6, h6⟩
    have e6 : i6.val = 2 ^ 40 := by rw [h6]; simp [U64.size, U64.numBits]
    step as ⟨i7, h7⟩
    have e7 : i7.val = 2 ^ 40 % 8380417 := by rw [h7, e6]
    have l3 : i3.val < 8380417 := by rw [e3]; exact Nat.mod_lt _ (by decide)
    have m8 : i3.val * i7.val < 2 ^ 46 := by rw [e7]; omega
    have e9 : (core.num.U64.wrapping_add lo (core.num.U64.wrapping_mul (core.convert.num.FromU64U32.from i3) i7)).val =
        lo.val + i3.val * i7.val := by
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, core.convert.num.FromU64U32.from_val_eq,
        UScalar.size, UScalarTy.U64_numBits_eq]
      omega
    refine spec_bind (Mldsa.reduce_spec _ (by omega)) fun m em => ?_
    have cm : (m.val : Fq) = ((num (bytes b.val) (10 * p.val) 10 : ℕ) : Fq) := by
      rw [em, e9, e7, e3, num_ten _ _ (by omega), e5, e2, h4, h1, hi, ZMod.natCast_eq_natCast_iff', q_eq]
      generalize num (bytes b.val) (10 * p.val) 5 = s
      generalize num (bytes b.val) (10 * p.val + 5) 5 = t
      omega
    have lm : m.val < q := by rw [em]; exact Nat.mod_lt _ (by decide)
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    refine spec_bind (slice_index r i10 (by omega)) fun a ha => spec_bind (array_index a i11 (by show _ < 256; omega)) fun w hw => ?_
    have ew : (w.val : ℤ) = Z p.val % q := by have := h.2 p.val hp; dsimp only at this; rwa [if_neg (lt_irrefl _), ← h10, ← h11, ← ha, ← hw] at this
    have lw : w.val < q := by rw [q_eq] at ew ⊢; omega
    have new : (if up = true then mldsa.ring.add w m else mldsa.ring.sub w m) ⦃ v =>
        (v.val : ℤ) = (Z p.val + (if up then 1 else -1) * (num (bytes b.val) (10 * p.val) 10 : ℤ)) % q ⦄ := by
      cases up
      · exact spec_mono (Mldsa.sub_spec w m lw lm) fun v hv => mod_of_cast hv.1 (by rw [hv.2, cm, cast_of_mod ew]; simp; ring)
      · exact spec_mono (Mldsa.add_spec w m lw lm) fun v hv => mod_of_cast hv.1 (by rw [hv.2, cm, cast_of_mod ew]; simp)
    refine spec_bind new fun v hv => ?_
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    step as ⟨a1, back, g1, g2⟩
    step as ⟨a2, g3⟩
    refine ⟨_, rfl, by simp [g2, lr], fun s hs => ?_⟩
    rw [g2, Slice.set_val_eq, get_set _ _ _ _ (by omega), h13]
    by_cases c : s = p.val
    · rw [c, if_pos rfl, g3, Mldsa.set_get _ _ _ _ (by show _ < 256; omega), if_pos h14.symm, hv]; simp
    · have old := h.2 s hs
      have : (s < p.val + 1) = (s < p.val) := propext (by omega)
      simp only [this, ← old]
      split_ifs with d
      · rw [g3, Mldsa.set_get _ _ _ _ (by show _ < 256; omega), if_neg (by omega), g1, d, getElem!_pos r.val _ (by omega)]; simp only [h13]
      · rfl
  · intro it it' r e h
    simp only [keygen.add_mask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun p hp => by rw [if_pos (by omega)]⟩
end Refine.RimeEarned.Pieces.Keygen
