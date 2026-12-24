import Nunatak.Engine.Proof.Facts.Bridge
import Nunatak.Engine.Proof.Adder.Relations
/-! # Indices: low and top parts, and the bits that the adder reads -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit carries aBits dealtValue firstProducts maskAt prodAt carryAt)

/-! ## Split -/

theorem index_split (k b : ℕ) (x : ZMod (k * q)) :
    index k b x = 2 ^ b * lowOf k x / q + 2 ^ b * topOf k x ∧ 2 ^ b * lowOf k x / q < 2 ^ b := by
  have hq : 0 < q := by norm_num
  refine ⟨?_, ?_⟩
  · unfold index lowOf topOf
    conv_lhs => rw [← Nat.mod_add_div x.val q]
    rw [mul_add, show 2 ^ b * (q * (x.val / q)) = q * (2 ^ b * (x.val / q)) by ring, Nat.add_mul_div_left _ _ hq]
  · unfold lowOf
    rw [Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by positivity)

theorem split_equiv (k : ℕ) (hk : 0 < k) :
    ∃ e : ZMod (k * q) ≃ Fin q × Fin k, ∀ x, ((e x).1 : ℕ) = lowOf k x ∧ ((e x).2 : ℕ) = topOf k x := by
  haveI : NeZero (k * q) := ⟨by positivity⟩
  have hq : 0 < q := by norm_num
  refine ⟨{ toFun := fun x => (⟨x.val % q, Nat.mod_lt _ hq⟩,
                ⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).2 (ZMod.val_lt x)⟩)
            invFun := fun p => ((p.1.val + q * p.2.val : ℕ) : ZMod (k * q))
            left_inv := fun x => by
              simp only
              rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
            right_inv := fun p => by
              have hlt : p.1.val + q * p.2.val < k * q := by
                have := p.1.isLt; have := p.2.isLt; nlinarith
              have hv : ((p.1.val + q * p.2.val : ℕ) : ZMod (k * q)).val = p.1.val + q * p.2.val :=
                ZMod.val_natCast_of_lt hlt
              ext
              · simp only [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
              · simp only [hv, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt p.1.isLt, zero_add] }, fun x => ⟨rfl, rfl⟩⟩

theorem split : Split := ⟨index_split, fun k hk => split_equiv k (by rcases hk with rfl | rfl <;> norm_num)⟩

/-! ## Low bits -/

theorem bit_eq_iff (x y i : ℕ) : bit x i = bit y i ↔ x.testBit i = y.testBit i := by
  unfold bit
  rw [ZMod.natCast_eq_natCast_iff', Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hx := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  have hy := Nat.mod_two_eq_zero_or_one (y / 2 ^ i)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

theorem lowEq_iff (n x y : ℕ) : LowEq n x y ↔ x % 2 ^ n = y % 2 ^ n := by
  unfold LowEq
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi, (bit_eq_iff x y i).1 (h i hi)]
    · simp [hi]
  · intro h i hi
    rw [bit_eq_iff]
    have := congrArg (fun z => z.testBit i) h
    simpa [Nat.testBit_mod_two_pow, hi] using this

theorem low_add (lo b n v : ℕ) (hlo : lo < 2 ^ b) (hbn : b ≤ n) :
    (lo + 2 ^ b * v) % 2 ^ n = lo + 2 ^ b * (v % 2 ^ (n - b)) := by
  have hn : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  have hm : 0 < 2 ^ (n - b) := by positivity
  have hlt : lo + 2 ^ b * (v % 2 ^ (n - b)) < 2 ^ n := by
    have h1 : v % 2 ^ (n - b) + 1 ≤ 2 ^ (n - b) := Nat.mod_lt _ hm
    rw [hn]
    calc lo + 2 ^ b * (v % 2 ^ (n - b)) < 2 ^ b + 2 ^ b * (v % 2 ^ (n - b)) := by omega
      _ = 2 ^ b * (v % 2 ^ (n - b) + 1) := by ring
      _ ≤ 2 ^ b * 2 ^ (n - b) := Nat.mul_le_mul_left _ h1
  conv_lhs => rw [← Nat.mod_add_div v (2 ^ (n - b))]
  rw [show lo + 2 ^ b * (v % 2 ^ (n - b) + 2 ^ (n - b) * (v / 2 ^ (n - b))) =
      (lo + 2 ^ b * (v % 2 ^ (n - b))) + 2 ^ n * (v / 2 ^ (n - b)) by rw [hn]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem commitIndex_low (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (P : AttemptPiece) (eta : Eta)
    (i : Fin (Side.coords .commit)) (hK : K ≠ 2) :
    LowEq 18 (commitIndex A K g x P eta i) (2 ^ 14 * lowOf 16 (commitPoint A K g x P i) / q +
      2 ^ 14 * ((topOf 16 (commitPoint A K g x P i) + (eta i).val) % 16)) := by
  rw [lowEq_iff]
  obtain ⟨hs, hlo⟩ := index_split 16 14 (commitPoint A K g x P i)
  unfold commitIndex
  rw [if_neg hK, hs]
  set lo := 2 ^ 14 * lowOf 16 (commitPoint A K g x P i) / q
  set al := topOf 16 (commitPoint A K g x P i)
  rw [show lo + 2 ^ 14 * al + 2 ^ 14 * (eta i).val = lo + 2 ^ 14 * (al + (eta i).val) by ring,
    low_add lo 14 18 _ hlo (by norm_num)]
  have hlt : lo + 2 ^ 14 * ((al + (eta i).val) % 16) < 2 ^ 18 := by
    have := Nat.mod_lt (al + (eta i).val) (show 0 < 16 by norm_num)
    have : lo + 2 ^ 14 * ((al + (eta i).val) % 16) < 2 ^ 14 + 2 ^ 14 * 15 + 1 := by omega
    norm_num at this ⊢; omega
  rw [Nat.mod_eq_of_lt hlt]
  norm_num

theorem shift16 (α : ℕ) (η : ZMod 16) : (α + η.val) % 16 = ((α : ZMod 16) + η).val := by
  rw [ZMod.val_add, ZMod.val_natCast]
  omega

/-! ## The adder reads low bits -/

theorem carries_congr (x x' y y' : ℕ → Bit) (n : ℕ) (hx : ∀ i < n, x i = x' i) (hy : ∀ i < n, y i = y' i) :
    ∀ i ≤ n, carries x y i = carries x' y' i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [carries]
    rw [hx i (by omega), hy i (by omega), carries_congr x x' y y' n hx hy i (by omega)]

theorem dealt_low (S : Nunatak.Adder.Shape) (iA iA' iB iB' : ℕ) (sA sB : Nunatak.Adder.Seed S.n)
    (hS : S.Ok) (hA : LowEq S.n iA iA') (hB : LowEq S.n iB iB') :
    Engine.Adder.dealt S iA iB sA sB = Engine.Adder.dealt S iA' iB' sA sB := by
  have hc : ∀ i ≤ S.n, carries (bit iA) (bit iB) i = carries (bit iA') (bit iB') i :=
    carries_congr _ _ _ _ S.n hA hB
  have ha : ∀ i < S.n, aBits iA iB i = aBits iA' iB' i := by
    intro i hi; simp only [aBits]; rw [hA i hi, hB i hi, hc i hi.le]
  have hw := hS.1; have hwb := hS.2.1; have hbn := hS.2.2
  funext l
  unfold Engine.Adder.dealt
  split_ifs with hd
  · congr 1
    cases l with
    | carry i => simp only [dealtValue]; exact hc i i.isLt.le
    | first j =>
      simp only [dealtValue, firstProducts]
      simp only [Nunatak.Adder.Dealt, Nunatak.Adder.firstCount] at hd
      rcases hw with hw | hw
      · rw [hw] at hd
        have hj : j.val = 0 := by norm_num at hd; omega
        simp only [hj]; rw [ha 0 (by omega), ha 1 (by omega)]
      · rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega)]
    | mask i => rfl
    | prod i => simp only [dealtValue]; rw [ha i i.isLt]
  · rfl

section Locals
variable {n : ℕ}

theorem local_a (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot n → Bit) (one : Bit) (i : ℕ)
    (h : own i = own' i) : (⟨own, half, one⟩ : Local n).a i = (⟨own', half, one⟩ : Local n).a i := by
  simp [Local.a, h]

end Locals
end Nunatak.Engine.Facts
