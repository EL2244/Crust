import MoulinTracked.Proof.Lines18.SharpMin
import MoulinTracked.Proof.Lines18.SharpPlain

open Finset
open scoped BigOperators

set_option maxRecDepth 100000

namespace MoulinTracked.Proof.Lines18.Sharp

open MoulinTracked.Proof.Signs.Names.Tab

def ncL : List ℤ := [1631977630141904298212848, 2608158868892554141614212480, 2608158868892554141614212480, 4178908254902239382415958913024, 2219802001814481391284461824, 3551988195699466726500369213952, 3558986298604116368564737534464, 5706600707747605126764700147333120, 2219802001814481391284461824, 3558986298604116368564737534464, 3551988195699466726500369213952, 5706600707747605126764700147333120, 3407211991423705212510647675392, 5463449575899752096569261542959104, 5463449575899752096569261542959104, 8777412765755946412927656031295741952]
def zeL : List ℕ := [39, 39, 6, 8, 2, 6]
def zpL : List (ℕ × ℕ) := [(1410331, 49), (241787, 64), (1000863, 34), (372249, 47), (335273, 21), (869511, 35)]
def xL : List (ℕ × ℕ) := [(778449, 84), (286557, 85), (620587, 90), (804789, 107)]
def gL : List (ℕ × ℕ) := [(864947, 84), (1276273, 87), (734425, 90), (350291, 95), (399847, 103), (164409, 110), (732141, 121), (1272623, 130), (340223, 136), (51891, 141), (1010261, 151), (1106427, 157), (194821, 160), (203589, 163), (324135, 170), (629103, 171), (1320059, 180), (1433445, 177), (567321, 185), (903167, 179), (634191, 190), (823583, 180), (718449, 193), (544043, 181), (199851, 193)]

def zt (h L : ℕ) : ℚ :=
  if (L = 5 ∨ L = 6) ∧ 3 ≤ h ∧ h ≤ 5 then at1 zpL (2 * (h - 3) + (L - 5)) else Zq (2 * h) L / zq (2 * h) ^ (2 * h)
def xq (J : ℕ) : ℚ := if J ≤ 5 then at1 xL (J - 2) else bo (2 * J) 4 * zt J 4
def gS (K : ℕ) : ℚ := at1 gL ((K - 4) / 2)

def nc (s0 s1 s2 s3 : Bool) : ℤ := ncL.getD (8 * s0.toNat + 4 * s1.toNat + 2 * s2.toNat + s3.toNat) 0

lemma c_nc0 : ∀ s2 s3, Ncyc false false s2 s3 = nc false false s2 s3 := by decide +kernel
lemma c_nc1 : ∀ s2 s3, Ncyc false true s2 s3 = nc false true s2 s3 := by decide +kernel
lemma c_nc2 : ∀ s2 s3, Ncyc true false s2 s3 = nc true false s2 s3 := by decide +kernel
lemma c_nc3 : ∀ s2 s3, Ncyc true true s2 s3 = nc true true s2 s3 := by decide +kernel

lemma nc_eq (s0 s1 s2 s3 : Bool) : Ncyc s0 s1 s2 s3 = nc s0 s1 s2 s3 := by
  cases s0 <;> cases s1
  exacts [c_nc0 _ _, c_nc1 _ _, c_nc2 _ _, c_nc3 _ _]

def c4' (K : ℕ) (s0 s1 s2 s3 : Bool) : ℚ := ∑ i ∈ range (K + 1), if m2 s0 s1 i = 0 then 0 else m2 s0 s1 i *
  ∑ j ∈ range (K + 1), if m2 s1 s2 j = 0 then 0 else m2 s1 s2 j *
    ∑ k ∈ range (K + 1), if i + j + k ≤ K then m2 s2 s3 k * m2 s3 s0 (K - (i + j + k)) else 0

lemma c4_eq (K : ℕ) (s0 s1 s2 s3 : Bool) : c4 K s0 s1 s2 s3 = c4' K s0 s1 s2 s3 := by
  have e : ∀ x y : ℚ, (if x = 0 then 0 else x * y) = x * y := fun x y => by split_ifs with h <;> simp [h]
  simp only [c4, c4', e]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring

def xL' (J : ℕ) : ℚ := 37249 / 8 / 7102 ^ 8 * ∑ s0, ∑ s1, ∑ s2, ∑ s3,
  mx J s0 s1 s2 s3 * c4' (2 * J) s0 s1 s2 s3 * nc s0 s1 s2 s3

lemma xL_eq (J : ℕ) : cyc (fun s0 s1 s2 s3 => mx J s0 s1 s2 s3 * c4 (2 * J) s0 s1 s2 s3) = xL' J := by
  have e : ∀ x y : ℚ, (if x = 0 then 0 else x * y) = x * y := fun x y => by split_ifs with h <;> simp [h]
  simp only [cyc, xL', e, c4_eq, nc_eq]

lemma c_zp : ∀ i < 3, ∀ j < 2, zp (2 * (i + 3)) (1 / 2 ^ zeL.getD (2 * i + j) 0) (j + 5) ≤ at1 zpL (2 * i + j) := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Sharp
