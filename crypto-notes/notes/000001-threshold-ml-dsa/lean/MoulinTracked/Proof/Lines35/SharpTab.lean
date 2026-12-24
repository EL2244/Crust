import MoulinTracked.Proof.Lines35.SharpMin
import MoulinTracked.Proof.Lines35.SharpPlain

open Finset
open scoped BigOperators

set_option maxRecDepth 100000

namespace MoulinTracked.Proof.Lines35.Sharp

open MoulinTracked.Proof.Signs35.Names.Tab

def ncL : List ℤ := [6217041839408052473820180, 11222835390242541495449076096, 11222835390242541495449076096, 20276540311802749469901339060608, 10644021160111643778031716288, 19222365581807002359634526467584, 19233517187426654096873015896704, 34756256260777460072563899610064896, 10644021160111643778031716288, 19233517187426654096873015896704, 19222365581807002359634526467584, 34756256260777460072563899610064896, 18999731955375870009180953655936, 34334097240019264792659931663472640, 34334097240019264792659931663472640, 62080223235127297015288102266321018880]
def zeL : List ℕ := [39, 39, 6, 7, 2, 6]
def zpL : List (ℕ × ℕ) := [(1347141, 47), (922369, 63), (771723, 32), (556851, 45), (799257, 21), (1068581, 33)]
def xL : List (ℕ × ℕ) := [(1046321, 82), (149431, 82), (252963, 87), (320421, 104)]
def gL : List (ℕ × ℕ) := [(145323, 79), (332695, 83), (605403, 88), (142139, 92), (611543, 102), (775573, 111), (901771, 120), (1140193, 128), (528637, 133), (103607, 139), (1019321, 145), (712365, 152), (837159, 154), (877307, 160), (1333063, 164), (707273, 166), (458059, 169), (909567, 171), (1028661, 176), (621321, 172), (170391, 176), (386067, 171), (1618261, 182), (861049, 172), (974969, 184)]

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

def xL' (J : ℕ) : ℚ := 19321 / 8 / 6422 ^ 8 * ∑ s0, ∑ s1, ∑ s2, ∑ s3,
  mx J s0 s1 s2 s3 * c4' (2 * J) s0 s1 s2 s3 * nc s0 s1 s2 s3

lemma xL_eq (J : ℕ) : cyc (fun s0 s1 s2 s3 => mx J s0 s1 s2 s3 * c4 (2 * J) s0 s1 s2 s3) = xL' J := by
  have e : ∀ x y : ℚ, (if x = 0 then 0 else x * y) = x * y := fun x y => by split_ifs with h <;> simp [h]
  simp only [cyc, xL', e, c4_eq, nc_eq]

lemma c_zp : ∀ i < 3, ∀ j < 2, zp (2 * (i + 3)) (1 / 2 ^ zeL.getD (2 * i + j) 0) (j + 5) ≤ at1 zpL (2 * i + j) := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Sharp
