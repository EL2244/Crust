import Moulin.Proof.Renyi.HTabAsm6
import Moulin.Proof.Renyi.HTabX1
import Moulin.Proof.Renyi.HTabX2
import Moulin.Proof.Renyi.HTabX3
import Moulin.Proof.Renyi.HTabX4

open Finset

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab Moulin.Proof.Renyi.H.Asm

lemma pt_0 : PtOK (1 / 2) 21514 16 18446744621198799764 18446745168688064160 18446742985490230090 18446741897270972760 1531702160651758069196726164699703947 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_1 : PtOK (3 / 5) 21514 16 18446744689794730054 18446745305879929069 18446742547714044394 18446741021718663409 1655778029789676063999496377432969787 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_2 : PtOK (7 / 10) 18577 16 18446744750350111952 18446745426990697107 18446741850462170980 18446739627215058295 1850316374559364454396775511680173860 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_3 : PtOK (4 / 5) 14672 15 18446744804200399827 18446745534691276964 18446740509800070642 18446736945891278215 2191388934802674482855519328188363692 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_4 : PtOK (17 / 20) 12560 15 18446744828949774610 18446745584190028524 18446739209963256303 18446734346218243385 2483574126109697747236255238613478850 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_5 : PtOK (9 / 10) 10200 15 18446744852400821566 18446745631092124386 18446736699046801285 18446729324386999206 2972014851730157282641912248884528320 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_6 : PtOK (93 / 100) 8567 15 18446744865890093909 18446745658070670221 18446733619526893395 18446723165350159792 3481005693883193732938263760463494822 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_7 : PtOK (19 / 20) 7318 14 18446744874653092987 18446745675596669133 18446729745725409258 18446715417752395753 4032105920761173315993509145696760149 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_8 : PtOK (97 / 100) 5843 14 18446744883238725863 18446745692767935636 18446721602310446648 18446699130938715820 4997242514623650319328027219648082486 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_9 : PtOK (49 / 50) 4960 14 18446744887466704295 18446745701223892872 18446712879712428668 18446681685768055703 5857654659350838305342146447758889220 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_10 : PtOK (99 / 100) 3892 13 18446744891652323520 18446745709595131692 18446693424247025838 18446642774923568941 7426278392837886075609533437289623712 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_11 : PtOK (199 / 200) 3235 13 18446744893729446865 18446745713749378566 18446670727633033989 18446597381848147606 8914119244583641442706689663260790359 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_12 : PtOK (499 / 500) 2768 13 18446744894970746347 18446745716231977640 18446643905004694058 18446543736843768231 10401655181026228869096555281551064919 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

lemma pt_13 : PtOK (1 / 1) 2408 13 18446744895796216947 18446745717882918914 18446611718234210507 18446479363708520554 11944633796394530136900675391569970052 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V, Htab.V]

theorem dbhX_of (hM : SpecMehlerSum) (hN : SpecCounts Nlit) :
    ∀ i < zq.length, ∀ n, ∑ k ∈ range n, law.d rho k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ) := by
  intro i hi n
  have hl : zq.length = 14 := rfl
  rw [hl] at hi
  interval_cases i
  · have h := Xbound hM hN pt_0 mehler_ok_0 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_1 mehler_ok_1 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_2 mehler_ok_2 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_3 mehler_ok_3 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_4 mehler_ok_4 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_5 mehler_ok_5 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_6 mehler_ok_6 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_7 mehler_ok_7 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_8 mehler_ok_8 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_9 mehler_ok_9 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_10 mehler_ok_10 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_11 mehler_ok_11 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_12 mehler_ok_12 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound hM hN pt_13 mehler_ok_13 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h

theorem dbh_of (hM : SpecMehlerSum) (hN : SpecCounts Nlit) (hL : SpecLow) : DBH (law.d rho) where
  d0 := dbh_d0
  d2 := dbh_d2
  odd := dbh_odd
  le := hL
  X := dbhX_of hM hN

end Moulin.Proof.Renyi.H
