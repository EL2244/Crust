import Moulin.Proof.Renyi.NumKap
import Moulin.Proof.Renyi.NumKapNu

open MeasureTheory ProbabilityTheory Finset
open scoped Nat

namespace Moulin.Proof.Renyi.Num.Kap

def L6 : List ℕ := [1, 0, 7680, 655360, 58982400, 3422552064, 101334384640]
def L12 : List ℕ := [1, 0, 33792, 7208960, 1946419200, 451776872448, 93632971407360, 16797170418057216, 2531379163630141440, 307126143182018969600, 28090978129060797874176, 1720156137677642992189440, 52855010172224049189486592]
def L30 : List ℕ := [1, 0, 55680, 16629760, 6735052800, 2540282314752, 940153503744000, 337315336342732800, 116918974047426969600, 39010118957977829376000, 12488072017819359730728960, 3823546768382076295053312000, 1116113351368033065663410995200, 309589794281585849755769398886400, 81316102880433620275164648308736000, 20147706066745452534085797795342581760, 4689360782548159371097620628704854016000, 1020484669630983585301770504589235611238400, 206537618922522215463119481910769188916428800, 38640581519969908256412983311539798609494016000, 6635188210604715428095494148007672138303998525440, 1036983888654107889435994098983382438428308144128000, 146012574885281299063004829450490767129112085948006400, 18292532799773408542194074841252732729918909647211724800, 2007007609541416531515648142023673222127191111803863040000, 188899447548600221317395546622764711797483695194380427067392, 14827146319916903158300430081188474183382146317618757238784000, 931702002298746052666090676090811063087016656748712071801077760, 43937867561663115982371534886371308360944591567506902006177464320, 1382202637000537547884567341290566730615764925409282588575111577600, 21753003922134505996997545309657800598203891361039629600414440095744]

theorem chk6 : chk 3 16 129 24 L6 = true := by decide +kernel
theorem chk12 : chk 6 16 273 97 L12 = true := by decide +kernel
theorem chk30 : chk 15 8 363 610 L30 = true := by decide +kernel

lemma sum_w : ∑ m ∈ Icc 2 31, 1 / (2 : ℝ) ^ (m - 1) ≤ 1 := by
  have : ∑ m ∈ Icc 2 31, 1 / (2 : ℚ) ^ (m - 1) ≤ 1 := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).2 this
  push_cast at h
  exact h

lemma k2_nonneg {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : (0 : ℝ) ≤ (k2 (2 * q) m : ℚ) := by
  unfold k2
  split_ifs with h0 h1
  · simp
  · have : (0 : ℚ) ≤ k1 (2 * q) := by unfold k1; split_ifs <;> norm_num
    exact_mod_cast this
  · have t := theta_pos m
    have v := nu2_pos (2 * q) m (by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (0 : ℝ) ≤ 2 * q - 1 := by linarith
    push_cast
    positivity

theorem l3hyp {q D n K : ℕ} {L : List ℕ} (hq : 1 ≤ q) (hD : 0 < D) (hn : 0 < n)
    (hc : chk q D n K L = true) (hν : NuOK (2 * q)) (hK : (K : ℚ) / 2 = k1 (2 * q)) :
    L3Hyp q 31 (fun m => √((nu2 (2 * q) m : ℚ) : ℝ)) (fun m => 1 / (2 : ℝ) ^ (m - 1))
      (fun m => ((theta m : ℚ) : ℝ)) (fun m => √((k2 (2 * q) m : ℚ) : ℝ)) where
  q_pos := hq
  M_pos := by norm_num
  κ_zero := by simp [k2]
  w_pos := fun m _ => by positivity
  θ_pos := fun m _ => theta_pos m
  ν_pos := fun m hm => Real.sqrt_pos.2 (nu2_pos _ m (mem_Icc.1 hm).1)
  ν_ge := fun m hm => by
    have a := hν m (mem_Icc.1 hm).1
    push_cast at a
    exact Real.le_sqrt_of_sq_le a
  w_sum := sum_w
  κ_ge := fun m hm => by
    have hm2 := (mem_Icc.1 hm).1
    rw [Real.sq_sqrt (k2_nonneg hq m), Real.sq_sqrt (nu2_pos _ m hm2).le, k2, if_neg (by omega),
      if_neg (by omega)]
    push_cast
    exact le_of_eq (by field_simp)
  κ_one := fun A => by
    have H := chk_sound hq hD hn hc hν A
    have e : ((k2 (2 * q) 1 : ℚ) : ℝ) = K / 2 := by
      rw [k2, if_neg one_ne_zero, if_pos rfl, ← hK]; push_cast; rfl
    rw [Real.sq_sqrt (k2_nonneg hq 1), e]
    refine le_trans (le_of_eq ?_) H
    congr 1
    exact sum_congr rfl fun m hm => by rw [Real.sq_sqrt (nu2_pos _ m (mem_Icc.1 hm).1).le]

lemma even_of {ι : Type} [Fintype ι] [DecidableEq ι] (hT : EvenTensorSpec) {q D n K : ℕ} {L : List ℕ}
    (hq : 1 ≤ q) (hD : 0 < D) (hn : 0 < n) (hc : chk q D n K L = true) (hν : NuOK (2 * q))
    (hK : (K : ℚ) / 2 = k1 (2 * q)) : EvenBound ι (2 * q) (fun m => (k2 (2 * q) m : ℝ)) 31 := by
  intro s a hs
  have H := hT q 31 _ _ _ _ (l3hyp hq hD hn hc hν hK) ι s hs a
  simp only [Real.sq_sqrt (k2_nonneg hq _)] at H
  push_cast
  exact H

end Moulin.Proof.Renyi.Num.Kap

namespace Moulin.Proof.Renyi.Num
open Moulin.Proof.Renyi.Num.Kap

theorem even3 (ι : Type) [Fintype ι] [DecidableEq ι] (hT : EvenTensorSpec) : Even3 ι := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact even_of hT (q := 3) (by norm_num) (by norm_num) (by norm_num) chk6 nuOK_all.1
      (by norm_num [k1])
  · exact even_of hT (q := 6) (by norm_num) (by norm_num) (by norm_num) chk12 nuOK_all.2.1
      (by norm_num [k1])
  · exact even_of hT (q := 15) (by norm_num) (by norm_num) (by norm_num) chk30 nuOK_all.2.2
      (by norm_num [k1])

end Moulin.Proof.Renyi.Num
