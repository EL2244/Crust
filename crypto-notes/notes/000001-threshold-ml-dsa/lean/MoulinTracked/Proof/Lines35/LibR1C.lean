import MoulinTracked.Proof.Lines35.LibLinesP
import MoulinTracked.Proof.Lines35.LibR1A
import Moulin.Proof.Renyi.NumL4Base

open MeasureTheory Finset
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

def lowList : List ℤ := 40 :: (List.range 93).map fun x => if x < 4 then 1 else 0
def highList (τ : ℕ) : List ℤ := 21 :: (List.range 93).map fun x => if x < 4 then 0 else weightOf τ x

def mLow : List ℤ := [19807040628566084398385987584, 0, 31770493168219999375011124084736, 0, 51467406650891256344142085577768960, 0, 84191025389187957640353456107024285696, 0, 139036400719175345695584319704791703879680, 0, 231744503691481236283221231287090919879213056, 0, 389748830119813463690548758377846953650579046400]
def mH0 : List ℤ := [19807040628566084398385987584, 0, 127200814916651394006434812264448, 0, 2426483537631667134710126414196113408, 0, 76399116999421961746343443711101331570688, 0, 3335564159530632264043405680904291237492686848, 0, 185478688786114640012462868912842077148842953801728, 0, 12488702503123726253153513240220697937432972496667148288]
def mH1 : List ℤ := [19807040628566084398385987584, 0, 127200814916651394006434812264448, 0, 2426485439107567477054228659250921472, 0, 76399281610190654383072375065496065671168, 0, 3335577250113795473058791234582975394068037632, 0, 185479785832075129967142081303615349489305688997888, 0, 12488801875883084113549636653167973029068354155752456192]
def mH2 : List ℤ := [19807040628566084398385987584, 0, 127200814916651394006434812264448, 0, 2426485439107567477054228659250921472, 0, 76399281610190654383072375065496065671168, 0, 3335577250113795473058791234582975394068037632, 0, 185479785832075129967142081303615349489305688997888, 0, 12488801875883084113549636653167973029068354155752456192]

theorem mLow_eq : momVec 12 lowList = mLow := by decide +kernel
theorem mH0_eq : momVec 12 (highList 0) = mH0 := by decide +kernel
theorem mH1_eq : momVec 12 (highList 1) = mH1 := by decide +kernel
theorem mH2_eq : momVec 12 (highList 2) = mH2 := by decide +kernel

def mH (τ : ℕ) : List ℤ := if τ = 0 then mH0 else if τ = 1 then mH1 else mH2

def Etq (τ i : ℕ) : ℚ := ((mLow.getD i 0 * (mH τ).getD i 0 : ℤ) : ℚ) / (2 ^ 188 * 2 ^ i)

def hc (k i : ℕ) : ℤ := if Even (k + i) then (-1) ^ ((k - i) / 2) * ((k - i - 1)‼ : ℤ) * (k.choose i : ℤ) else 0

def eHeq (τ k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun i => if i % 2 = 0 then (hc k i : ℚ) * Etq τ i / 2575222 ^ (i / 2) else 0).sum

lemma aRK_one (d : ℕ → ℝ) (K : ℕ) : aRK d 1 K = d K ^ 2 := by
  rw [Num.L4.aRK_succ]
  rw [sum_eq_single K (fun k hk hkK => by rw [Num.L4.aRK_zero, if_neg (by simp at hk; omega), mul_zero])
    (fun h => absurd (mem_range.2 (Nat.lt_succ_self K)) h)]
  rw [Num.L4.aRK_zero, if_pos (Nat.sub_self K), mul_one]

def K1V : Finset ℕ := {4, 6, 8, 10, 12}

end MoulinTracked.Proof.Signs35.R1
