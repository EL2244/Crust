import MoulinTracked.Proof.Signs.LinesP
import MoulinTracked.Proof.Signs.R1A
import Moulin.Proof.Renyi.NumL4Base

open MeasureTheory Finset
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

def lowList : List ℤ := 40 :: (List.range 97).map fun x => if x < 4 then 1 else 0
def highList (τ : ℕ) : List ℤ := 22 :: (List.range 97).map fun x => if x < 4 then 0 else weightOf τ x

def mLow : List ℤ := [316912650057057350374175801344, 0, 508327890691519990000177985355776, 0, 823478506414260101506273369244303360, 0, 1347056406227007322245655297712388571136, 0, 2224582411506805531129349115276667262074880, 0, 3707912059063699780531539700593454718067408896, 0, 6235981281917015419048780134045551258409264742400]
def mH0 : List ℤ := [316912650057057350374175801344, 0, 2250713640705221302357396541145088, 0, 47480824251908107056780565032013398016, 0, 1653259811630049107601534093273662979309568, 0, 79824629655434414617783386950762310262394454016, 0, 4908869816718647003205046296300194526877326977794048, 0, 365537662234476895825575798808495452554152135483841314816]
def mH1 : List ℤ := [316912650057057350374175801344, 0, 2250713640705221302357396541145088, 0, 47480816646004505687404156051794165760, 0, 1653238703041843263184880014561029891555328, 0, 79820612749067571382889278325352969671047905280, 0, 4908254016334718022816070599191910004836402586451968, 0, 365445976073681521300857831920276421562015114987778867200]
def mH2 : List ℤ := [316912650057057350374175801344, 0, 2250713640705221302357396541145088, 0, 47480809040100904318027747071574933504, 0, 1653246260800074835893136325935474407374848, 0, 79822161495945072821062941691176990185592193024, 0, 4908497788159238442406333132208972826155673670647808, 0, 365482809789181792947156499735008917004413353962130898944]

theorem mLow_eq : momVec 12 lowList = mLow := by decide +kernel
theorem mH0_eq : momVec 12 (highList 0) = mH0 := by decide +kernel
theorem mH1_eq : momVec 12 (highList 1) = mH1 := by decide +kernel
theorem mH2_eq : momVec 12 (highList 2) = mH2 := by decide +kernel

def mH (τ : ℕ) : List ℤ := if τ = 0 then mH0 else if τ = 1 then mH1 else mH2

def Etq (τ i : ℕ) : ℚ := ((mLow.getD i 0 * (mH τ).getD i 0 : ℤ) : ℚ) / (2 ^ 196 * 2 ^ i)

def hc (k i : ℕ) : ℤ := if Even (k + i) then (-1) ^ ((k - i) / 2) * ((k - i - 1)‼ : ℤ) * (k.choose i : ℤ) else 0

def eHeq (τ k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun i => if i % 2 = 0 then (hc k i : ℚ) * Etq τ i / 2847902 ^ (i / 2) else 0).sum

lemma aRK_one (d : ℕ → ℝ) (K : ℕ) : aRK d 1 K = d K ^ 2 := by
  rw [Num.L4.aRK_succ]
  rw [sum_eq_single K (fun k hk hkK => by rw [Num.L4.aRK_zero, if_neg (by simp at hk; omega), mul_zero])
    (fun h => absurd (mem_range.2 (Nat.lt_succ_self K)) h)]
  rw [Num.L4.aRK_zero, if_pos (Nat.sub_self K), mul_one]

def K1V : Finset ℕ := {4, 6, 8, 10, 12}

end MoulinTracked.Proof.Signs.R1
