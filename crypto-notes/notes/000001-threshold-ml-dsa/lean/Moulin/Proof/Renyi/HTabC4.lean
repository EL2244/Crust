import Moulin.Proof.Renyi.HSpec
import Moulin.Proof.Renyi.HTabMDefs
import Moulin.Proof.Renyi.HTabN
import Moulin.Proof.Renyi.NumTabKron

namespace Moulin.Proof.Renyi.H.Htab
open Moulin.Proof.Renyi.Tab (F2 bconv)

def geoQ (W a n : ℕ) : ℕ := if a = 0 then 1 else (pwF 16 (a * 2 ^ W) n - 1) / (a * 2 ^ W - 1)

def momAcc (W n : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: l, s, acc => momAcc W n l (s + 1) (if c = 0 then acc else acc + c * geoQ W (sqd s T) n)

def momG (W : ℕ) : ℕ := momAcc W 41 Nlit 0 0

def lowOK (W : ℕ) (ub : List (ℕ × ℕ)) (G : ℕ) (j : ℕ) : Bool :=
  let mS := fun i => ((G >>> (W * i)) % 2 ^ W) * 2 ^ i
  let x := bconv mS gEH j
  let y := bconv mS gOH j
  Nat.ble (160 ^ (2 * j) * ((x - y) + (y - x)) ^ 2 * 2 ^ (ub.getD j (0, 0)).2)
    ((ub.getD j (0, 0)).1 * 161 ^ (2 * j) * 2 ^ 34 * V ^ (2 * j) * F2 j)

def lowCtl (W : ℕ) (ub : List (ℕ × ℕ)) : Bool :=
  let G := momG W
  ((List.range 39).all fun j => lowOK W ub G (j + 2)) &&
    !(lowOK W (ub.set 6 ((ub.getD 6 (0, 0)).1, (ub.getD 6 (0, 0)).2 + 1)) G 6)

/-- The sum of `momAcc` without its accumulator. -/
def momSum (W n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: l, s => (if c = 0 then 0 else c * geoQ W (sqd s T) n) + momSum W n l (s + 1)

theorem momAcc_eq_add (W n : ℕ) (l : List ℕ) : ∀ s acc, momAcc W n l s acc = acc + momSum W n l s := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons c l ih =>
    intro s acc
    rw [momAcc, momSum, ih]
    split
    · rw [Nat.zero_add]
    · rw [Nat.add_assoc]

/-- The test `lowCtl` at given packed moments `G`. -/
def lowAt (W : ℕ) (ub : List (ℕ × ℕ)) (G : ℕ) : Bool :=
  ((List.range 39).all fun j => lowOK W ub G (j + 2)) &&
    !(lowOK W (ub.set 6 ((ub.getD 6 (0, 0)).1, (ub.getD 6 (0, 0)).2 + 1)) G 6)

theorem lowCtl_eq (W : ℕ) (ub : List (ℕ × ℕ)) : lowCtl W ub = lowAt W ub (momSum W 41 Nlit 0) :=
  congrArg (lowAt W ub) ((momAcc_eq_add W 41 Nlit 0 0).trans (Nat.zero_add _))

end Moulin.Proof.Renyi.H.Htab

namespace Moulin.Proof.Renyi.H.Htab

set_option maxRecDepth 400000 in
theorem low_ctl : lowCtl 1100 H.ub = true := (lowCtl_eq 1100 H.ub).trans (by decide +kernel)

end Moulin.Proof.Renyi.H.Htab
