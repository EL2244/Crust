import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Bytes
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 600
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {a b m m' x y k : ℕ}

def bitsOf (x : ℕ) : ℕ := x.size
theorem ev_at (k : ℕ) : Ev E v k (sized (k.size + 1)) (.num k) (k.size + 1) := ev_num k _ le_rfl

theorem pack_take {y : Bytes} (h : k ≤ y.length) : pack y % 2 ^ (8 * k) = body (y.take k) ∧ pack y / 2 ^ (8 * k) = pack (y.drop k) := by
  have e : (y.take k).length = k := List.length_take_of_le h
  have := pack_mod (y.take k) (y.drop k); have := pack_div (y.take k) (y.drop k)
  simp_all
end Cost
