import Graupel.Proof.RealWitSpec
import Graupel.Proof.UpElseWitSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Instance
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Two.Actual.Wit
open Classical Finset Function Graupel.Proof.Actual Graupel.Proof.Actual.Wit
open Graupel (chance)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up (modulus)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up.Sums.Wit (near)
open Graupel (RQ)

def wrapped (d : NoiseDraw) (m : ℕ) (x : ZQ) : tableSampler.W d :=
  ⟨(m * (x.val / realQ - 1), (x.val * (m * 2 ^ NoiseDraw.bits d) / Q : ℕ) - m * 2 ^ NoiseDraw.bits d), by
    have := cut_near (NoiseDraw.bits d) m x
    rwa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast m, mul_sub, mul_sub, mul_one,
      mul_comm (m : ℝ) (2 ^ _), sub_sub_sub_cancel_right]⟩
def clear (r : ℝ) : RQ × RQ := (algebraMap ZQ RQ (near r) + junk 1 + 1, 0)
def host {E : Engine} {β : Type} (f : Streams → β) (ok : Prop) (l : β → Fin 7 → Challenge → ℝ) (b : β → Fin 7 → Fin 32 → ℝ) :
    Host E where
  Block := β
  eval _ := f
  passes _ := ok
  xs _ _ := 0
  ctL _ y k c := clear (l y k c)
  ctB _ y k g := clear (b y k g)
  ownL _ _ y k c := clear (l y k c)
  ownB _ _ y k g := clear (b y k g)
  cut := wrapped
  mul _ _ _ ct := ct
  aims d k x := by
    have m : (modulus k : ℝ) ≠ 0 := by cases k <;> norm_num [modulus]
    show ZMod.toAddCircle x = ((modulus k * (x.val / realQ - 1) / modulus k : ℝ) : UnitAddCircle)
    rw [mul_div_cancel_left₀ _ m, AddCircle.coe_sub, AddCircle.coe_period, sub_zero, ZMod.toAddCircle_apply,
      show realQ = (Q : ℕ) by norm_num [realQ, Graupel.Q, primes, Fin.prod_univ_succ]]
variable {K : ℕ} (Z : Rejection.Band K) (dS : Fin K → ℂ)
abbrev idle : Host (engine Z dS) := host (fun _ => ()) False 0 0

end Graupel.Proof.Two.Actual.Wit
