import Prog.Proof.Rep
import Prog.Code.Pick
/-! The score of Pick: one term, and two rows. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

/-- The term of the score for x = a + 512. -/
def tm (x : Nat) : Nat := (181 - (if x % 1024 < 512 then x % 1024 else 1024 - x % 1024)) ^ 2
def tmCode (t : Nat) : Nat :=
  let m := (0 + 65536 - t / 2 ^ 15) % 65536
  let a := ((t ^^^ m) + 65536 - m) % 65536 / 2 ^ 6
  let d := (181 + 65536 - a) % 65536
  d &&& (d / 2 ^ 15 + 65536 - 1) % 65536
theorem tmCode_eq : ∀ r, r < 1024 → tmCode (r * 64) = 181 - (if r < 512 then r else 1024 - r) := by decide +kernel
theorem tm_mod (x : Nat) : tm (x % 65536) = tm x := by
  unfold tm; rw [show x % 65536 % 1024 = x % 1024 by omega]
theorem tm_score (x : Nat) (a : Int) (h : (x : Int) % 1024 = (a + 512) % 1024) : (tm x : Int) = Sig.Pack.scoreTerm a := by
  unfold tm Sig.Pack.scoreTerm Sig.cmod
  rw [Int.natCast_pow]
  congr 1
  split <;> split <;> omega

theorem term.spec (x : Nat) (h : x < 65536) : term.Does O [x] [] fun r _ => r = tm x ∧ r ≤ 32761 := by
  vc_start
  vc
  all_goals
    have e : f = 181 - (if x % 1024 < 512 then x % 1024 else 1024 - x % 1024) := by
      rw [← tmCode_eq _ (Nat.mod_lt _ (by decide)), show x % 1024 * 64 = t by omega, hf, hd, ha, hm]; rfl
    have l : f * f ≤ 181 * 181 := Nat.mul_le_mul (by omega) (by omega)
  · exact ⟨by rw [tm, ← e, Nat.pow_two], l⟩
  · omega

/-- The terms of two rows at place j. -/
def g3 (b e : Vec) (j : Nat) : Nat :=
  tm (rd b j + rd e j) + tm (rd b (256 + j) + rd e (768 + j))
theorem half.spec (b e : Vec) (hb : b.size = 512) (he : e.size = 1024) (bb : Bnd b 65536) (be : Bnd e 65536) :
    half.Does O [] [b, e] fun r _ => r = Num.sumN 256 (g3 b e) ∧ r < 2 ^ 24 := by
  vc_start
  vc
  vc_for lo = Num.sumN j (g3 b e) % 65536 ∧ 256 * hi ≤ Num.sumN j (g3 b e) ∧ Num.sumN j (g3 b e) ≤ 256 * hi + 255 * j ∧ hi ≤ 255 * j
  · exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · vc
    have e : g = g3 b e j := by
      rw [hg, h_term_0.1, h_term.1, g3]; simp only [show 2 ^ 16 = 65536 from rfl, tm_mod]
    rw [sumN_succ, ← e]
    omega
  · vc
    omega
end Threshold.Code
