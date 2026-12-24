import MoulinHelped.Sealed.OnBytes.Proof.CoreBase
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
theorem products_same {t : Task G} {p : ReadyBatch} {o o' : OutputShares} (h : Same o o') : depositProducts t p o' = depositProducts t p o := by
  have e (x : Output) (a : x ≠ .pad := by nofun) (b : x ≠ .part := by nofun) : o' x = o x := h x a b
  have at' (τ) : attemptProducts t p o' τ = attemptProducts t p o τ := by
    unfold attemptProducts macTimes macOf imaged authenticated
    simp only [e .macKeys, e (.cross τ), e (.nonce τ), e (.noise τ)]
  unfold depositProducts
  simp only [at', e .macKeys, e .key]
theorem products_zero {t : Task G} {p : ReadyBatch} : depositProducts t p 0 = 0 := by
  have at' (τ) : attemptProducts t p 0 τ = 0 := by
    have w : MacField.wide (0 : Vals) = 0 := Prod.ext (map_zero MacField.ofCoords) (map_zero MacField.coordsq.symm)
    have z (k) : MacField.element (0 : Vals) k = 0 := w
    have n {k} (c) : nth (0 : Fin k → Moulin.Fp) c = 0 ∧ nth (0 : Fin k → Fq) c = 0 := by unfold nth; split_ifs <;> exact ⟨rfl, rfl⟩
    have m : macOf t τ 0 = 0 := rfl
    unfold attemptProducts macTimes inner
    simp only [m, Pi.zero_apply, z, zero_mul, Prod.fst_zero, Prod.snd_zero, sum_const_zero]
    funext k
    simp [cat, ofP, MacField.narrow, MacField.byCoef, cut, (n _).1, (n _).2]
  unfold depositProducts
  simp only [at']
  funext k; simp [cat, ofP]
theorem deposit_split {t : Task G} {i} {p : ReadyBatch} {o o' : OutputShares} (h : Same o o') (c : Vals) :
    depositShare t i p (update o .pad (o' .pad + c)) = depositShare t i p o' + depositShare t i p (Pi.single .pad c) := by
  have a : depositProducts t p (update o .pad (o' .pad + c)) = depositProducts t p o' :=
    (products_same (o := o') fun x n n' => by rw [update_of_ne n, h x n n'])
  have b : depositProducts t p (Pi.single Output.pad c : OutputShares) = 0 :=
    (products_same (o := 0) fun x n _ => Pi.single_eq_of_ne n _).trans products_zero
  unfold depositShare
  rw [a, b, update_self, Pi.single_eq_same]
  funext k; simp only [cut, Pi.add_apply, smul_zero, zero_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> simp [add_assoc]
end MoulinHelped.Sealed.OnBytes.Core
