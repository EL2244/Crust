import Moulin.Proof.Renyi.ChaosWick3

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial

namespace Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem wickS (hA : Alg ι) : WickS ι where
  add := Wick.wick_add
  smul := Wick.wick_smul
  sub := Wick.wick_sub
  sum := fun s f x => Wick.wick_sum s f x
  lin := fun O p x hO => Wick.wick_lin hA O hO p x
  transl := fun v p x => Wick.wick_transl v p x
  cp := Wick.wick_cp
  pi_rot := fun U p hU => Wick.wick_pi_rot hA U p hU
  cont := Wick.wick_cont
  memLp := Wick.wick_memLp
  inner := Wick.wick_inner
  rot_inv := Wick.gauss_rot_inv
  flip_inv := Wick.gauss_flip_inv
  contract := fun U g hU hg => Wick.contract U g hU hg

end Moulin.Proof.Renyi
