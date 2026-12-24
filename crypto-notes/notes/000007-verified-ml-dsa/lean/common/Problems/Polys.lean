import Problems.Cut
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Skel Problems Classical
open Sig.Polys (toq ofInts)

theorem toq_polys (v : Nat → Int) (i : Nat) : toq (polys v i) = polysQ v i := by
  apply Sig.NP.ext_coeff; intro j hj
  simp only [polysQ, ofInts, Sig.NP.coeff_ofCoeffs _ hj, toq, Sig.NP.map_coeff, polys]

end Problems
