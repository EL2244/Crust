import Model.PF.Smooth
import Model.PF.Filter
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
open Sig.Assemble (toq Rq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat dtLaw eLaw condOn condPass flatW draws prodF

theorem toq_polys (s : Nat → Int) (i : Nat) : toq (polys s i) = polysQ s i :=
  Sig.NP.ext_coeff fun j hj => by
    unfold toq polys polysQ Sig.Assemble.ofInts
    rw [Sig.NP.map_coeff, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
theorem coeff_mul_q (c : Sig.NP Int) (s : Nat → Int) (i j : Nat) :
    (toq c * polysQ s i).coeff j = (((c * polys s i).coeff j : Int) : Fq) := by
  rw [← toq_polys]
  have : toq (c * polys s i) = toq c * toq (polys s i) := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _
  rw [← this]; rfl
theorem cast_shift {a b c : Int} (h : a % 8380417 = (b + c) % 8380417) : (a : Fq) = (b : Fq) + (c : Fq) := by
  rw [← Ring.intCast_add]; exact (Sig.ZP.intCast_eq_iff _ _).2 h
section
variable {zb y s : Nat → Int} {c : Sig.NP Int}
  (h : ∀ n, n < 3840 → zb n % 8380417 = (y n + (c * polys s (n / 256)).coeff (n % 256)) % 8380417)
include h
theorem resp_eq {n : Nat} (hn : n < 3840) : (zb n : Fq) = (y n : Fq) + (toq c * polysQ s (n / 256)).coeff (n % 256) := by
  rw [coeff_mul_q]; exact cast_shift (h n hn)
theorem polys_shift {i : Nat} (hi : i < 15) : polysQ zb i = polysQ y i + toq c * polysQ s i :=
  Sig.NP.ext_coeff fun j hj => by
    have e := resp_eq h (n := 256 * i + j) (by omega)
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at e
    show _ = (polysQ y i).coeff j + (toq c * polysQ s i).coeff j
    unfold polysQ Sig.Assemble.ofInts at *
    rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]; exact e
theorem abar_shift (A : Mat) {i : Nat} (hi : i < 8) :
    abar A (polysQ zb) i - toq c * abar A (polysQ s) i = abar A (polysQ y) i := by
  unfold abar Sig.Assemble.matVec
  simp only [Sig.sumTo]
  rw [polys_shift h (i := 0) (by omega), polys_shift h (i := 1) (by omega), polys_shift h (i := 2) (by omega),
    polys_shift h (i := 3) (by omega), polys_shift h (i := 4) (by omega), polys_shift h (i := 5) (by omega),
    polys_shift h (i := 6) (by omega), polys_shift h (i := 7 + i) (by omega)]
  grind
end
theorem tab_getD {α : Type} {n m : Nat} (g : Nat → α) (z : α) (h : m < n) : (tab n g).getD m z = g m := by
  unfold tab; simp [List.getD_eq_getElem?_getD, h]
def coreE (s : Nat → Sig.NP Int) (f : Nat) (c : Sig.NP Int) (x : Nat → Int) (En : Nat) : Dist (Nat × Option (Nat → Int)) :=
  (unifNat 16476570255361).bind fun v => (eLaw f).map fun e =>
    (v, if Sig.Accept.acceptBit Sig.small v (((v : Int) - Sig.sixSigmaTheta (Sig.part 5 20) c (polys x) s - En) % 16476570255361) = 1 then
      some fun n => if n < 2816 then 8380417 * lam n * x n + 16476570255361 * (c * s (n / 256)).coeff (n % 256) + e n else 0
    else none)
end E2E.PF
