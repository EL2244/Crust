import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic

/-! The shift-after-sign construction: the deterministic algebra.
R  : commutative ring (Z[x]/(x^d+1)); M1, M2 : the two blocks of short vectors (R^la, R^lc);
Y  : the range (R_q^lc); A : M1 → Y; pi : M2 → Y reduction mod q; W : high-bit values. -/
set_option linter.unusedSectionVars false
namespace ListRejectionSig.Shift

structure Params (R M1 M2 Y W Rho Msg : Type*) [CommRing R] [AddCommGroup M1] [AddCommGroup M2]
    [AddCommGroup Y] [Module R M1] [Module R M2] [Module R Y] where
  A : M1 →ₗ[R] Y
  pi : M2 →ₗ[R] Y
  ctr : Y → M2
  pi_ctr : ∀ y, pi (ctr y) = y
  hi : Y → W
  rep : W → Y
  H : W → Rho → Msg → R
  Hrk : Y → Rho
  N : AddGroupSeminorm (M1 × M2)
  B : ℝ
  T : Set Y

variable {R M1 M2 Y W Rho Msg : Type*} [CommRing R] [AddCommGroup M1] [AddCommGroup M2]
  [AddCommGroup Y] [Module R M1] [Module R M2] [Module R Y] [AddCommGroup W]
  (P : Params R M1 M2 Y W Rho Msg)

namespace Params

def f (x : M1 × M2) : Y := P.A x.1 + P.pi x.2

theorem f_add (x y : M1 × M2) : P.f (x + y) = P.f x + P.f y := by
  simp [f]; abel
theorem f_sub (x y : M1 × M2) : P.f (x - y) = P.f x - P.f y := by
  simp [f]; abel
theorem f_smul (c : R) (x : M1 × M2) : P.f (c • x) = c • P.f x := by
  simp [f]

/-- verifier's intermediate values -/
def vU (rk : Y) (c : R) (z' : M1) : Y := P.A z' - c • rk
def vW (rk : Y) (c : R) (z' : M1) (h : W) : W := P.hi (P.vU rk c z') + h
def vV (rk : Y) (c : R) (z' : M1) (h : W) : M2 := P.ctr (P.rep (P.vW rk c z' h) - P.vU rk c z')

def Verify (rk : Y) (m : Msg) (sig : R × M1 × W) : Prop :=
  sig.1 = P.H (P.vW rk sig.1 sig.2.1 sig.2.2) (P.Hrk rk) m ∧
  P.N (sig.2.1, P.vV rk sig.1 sig.2.1 sig.2.2) ≤ P.B ∧ rk ∈ P.T

/-- device reply for the accepted nonce y; it sees only rho, never r or rk -/
def devReply (s y : M1 × M2) (rho : Rho) (m : Msg) : R × M1 × W :=
  let w1 := P.hi (P.f y)
  let c := P.H w1 rho m
  let z := y + c • s
  (c, z.1, w1 - P.hi (P.A z.1 - c • P.f s))

/-- host shift; it knows t and r, never s or y -/
def shift (t : Y) (r : M1 × M2) (d : R × M1 × W) : R × M1 × W :=
  let w1 := P.hi (P.A d.2.1 - d.1 • t) + d.2.2
  let z' := d.2.1 + d.1 • r.1
  (d.1, z', w1 - P.hi (P.A z' - d.1 • (t + P.f r)))

/-- key-free map from (rk, c, Z) to the published signature -/
def view (rk : Y) (c : R) (Z : M1 × M2) : R × M1 × W :=
  (c, Z.1, P.hi (P.f Z - c • rk) - P.hi (P.A Z.1 - c • rk))

/-- w = f(y) = f(z) - c t = f(Z) - c rk -/
theorem commit_eq (s y r : M1 × M2) (c : R) :
    P.f (y + c • s + c • r) - c • (P.f s + P.f r) = P.f y := by
  simp only [f_add, f_smul, smul_add]; abel

/-- The published signature is a key-free function of (rk, c, Z = z + c r). -/
theorem shift_eq_view (s y r : M1 × M2) (rho : Rho) (m : Msg) :
    P.shift (P.f s) r (P.devReply s y rho m) =
      P.view (P.f s + P.f r) (P.H (P.hi (P.f y)) rho m)
        (y + P.H (P.hi (P.f y)) rho m • s + P.H (P.hi (P.f y)) rho m • r) := by
  simp only [shift, devReply, view, commit_eq]
  simp

theorem vW_view (rk : Y) (c : R) (Z : M1 × M2) :
    P.vW rk c (P.view rk c Z).2.1 (P.view rk c Z).2.2 = P.hi (P.f Z - c • rk) := by
  simp [vW, view, vU]

theorem rep_eq (rk : Y) (c : R) (z' : M1) (h : W) :
    P.rep (P.vW rk c z' h) = P.f (z', P.vV rk c z' h) - c • rk := by
  simp only [f, vV, P.pi_ctr, vU]; abel

/-- the extracted short vector -/
def sol (rk : Y) (r : M1 × M2) (sig : R × M1 × W) : M1 × M2 :=
  (sig.2.1, P.vV rk sig.1 sig.2.1 sig.2.2) - sig.1 • r

/-- Unforgeability, last step. A signature accepted under rk = t + f(r), for ANY r with |c r| ≤ nc * Bs
(nc = |c|, Bs ≥ the spectral norm of r), yields x with rep(w1) = f(x) - c t, the hash condition, and
l2 norm of (x, c) at most B + nc (Bs + 1). -/
theorem forgery (t : Y) (r : M1 × M2) (m : Msg) (sig : R × M1 × W) (nc Bs : ℝ) (hnc : 0 ≤ nc)
    (hr : P.N (sig.1 • r) ≤ nc * Bs) (hv : P.Verify (t + P.f r) m sig) :
    let w1 := P.vW (t + P.f r) sig.1 sig.2.1 sig.2.2
    let x := P.sol (t + P.f r) r sig
    P.rep w1 = P.f x - sig.1 • t ∧ sig.1 = P.H w1 (P.Hrk (t + P.f r)) m ∧
      P.N x ≤ P.B + nc * Bs ∧ Real.sqrt (P.N x ^ 2 + nc ^ 2) ≤ P.B + nc * (Bs + 1) := by
  intro w1 x
  have hn : P.N x ≤ P.B + nc * Bs := by
    have := map_sub_le_add P.N (sig.2.1, P.vV (t + P.f r) sig.1 sig.2.1 sig.2.2) (sig.1 • r)
    have := hv.2.1
    simp only [x, sol]; linarith
  refine ⟨?_, hv.1, hn, ?_⟩
  · simp only [w1, x, sol, rep_eq, f_sub, f_smul, smul_add]; abel
  · have h0 : 0 ≤ P.N x := apply_nonneg _ _
    have : Real.sqrt (P.N x ^ 2 + nc ^ 2) ≤ P.N x + nc := by
      apply Real.sqrt_le_iff.mpr; constructor
      · positivity
      · nlinarith [mul_nonneg h0 hnc]
    nlinarith

/-- Self-target MSIS form: if the reduction answers H(w1,.) by H'(rep w1,.) then
c = H'(f(x) - c t, mu). (H is then a random oracle iff rep is injective on W.) -/
theorem forgery_selfTarget (H' : Y → Rho → Msg → R) (hH : ∀ w, P.H w = H' (P.rep w))
    (t : Y) (r : M1 × M2) (m : Msg) (sig : R × M1 × W) (hv : P.Verify (t + P.f r) m sig) :
    sig.1 = H' (P.f (P.sol (t + P.f r) r sig) - sig.1 • t) (P.Hrk (t + P.f r)) m := by
  have h := (P.forgery t r m sig 1 (P.N (sig.1 • r)) zero_le_one (by simp) hv)
  have h1 := h.1; have h2 := h.2.1
  rw [hH, h1] at h2; exact h2

/-- Forking algebra: two relations with one w1 give f(x - x') = (c - c') t, |x - x'| ≤ 2 b. -/
theorem fork (t w : Y) (x x' : M1 × M2) (c c' : R) (b : ℝ)
    (h : w = P.f x - c • t) (h' : w = P.f x' - c' • t) (hb : P.N x ≤ b) (hb' : P.N x' ≤ b) :
    P.f (x - x') - (c - c') • t = 0 ∧ P.N (x - x') ≤ 2 * b := by
  constructor
  · have e : P.f x - c • t - (P.f x' - c' • t) = 0 := by rw [← h, ← h', sub_self]
    rw [f_sub, sub_smul, ← e]; abel
  · have := map_sub_le_add P.N x x'; linarith

/-- Non-malleability: a second (z',h) for the same (rk,m,c) gives a nonzero kernel vector of norm
≤ 2B, or a collision of the challenge hash. -/
theorem second_sig (rk : Y) (m : Msg) (c : R) (z z' : M1) (h h' : W)
    (hv : P.Verify rk m (c, z, h)) (hv' : P.Verify rk m (c, z', h')) (hne : (z, h) ≠ (z', h')) :
    (P.vW rk c z h ≠ P.vW rk c z' h' ∧
      P.H (P.vW rk c z h) (P.Hrk rk) m = P.H (P.vW rk c z' h') (P.Hrk rk) m) ∨
    ((z, P.vV rk c z h) - (z', P.vV rk c z' h') ≠ 0 ∧
      P.f ((z, P.vV rk c z h) - (z', P.vV rk c z' h')) = 0 ∧
      P.N ((z, P.vV rk c z h) - (z', P.vV rk c z' h')) ≤ 2 * P.B) := by
  by_cases hw : P.vW rk c z h = P.vW rk c z' h'
  · right
    have e := P.fork rk _ _ _ c c P.B (P.rep_eq rk c z h) (hw ▸ P.rep_eq rk c z' h') hv.2.1 hv'.2.1
    refine ⟨?_, by simpa using e.1, e.2⟩
    intro h0
    have hz : z = z' := by
      have := congrArg Prod.fst h0
      simpa [sub_eq_zero] using this
    subst hz
    apply hne
    simp only [vW, add_right_inj] at hw
    rw [hw]
  · left; exact ⟨hw, hv.1.symm.trans hv'.1⟩

end Params

end ListRejectionSig.Shift

#print axioms ListRejectionSig.Shift.Params.shift_eq_view
#print axioms ListRejectionSig.Shift.Params.forgery
#print axioms ListRejectionSig.Shift.Params.forgery_selfTarget
#print axioms ListRejectionSig.Shift.Params.fork
#print axioms ListRejectionSig.Shift.Params.second_sig
