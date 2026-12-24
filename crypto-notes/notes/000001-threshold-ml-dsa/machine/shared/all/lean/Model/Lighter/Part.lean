import Model.Lighter.PaB
/-! Plain facts on one part: means, mixing, lattice, kernel. -/
set_option linter.unusedVariables false
namespace Lighter.Part
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {p : Part} {L : Rat}
theorem mean_En (p : Part) : Mean p.En :=
  Pa.mean_En p
theorem comm_En (p : Part) : Comm p.En :=
  Pa.comm_En p
theorem mean_Ex (p : Part) : Mean p.Ex :=
  Pa.mean_Ex p
theorem comm_Ex (p : Part) : Comm p.Ex :=
  Pa.comm_Ex p
theorem Ex_pos (p : Part) {F : (Nat → Int) → ℝ} (h : ∀ x, 0 < F x) : 0 < p.Ex F :=
  Pa.Ex_pos p h
theorem En_mono (h0 : p.Ok L) {F G : Int → ℝ} (h : ∀ e : Int, e.natAbs ≤ p.zb → F e ≤ G e) : p.En F ≤ p.En G :=
  Pa.En_mono p h
theorem En_neg (h : p.Ok L) (F : Int → ℝ) : p.En (fun e => F (-e)) = p.En F :=
  Pa.En_neg h F
theorem Ex_mono (h0 : p.Ok L) {F G : (Nat → Int) → ℝ} (h : ∀ x, Bdd p.n (p.n * p.zb) x → F x ≤ G x) : p.Ex F ≤ p.Ex G :=
  Pa.Ex_mono p h
/-- The law does not change when signs of coordinates are flipped. -/
theorem Ex_flip (p : Part) (σ : Nat → Int) (hσ : ∀ i, IsSign (σ i)) (F : (Nat → Int) → ℝ) : p.Ex (fun x => F fun i => σ i * x i) = p.Ex F :=
  Pa.Ex_flip p σ hσ F
theorem law_E (p : Part) (g : (Nat → Int) → Rat) : ofRat (p.law.E g) = p.Ex fun x => ofRat (g x) :=
  Pa.law_E p g
theorem hada (h : p.Ok L) : Hada p.n p.U :=
  Pa.hada h
theorem n_range (h : p.Ok L) : 32768 ≤ p.n ∧ p.n ≤ 65536 :=
  Pa.n_range h
theorem r2_range (h : p.Ok L) : 1 / 6 ≤ p.r2 ∧ p.r2 ≤ 4 / 5 :=
  Pa.r2_range h
theorem sv_sq (h : p.Ok L) : p.sv L * p.sv L * p.r2 = (p.G : ℝ) * ofRat L :=
  Pa.sv_sq h
theorem sv_range (h : p.Ok L) : 100000 ≤ p.sv L ∧ p.sv L ≤ 1400000 :=
  Pa.sv_range h
theorem cut_ct (p : Part) (L : Rat) (M : Nat) : Cut (p.ct L M) M :=
  Pa.cut_ct p L M
/-- Nonces, shifts and centres in units of the step. -/
def xI (p : Part) (N : Nat) (x : Int) : Int := x * (16291530648 * (1 + p.al).den : Nat) * ((N : Int) + 1)
def dI (p : Part) (N : Nat) (ν : Int) : Int := ν * 16291530649 * (1 + p.al).num * ((N : Int) + 1)
def cI (p : Part) (N : Nat) (ν x : Int) : Int := (x * 16291530648 + ν * 16291530649) * (1 + p.al).den * ((N : Int) + 1)
theorem xh_grid (h : p.Ok L) (N : Nat) (x : Nat → Int) (i : Nat) : p.xh L x i = (p.gr L).h N * ((p.xI N (x i) : Int) : ℝ) :=
  Pa.xh_grid h N x i
theorem dh_grid (h : p.Ok L) (N : Nat) (ν : Nat → Int) (i : Nat) : p.dh L ν i = (p.gr L).h N * ((p.dI N (ν i) : Int) : ℝ) :=
  Pa.dh_grid h N ν i
theorem ctr_grid (h : p.Ok L) (N : Nat) (ν x : Nat → Int) (i : Nat) : p.ctr L ν x i = (p.gr L).h N * ((p.cI N (ν i) (x i) : Int) : ℝ) :=
  Pa.ctr_grid h N ν x i
theorem ker_pos (h : p.Ok L) {s : ℝ} (hs : 0 < s) (K : Nat) (y x : ℝ) : 0 < p.ker s K y x :=
  Lighter.K.ker_pos (Pa.bb_range h).1 hs K y x
theorem weight_ker (h : p.Ok L) {s : ℝ} (hs : 0 < s) (K : Nat) (a c : Int) :
    rho 1 (s * (a : ℝ)) / Zg s K * p.ker s K (s * (a : ℝ)) (s * (c : ℝ)) = DG (p.bb / (s * s)) 0 (a - c) :=
  Lighter.K.weight_ker (Pa.bb_range h).1 hs K a c
theorem E1_ker_le (h : p.Ok L) {s : ℝ} (hs : 0 < s) (K : Nat) (c : Int) : E1 s K (fun a => p.ker s K (s * (a : ℝ)) (s * (c : ℝ))) ≤ 1 :=
  Lighter.K.E1_ker_le (Pa.bb_range h).1 hs K c
theorem Kb_pos (h : p.Ok L) (N a : Nat) (y x : Nat → ℝ) : 0 < p.Kb L N a y x :=
  Pa.Kb_pos h N a y x
theorem tilt_Kb (h : p.Ok L) (N a : Nat) (ν x : Nat → Int) (y : Nat → ℝ) :
    exp (-p.ipb a (p.xh L x) (p.dh L ν) - p.r2 * p.ipb a (p.dh L ν) (p.dh L ν) / 2) * p.Kb L N a y (p.ctr L ν x)
      = p.Kb L N a (fun i => y i - p.dh L ν i) (p.xh L x) :=
  Pa.tilt_Kb h N a ν x y
theorem LL_eq_Kb (p : Part) (L : Rat) (N : Nat) (y : Nat → ℝ) : p.LL L N y = p.Ex fun x => prodTo 32 fun a => p.Kb L N a y (p.xh L x) :=
  Pa.LL_eq_Kb p L N y
/-- The kernel is bounded in y, and it integrates a function as the Gaussian of variance bb at x does. -/
theorem ker_bound (h : p.Ok L) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ Ev fun N => ∀ y x, ab x ≤ X → p.ker ((p.gr L).h N) ((p.gr L).K N) y x ≤ C :=
  Lighter.K.ker_bound (p.gr L) (Pa.bb_range h).1 (Pa.bb_range h).2 X
theorem lim_ker (h : p.Ok L) (g : GSeq) {f : ℝ → ℝ} {x m : ℝ} (hf : IsLim (g.S p.bb x f) m) :
    IsLim (fun N => E1 (g.h N) (g.K N) fun a => p.ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * f (g.h N * (a : ℝ))) m :=
  Lighter.K.lim_ker g (Pa.bb_range h).1 hf
theorem lim_ker_exp (h : p.Ok L) (g : GSeq) (x s k : ℝ) :
    IsLim (fun N => E1 (g.h N) (g.K N) fun a => p.ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * exp (s * (g.h N * (a : ℝ)) + k))
      (exp (s * x + s * s * p.bb / 2 + k)) :=
  Lighter.K.lim_ker_exp g (Pa.bb_range h).1 x s k
end Lighter.Part
