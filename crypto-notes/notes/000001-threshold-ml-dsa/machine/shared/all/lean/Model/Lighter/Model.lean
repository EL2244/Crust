import Model.Lighter.Def
import Model.Reject.Laws1
import Model.Reject.Hidden
/-! The objects of the analysis: one part on its grid, both parts, the two sides of the proof and the bound on the grid. -/
namespace Lighter
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt)
open Sig.Real (ofRat)
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def pos1 (w : ℝ) : ℝ := open Classical in if 0 < w then w else 1
noncomputable def stepOf (w : ℝ) (N : Nat) : ℝ := 1 / (pos1 w * ((N : ℝ) + 1))
noncomputable def spanOf (w : ℝ) (N : Nat) : Nat := Classical.choose (Real.archimedean (pos1 w)) * ((N + 1) * (N + 1))
noncomputable def cosh (x : ℝ) : ℝ := (exp x + exp (-x)) / 2

namespace Part
variable (p : Part) (L : Rat)
/-- A bound on entries. -/
def zb : Nat := ((p.a.map Int.natAbs).sum + (p.rows.map fun r => (r.map Int.natAbs).sum).sum) / p.den + 1
structure Ok : Prop where
  size : p.core.length * 2 ^ p.lw = p.n ∧ p.lw ≤ 16 ∧ 4 ≤ p.m ∧ p.m ≤ 8
  had : ∀ a, a < p.core.length → ∀ b, b < p.core.length → sumTo p.core.length (fun z => Had.pm (p.core.getD z 0) a * Had.pm (p.core.getD z 0) b)
    = if a = b then (p.core.length : Int) else 0
  var : p.entryLaw.E (fun z => ((z * z : Int) : Rat)) * p.n = p.G * L
  sym : ∀ b, p.entry (fun i => if i < p.a.length then !b i else b i) = -p.entry b
  len : ∀ r ∈ p.rows, r.length = p.a.length
  num : 1 / 4 ≤ p.al ∧ p.al ≤ 5 ∧ 4 ≤ p.G ∧ p.G ≤ 36 ∧ p.G % 2 = 0 ∧ 1944 % p.G = 0 ∧ 2 ^ 31 ≤ L ∧ L ≤ 2 ^ 33 ∧ 0 < p.den ∧ p.zb ≤ 2 ^ 14
noncomputable def En (F : Int → ℝ) : ℝ := vecE LawsA.bE false p.signs fun b => F (p.entry b)
noncomputable def Ex (F : (Nat → Int) → ℝ) : ℝ := vecE p.En 0 p.n fun z => sgnE p.n fun o => F (p.mixed o z)
noncomputable def r2 : ℝ := ofRat (1 / (1 + p.al))
noncomputable def bb : ℝ := 1 - p.r2
noncomputable def sv : ℝ := sqrt (ofRat (p.G * L * (1 + p.al)))
noncomputable def U (i j : Nat) : ℝ := ((p.mix i j : Int) : ℝ) / sqrt (p.n : ℝ)
noncomputable def xh (x : Nat → Int) : Nat → ℝ := fun i => ((x i : Int) : ℝ) / p.sv L
noncomputable def xi (e : Int) : ℝ := (e : ℝ) * sqrt (p.n : ℝ) / p.sv L
noncomputable def cf (d : Nat) : ℝ := p.En fun e => He p.r2 d (p.xi L e)
noncomputable def ct (M d : Nat) : ℝ := if 1 ≤ d ∧ d ≤ M then p.cf L d else 0
/-- Nonces, shifts and centres lie on the lattice of step stepOf wd. -/
noncomputable def wd : ℝ := p.sv L * ((16291530648 * (1 + p.al).den : Nat) : ℝ)
noncomputable def dh (ν : Nat → Int) : Nat → ℝ := fun i => ((ν i : Int) : ℝ) * (16291530649 / 16291530648) / (p.sv L * p.r2)
noncomputable def ctr (ν x : Nat → Int) : Nat → ℝ := fun i => p.xh L x i + p.r2 * p.dh L ν i
noncomputable def ker (h : ℝ) (K : Nat) (y x : ℝ) : ℝ :=
  Zg h K / th (p.bb / (h * h)) 0 * exp (-((y - x) * (y - x) / (2 * p.bb)) + y * y / 2)
noncomputable def ipb (a : Nat) (u w : Nat → ℝ) : ℝ := sumTo p.d fun t => u (p.d * a + t) * w (p.d * a + t)
noncomputable def chb (a : Nat) (u w : Nat → ℝ) : ℝ := prodTo p.d fun t => cosh (u (p.d * a + t) * w (p.d * a + t))
end Part

theorem pos1_pos (w : ℝ) : 0 < pos1 w := by unfold pos1; split <;> grind
theorem step_den (w : ℝ) (N : Nat) : 0 < pos1 w * ((N : ℝ) + 1) := by
  have := Noise.cast_nonneg (K := ℝ) N
  exact Noise.mul_pos' (pos1_pos w) (by grind)
theorem step_mul (w : ℝ) (N : Nat) : stepOf w N * (pos1 w * ((N : ℝ) + 1)) = 1 := by
  have := step_den w N
  rw [stepOf, Field.div_eq_mul_inv, Semiring.one_mul, CommSemiring.mul_comm]
  exact Field.mul_inv_cancel (by grind)
theorem step_pos (w : ℝ) (N : Nat) : 0 < stepOf w N := ModelAux.dpos (by grind) (step_den w N)
theorem step_fine (w ε : ℝ) (h : 0 < ε) : Ev fun N => stepOf w N ≤ ε := by
  have p := Noise.mul_pos' (pos1_pos w) h
  obtain ⟨N0, k⟩ := ModelAux.sdiv 1 p
  refine ⟨N0, fun N hN => ?_⟩
  have a := k N hN
  have b := step_mul w N
  have c := Std.le_of_lt (step_pos w N)
  show stepOf w N ≤ ε
  generalize stepOf w N = u at *
  generalize pos1 w = v at *
  have e1 := Noise.mul_le_left c (show 1 ≤ ((N : ℝ) + 1) * (v * ε) by grind)
  have e2 : u * (((N : ℝ) + 1) * (v * ε)) = u * (v * ((N : ℝ) + 1)) * ε := by grind
  rw [e2, b] at e1
  grind
theorem step_wide (w r : ℝ) : Ev fun N => r ≤ stepOf w N * (spanOf w N : ℝ) := by
  obtain ⟨N0, h⟩ := Real.archimedean r
  refine ⟨N0, fun N hN => ?_⟩
  have a : (N0 : ℝ) ≤ (N : ℝ) := Noise.cast_le hN
  have b := step_mul w N
  have c := Std.le_of_lt (step_pos w N)
  have d := Classical.choose_spec (Real.archimedean (pos1 w))
  have n0 := Noise.cast_nonneg (K := ℝ) N
  show r ≤ stepOf w N * (spanOf w N : ℝ)
  rw [spanOf, Noise.cast_mul _ ((N + 1) * (N + 1)), Noise.cast_mul (N + 1), Noise.cast_add, Noise.cast_one]
  generalize ((Classical.choose (Real.archimedean (pos1 w)) : Nat) : ℝ) = m at *
  generalize stepOf w N = u at *
  generalize pos1 w = v at *
  have p : 0 ≤ u * ((N : ℝ) + 1) * ((N : ℝ) + 1) := Noise.mul_nonneg' (Noise.mul_nonneg' c (by grind)) (by grind)
  have q := Noise.mul_le_left p d
  have s : u * ((N : ℝ) + 1) * ((N : ℝ) + 1) * v = u * (v * ((N : ℝ) + 1)) * ((N : ℝ) + 1) := by grind
  rw [s, b] at q
  grind
noncomputable def grid (w : ℝ) : GSeq := ⟨stepOf w, spanOf w, step_pos w, step_fine w, step_wide w⟩

namespace Part
variable (p : Part) (L : Rat)
noncomputable def gr : GSeq := grid (p.wd L)
noncomputable def Kb (N a : Nat) (y x : Nat → ℝ) : ℝ :=
  prodTo p.d fun t => p.ker ((p.gr L).h N) ((p.gr L).K N) (y (p.d * a + t)) (x (p.d * a + t))
noncomputable def LL (N : Nat) (y : Nat → ℝ) : ℝ :=
  p.Ex fun x => prodTo p.n fun i => p.ker ((p.gr L).h N) ((p.gr L).K N) (y i) (p.xh L x i)
/-- The density of a part less 1 as a sum of terms, with thresholds at two levels, a main polynomial F0 and the rest. -/
structure Poly (κ τ : Bool → Rat) (f r z Bt : Rat) (s : Nat → Rat) where
  J : Nat
  J0 : Nat
  F : Nat → Nat → (Nat → ℝ) → ℝ
  F0 : (Nat → ℝ) → ℝ
  q : Bool → Nat → Nat
  t : Bool → Nat → ℝ
  T : Bool → Nat → ℝ
  hJ : J0 ≤ J
  pos : ∀ l j, j < J → 0 < q l j ∧ 0 < t l j ∧ 0 ≤ T l j
  sum_t : ∀ l, sumTo J (t l) ≤ ofRat (κ l)
  sum_T : ∀ l, sumTo J (T l) ≤ ofRat (τ l)
  split : ∀ N y, p.LL L N y = 1 + sumTo J fun j => F j N y
  main : ∀ N y, sumTo J0 (fun j => F j N y) = F0 y
  loc : ∀ j N y y', (∀ i, i < p.n → y i = y' i) → F j N y = F j N y'
  tail : Ev fun N => ∀ l j, j < J → (p.gr L).E p.n N (fun y => F j N y ^ (2 * q l j)) ≤ T l j * t l j ^ (2 * q l j)
  l2 : NormEv (p.gr L) p.n 1 (fun _ => F0) (ofRat f) ∧ IsLim (fun N => (p.gr L).E p.n N F0) 0
  rest : NormEv (p.gr L) p.n 1 (fun N y => sumTo (J - J0) fun j => F (J0 + j) N y) (ofRat r)
  shift : ∀ k : Nat, k ≤ 32 → ∀ δ : Nat → ℝ, sumTo p.n (fun i => δ i * δ i) ≤ (k : ℝ) * ofRat Bt →
    NormEv (p.gr L) p.n 1 (fun _ y => F0 (fun i => y i + δ i) - F0 y) (ofRat (s k)) ∧
    ∃ m, IsLim (fun N => (p.gr L).E p.n N fun y => F0 (fun i => y i + δ i) - F0 y) m ∧ ab m ≤ ofRat z
end Part

abbrev XI := (Nat → Int) × (Nat → Int)
abbrev XR := (Nat → ℝ) × (Nat → ℝ)
/-- The shifts G c s of all attempts, for each challenge. -/
abbrev Sh := Bool → XI
abbrev Pat := Nat → Option Bool
abbrev Vs := Nat → Nat × Nat

/-- The constants of the proof. Functions take the part (false is part 1) and then the level. -/
structure Num where
  (eps pmax plo d0 d1 xt epsW dW fj w cA cB : Rat)
  (Bt f r z ro l' m' : Bool → Rat)
  (κ τ l m : Bool → Bool → Rat)
  s : Bool → Nat → Rat
  (sj om : Nat → Rat)

namespace Row
variable (R : Row)
noncomputable def Ex (F : XI → ℝ) : ℝ := R.p1.Ex fun x => R.p2.Ex fun y => F (x, y)
noncomputable def EA (N : Nat) (F : XI → ℝ) : ℝ :=
  Rej.EA ((R.p1.gr R.L).h N) ((R.p1.gr R.L).K N) R.p1.n fun k => Rej.EA ((R.p2.gr R.L).h N) ((R.p2.gr R.L).K N) R.p2.n fun k' => F (k, k')
noncomputable def pt (N : Nat) (k : XI) : XR := (Rej.pt ((R.p1.gr R.L).h N) k.1, Rej.pt ((R.p2.gr R.L).h N) k.2)
noncomputable def xh (x : XI) : XR := (R.p1.xh R.L x.1, R.p2.xh R.L x.2)
noncomputable def dh (ν : XI) : XR := (R.p1.dh R.L ν.1, R.p2.dh R.L ν.2)
noncomputable def ctr (ν x : XI) : XR := (R.p1.ctr R.L ν.1 x.1, R.p2.ctr R.L ν.2 x.2)
noncomputable def ipb (a : Nat) (u w : XR) : ℝ := R.p1.ipb a u.1 w.1 + R.p2.ipb a u.2 w.2
/-- The inner product of the vectors before the scaling by the square root of 1 + α. -/
noncomputable def ip0 (a : Nat) (u w : XR) : ℝ := R.p1.r2 * R.p1.ipb a u.1 w.1 + R.p2.r2 * R.p2.ipb a u.2 w.2
noncomputable def chb (a : Nat) (u w : XR) : ℝ := R.p1.chb a u.1 w.1 * R.p2.chb a u.2 w.2
noncomputable def Kb (N a : Nat) (y x : XR) : ℝ := R.p1.Kb R.L N a y.1 x.1 * R.p2.Kb R.L N a y.2 x.2
noncomputable def tht (ν : XI) (a : Nat) (x : XI) : ℝ := -R.ipb a (R.xh x) (R.dh ν) - R.ip0 a (R.dh ν) (R.dh ν) / 2
/-- e₁ v₁ + e₂ v₂, and the exponent that turns exp (e₁ θ₁ + e₂ θ₂) into a function of mean about 1. -/
noncomputable def bv (ν : Sh) (e : Int × Int) : XR :=
  (fun i => (e.1 : ℝ) * (R.dh (ν false)).1 i + (e.2 : ℝ) * (R.dh (ν true)).1 i, fun i => (e.1 : ℝ) * (R.dh (ν false)).2 i + (e.2 : ℝ) * (R.dh (ν true)).2 i)
noncomputable def qf (ν : Sh) (a : Nat) (e : Int × Int) : ℝ := (R.ip0 a (R.bv ν e) (R.bv ν e)
  - (e.1 : ℝ) * R.ip0 a (R.dh (ν false)) (R.dh (ν false)) - (e.2 : ℝ) * R.ip0 a (R.dh (ν true)) (R.dh (ν true))) / 2
end Row

noncomputable def avg2 (F : Nat × Nat → ℝ) : ℝ := Noise.avg 𝐩ₙ fun v => Noise.avg 𝐩ₙ fun v' => F (v, v')
def In2 (v : Nat × Nat) : Prop := v.1 < 𝐩ₙ ∧ v.2 < 𝐩ₙ
def sd (j : Bool) (v : Nat × Nat) : Nat := if j then v.2 else v.1
noncomputable def plus (x : ℝ) : ℝ := (x + ab x) / 2
/-- Probabilities of the outcome j of attempt a, given the scalars and the block. -/
abbrev Acc := Nat → Bool → Nat × Nat → XI → ℝ

namespace Row
variable (R : Row)
/-- What the proof needs of the test. A is the true law, A' the law without wrap; they agree where ok holds. -/
structure Test (C : Num) (ν : Sh) (p : Nat → ℝ) (A A' : Acc) (ok : Nat → XI → Prop) where
  T : Nat
  c : Nat → ℝ
  ex : Nat → Int × Int
  W : Nat → XI → ℝ
  supp : ∀ j, Supp R.p1.n (ν j).1 ∧ Supp R.p2.n (ν j).2
  norm : ∀ a j, a < 32 → R.p1.ipb a (R.dh (ν j)).1 (R.dh (ν j)).1 ≤ ofRat (C.Bt false) ∧
    R.p2.ipb a (R.dh (ν j)).2 (R.dh (ν j)).2 ≤ ofRat (C.Bt true) ∧ R.chb a (R.dh (ν j)) (R.dh (ν j)) ≤ 1 + ofRat C.xt
  p_range : ∀ v, v < 𝐩ₙ → 0 < p v ∧ 2 * p v ≤ ofRat C.pmax
  p_mean : ofRat C.plo ≤ 2 * Noise.avg 𝐩ₙ p
  range : ∀ a v x, (0 ≤ A a false v x ∧ 0 ≤ A a true v x ∧ A a false v x + A a true v x ≤ 1) ∧
    0 ≤ A' a false v x ∧ 0 ≤ A' a true v x ∧ A' a false v x + A' a true v x ≤ 1
  same : ∀ a j v x, a < 32 → In2 v → ok a x → A a j v x = A' a j v x
  up : ∀ a j v x, a < 32 → In2 v → A' a j v x ≤ p (sd j v) * exp (R.tht (ν j) a x) * (1 + ofRat C.eps)
  c_nonneg : ∀ t, 0 ≤ c t
  low : ∀ a v x, a < 32 → In2 v →
    plus (p v.1 * exp (R.tht (ν false) a x) * (1 - ofRat C.eps) - A' a false v x) + plus (p v.2 * exp (R.tht (ν true) a x) * (1 - ofRat C.eps) - A' a true v x)
      ≤ (1 - ofRat C.pmax) * sumTo T fun t => c t * exp (((ex t).1 : ℝ) * R.tht (ν false) a x + ((ex t).2 : ℝ) * R.tht (ν true) a x)
  d0 : ∀ a, a < 32 → sumTo T (fun t => c t * exp (R.qf ν a (ex t))) ≤ ofRat C.d0
  d1 : ∀ a, a < 32 → sumTo T (fun t => c t * exp (R.qf ν a (ex t)) * sqrt (R.chb a (R.bv ν (ex t)) (R.bv ν (ex t)))) ≤ ofRat C.d1
  mean : ∀ a x, a < 32 → avg2 (fun v =>
    plus (p v.1 * exp (R.tht (ν false) a x) * (1 - ofRat C.eps) - A' a false v x) + plus (p v.2 * exp (R.tht (ν true) a x) * (1 - ofRat C.eps) - A' a true v x)) ≤ W a x
  mass : R.Ex (fun x => prodTo 32 fun a => 1 + W a x) ≤ 1 + ofRat C.epsW
  okmass : ∀ a, a < 32 → R.Ex (fun x => open Classical in 1 - iv (ok a x)) ≤ ofRat C.dW
end Row

noncomputable def wt (p : Nat → ℝ) (v : Nat × Nat) : Option Bool → ℝ
  | some j => p (sd j v)
  | none => 1 - p v.1 - p v.2
noncomputable def sum3 (F : Option Bool → ℝ) : ℝ := F none + F (some false) + F (some true)
/-- The mean over the patterns of the simulator. -/
noncomputable def Epat (p : Nat → ℝ) (F : Vs → Pat → ℝ) : ℝ :=
  vecE avg2 (0, 0) 32 fun v => vecE sum3 none 32 fun b => prodTo 32 (fun a => wt p (v a) (b a)) * F v b

namespace Row
variable (R : Row)
noncomputable def Lre (N : Nat) (ν : Sh) (p : Nat → ℝ) (A : Acc) (v : Vs) (b : Pat) (y : XR) : ℝ :=
  R.Ex fun x => prodTo 32 fun a => match b a with
    | some j => A a j (v a) x / wt p (v a) (some j) * R.Kb N a y (R.ctr (ν j) x)
    | none => (1 - A a false (v a) x - A a true (v a) x) / wt p (v a) none
noncomputable def L0 (N : Nat) (b : Pat) (y : XR) : ℝ := R.Ex fun x => prodTo 32 fun a => if (b a).isSome then R.Kb N a y (R.xh x) else 1
/-- The bound on the grid number N. -/
def OnGrid (ν : Sh) (p : Nat → ℝ) (A : Acc) (δ : ℝ) (ρ : Nat → ℝ) (N : Nat) : Prop :=
  ∃ Lg : Vs → Pat → XI → ℝ, (∀ v b k, 0 ≤ Lg v b k) ∧
    (∀ v b k, (∀ a, a < 32 → In2 (v a)) → Lg v b k ≤ R.Lre N ν p A v b (R.pt N k)) ∧
    Epat p (fun v b => R.EA N fun k => R.Lre N ν p A v b (R.pt N k) - Lg v b k) ≤ δ ∧
    ∀ e : Nat, Epat p (fun v b => R.EA N fun k => Lg v b k ^ (e + 2) / R.L0 N b (R.pt N k) ^ (e + 1)) ≤ ρ e
end Row

namespace Num
variable (C : Num)
def e1 : Rat := 1 / 2 ^ 390
def psi : Rat := C.pmax / (1 - C.pmax)
def mu0 : Rat := C.eps * C.psi + C.d0
def mu1 : Rat := C.eps * C.psi * (1 + C.xt) + C.d1
def X0 (k : Nat) : Rat := (k * C.eps + (32 - k) * C.mu0) * (1 + 2 * C.mu0) ^ 31
def X1 : Rat := 32 * C.mu1 * C.w ^ 31
def th (l : Bool) : Rat := (1 + C.κ false l) * (1 + C.κ true l) - 1
def be (l : Bool) : Rat := (C.l false l + 1) * C.τ false l + C.m false l + ((C.l true l + 1) * C.τ true l + C.m true l)
def B (l : Bool) : Rat := (C.X0 0 + (2 + C.X1 + C.om 0) * C.th l + e1) / (1 - C.th l - e1)
def oth : Rat := (2 + C.X1 + C.om 0) * (C.ro false + C.ro true + C.κ false false * (C.fj + C.sj 32 + C.ro true))
def g (k : Nat) : Rat := C.X0 k + C.sj k + (C.fj + C.sj k) * (C.om k + C.X1) + C.oth + e1
def del : Rat := 11 / 10 * C.be true + 32 * C.dW + e1
def rho (e : Nat) : Rat := 1 + (e + 2) * (C.epsW + 11 / 10 * C.be true + e1) + (e + 2) * (e + 1) / 2 *
  ((1 + C.B false) ^ e * (C.cA - 32 * C.cB * C.plo) / (1 - C.th false - e1) + (1 + C.B true) ^ e * C.B true ^ 2 * (1 + C.th true + e1) * (C.be false + e1))
/-- The inequalities between the constants. -/
def Fits : Prop := (0 ≤ C.eps ∧ C.eps ≤ 1 / 2 ^ 30 ∧ 1 / 2 ≤ C.pmax ∧ C.pmax ≤ 4 / 5 ∧ 0 ≤ C.d0 ∧ C.d0 ≤ C.d1 ∧ C.d1 ≤ 1 / 2 ^ 10 ∧ 0 ≤ C.xt ∧ C.xt ≤ 1 / 2 ^ 10 ∧
    0 ≤ C.epsW ∧ 0 ≤ C.dW ∧ 0 ≤ C.cB ∧ 0 ≤ C.fj ∧ 1 + 2 * C.mu1 ≤ C.w ∧ 1 + C.psi ^ 2 * C.xt ≤ (C.w - 2 * C.mu1) ^ 2 ∧ C.w ≤ 1 + 1 / 2 ^ 10 ∧
    C.f false ^ 2 + C.f true ^ 2 ≤ C.fj ^ 2 ∧ C.om 0 ≤ 1 / 2 ^ 4 ∧ C.fj ≤ 1 ∧ C.sj 32 ≤ 1) ∧
  (∀ i, 0 ≤ C.Bt i ∧ 0 ≤ C.f i ∧ 0 ≤ C.r i ∧ 0 ≤ C.z i ∧ 0 ≤ C.ro i ∧ C.l' i * C.r i ^ 2 + C.κ i false ^ 2 * C.m' i ≤ C.ro i ^ 2 ∧ C.ro i ≤ 1 ∧ C.z i ≤ 1 ∧
    ∀ l, 0 ≤ C.κ i l ∧ C.κ i l ≤ 1 / 100 ∧ 0 ≤ C.τ i l ∧ C.τ i l ≤ 1 / 2 ^ 40 ∧ 0 ≤ C.m i l ∧ C.m i l ≤ 1 / 2 ^ 40 ∧ C.l i l ≤ 2 ^ 20) ∧
  ∀ k, k < 33 → 0 ≤ C.s false k ∧ 0 ≤ C.s true k ∧ 0 ≤ C.sj k ∧ C.sj k ≤ C.sj 32 ∧ 0 ≤ C.om k ∧ C.om k ≤ C.om 0 ∧
    C.s false k ^ 2 + C.s true k ^ 2 + 2 * C.z false * C.z true ≤ C.sj k ^ 2 ∧ (1 + C.psi ^ 2 * C.xt) ^ (32 - k) - 1 ≤ C.om k ^ 2 ∧
    C.g k ^ 2 ≤ C.cA - C.cB * k
instance : Decidable C.Fits := by unfold Fits; infer_instance
end Num
/-- The weight of a translation by a vector of squared norm at most W: its square has mean at most m above the cut l. -/
def CutAt (W l m : Rat) : Prop :=
  1 ≤ l ∧ ∃ s : Nat, 3 / 2 * exp (((s : ℝ) + 2) * ((s : ℝ) + 1) * ofRat W / 2) ≤ ofRat m * ofRat l ^ s
def Num.Cuts (C : Num) : Prop := ∀ i, CutAt (32 * C.Bt i) (C.l' i) (C.m' i) ∧ ∀ l, CutAt (32 * C.Bt i) (C.l i l) (C.m i l)
abbrev Row.Poly1 (R : Row) (C : Num) := R.p1.Poly R.L (C.κ false) (C.τ false) (C.f false) (C.r false) (C.z false) (C.Bt false) (C.s false)
abbrev Row.Poly2 (R : Row) (C : Num) := R.p2.Poly R.L (C.κ true) (C.τ true) (C.f true) (C.r true) (C.z true) (C.Bt true) (C.s true)
end Lighter
