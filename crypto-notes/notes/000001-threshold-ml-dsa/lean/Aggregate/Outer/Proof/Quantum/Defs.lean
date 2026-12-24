import Aggregate.Outer.Statement.Oracle
import Quantum.Proof.Compressed.LiftDefs
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B : Type} [Fintype C] [Fintype V] [Fintype B]

variable {B' W L : Type} [Fintype B'] [Fintype W] {K : ℕ}

noncomputable def shift [AddCommGroup V] (slots : Finset (Fin K))
    (Ψ : Reg C V W K → (C → V) → ℂ) : Reg C V W K → (C → V) → ℂ :=
  fun z h => Ψ (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2) h

noncomputable def jscore [AddCommGroup V] (P : Prog C V W K) (atEnd : DB C V → ℝ)
    (atCall : DB C V → C → ℝ) (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V) : ℝ :=
  ∑ h : C → V, P.score h atEnd atCall (fun z => Ψ z h) Rc

noncomputable def meas [AddCommGroup V] (F : DB C V → DB C V → ℝ) :
    Prog C V W K → (Reg C V W K → (C → V) → ℂ) → DB C V → ℝ
  | .stop, Ψ, Rc => pot (F Rc) Rc Ψ
  | .call c next, Ψ, Rc => ∑ v, meas F (next v) (cut c v Ψ) (Rc.put c v)
  | .layer slots next, Ψ, Rc => meas F next (shift slots Ψ) Rc
  | .act _ op next, Ψ, Rc => ∑ o, meas F (next o) (app (op o) Ψ) Rc

noncomputable def omOf (PP : DB C V → Prop) (ht : DB C V → ℝ) (w : ℝ) (D : DB C V) : ℝ :=
  if PP D then w - ht D else 0

structure Levels (PP : DB C V → Prop) (ht : DB C V → ℝ) (Rc : DB C V) (s : ℕ)
    (a e gLo gHi r : ℝ) : Prop where
  top : ∀ D, PP D → 0 ≤ ht D ∧ ht D ≤ a + e
  lo : ∀ t ∈ Set.Icc 0 e, Bil (Cre (fun D => PP D ∧ t ≤ ht D) Rc s) gLo
  hi : ∀ t ∈ Set.Ioc e (a + e), Bil (Cre (fun D => PP D ∧ t ≤ ht D) Rc s) gHi
  rem : ∀ t ∈ Set.Icc 0 (a + e), Rem (fun D => PP D ∧ t ≤ ht D) Rc r

def CallOk (om : DB C V → ℝ) (om' : V → DB C V → ℝ) (Rc : DB C V) (j : C) (q : ℕ)
    (w r c : ℝ) : Prop :=
  ∀ E : DB C V, E j = none → Rc.Within E → Loose Rc E q →
    ∃ (Rm : Set V) (cost : V → ℝ), (chance Rm : ℝ) ≤ r ^ 2 ∧ (∀ u, 0 ≤ cost u) ∧
      (∑ u, cost u) / Fintype.card V ≤ c ∧ ∀ u,
        (om' u (E.put j u) ≤ om E ∧ om E ≤ om (E.put j u)) ∨
        (u ∈ Rm ∧ om' u (E.put j u) ≤ om (E.put j u) ∧ 1 ≤ om E) ∨
        (∃ τ > 0, om' u (E.put j u) ≤ om (E.put j u) - τ ∧ w * (w - τ) / τ ≤ cost u)

structure LayerOut (om : DB C V → ℝ) (Rc : DB C V) (Ψ : B → (C → V) → ℂ)
    (Ψ' : B → (C → V) → ℂ) (U k : ℕ) (gain : ℝ) : Prop where
  nrm_eq : nrm Ψ' = nrm Ψ
  pot_le : √(pot om Rc Ψ') ≤ √(pot om Rc Ψ) + gain * √(nrm Ψ)
  occ_le : occ Rc Ψ' ≤ occ Rc Ψ + k * nrm Ψ
  thin : Thin Rc (U + k) Ψ'

structure Frame (C V L : Type) where
  cells : L → DB C V
  step : L → C → V → L
  Inv : ℕ → L → Prop
  om : L → DB C V → ℝ
  luck : DB C V → C → ℝ
  (q n : ℕ)
  (w r ρ cl : ℝ)
  (G charge : ℕ → ℝ)
  gains : ℕ → ℕ → ℝ

structure Frame.Ok (X : Frame C V L) : Prop where
  cells_step : ∀ l j v, X.cells (X.step l j v) = (X.cells l).put j v
  inv_step : ∀ i l j v, X.Inv i l → i < X.n → X.cells l j = none → X.Inv (i + 1) (X.step l j v)
  size : ∀ i l, X.Inv i l → (X.cells l).AtMost i
  range : ∀ i l D, X.Inv i l → i ≤ X.n → 0 ≤ X.om l D ∧ X.om l D ≤ X.w
  rate : ∀ i l s, X.Inv i l → i ≤ X.n → s ≤ X.q + X.n → Rate (X.om l) (X.cells l) s (X.G s) X.ρ
  call : ∀ i l j, X.Inv i l → i < X.n → X.cells l j = none →
    CallOk (X.om l) (fun v => X.om (X.step l j v)) (X.cells l) j X.q X.w X.r
      (X.cl * X.luck (X.cells l) j + X.charge i)
  luck0 : ∀ D j, D j = none → 0 ≤ X.luck D j
  signs : 0 ≤ X.w ∧ 0 ≤ X.r ∧ 0 ≤ X.ρ ∧ 0 ≤ X.cl ∧ (∀ s, 0 ≤ X.G s) ∧ ∀ i, 0 ≤ X.charge i
  gains0 : ∀ ql dl, 0 ≤ X.gains ql dl
  gains_step : ∀ ql dl k, ql ≤ X.q → k ≤ ql → 1 ≤ dl →
    X.G (X.n + (X.q - ql) + k) * √(2 * k) + Real.pi * X.ρ * k + X.gains (ql - k) (dl - 1) ≤
      X.gains ql dl

noncomputable def Frame.left (X : Frame C V L) (i nl : ℕ) : ℝ :=
  ∑ m ∈ range nl, (X.charge (i + m) + X.w * X.r ^ 2)

noncomputable def Frame.bound [AddCommGroup V] (X : Frame C V L) (P : Prog C V W K) (l : L)
    (i ql dl nl : ℕ) (Ψ : Reg C V W K → (C → V) → ℂ) : ℝ :=
  X.gains ql dl * √(nrm Ψ) + X.w * X.r * √(nl * (occ (X.cells l) Ψ + ql * nrm Ψ)) +
    √(pot (X.om l) (X.cells l) Ψ + X.cl * jscore P (fun _ => 0) X.luck Ψ (X.cells l) +
      X.left i nl * nrm Ψ)

inductive Reach (wt : DB C V → C → ℝ) : ℕ → DB C V × (C → ℝ) → Prop
  | start : Reach wt 0 (fun _ => none, fun _ => 0)
  | step {i l} (j : C) (v : V) : Reach wt i l → l.1 j = none →
      Reach wt (i + 1) (l.1.put j v, Function.update l.2 j (wt l.1 j))

def Wit (S : System C V) (D : DB C V) (c c' : C) : Prop :=
  c ≠ c' ∧ ∃ u u', D c = some u ∧ D c' = some u' ∧ S.label c = S.label c' ∧ S.key c u = S.key c' u'

structure Params where
  (r2 r gLo gHi lamB a e e0 e3 e4 μ3 : ℝ)
  (μ μ4 : ℕ → ℝ)

noncomputable def Params.w (p : Params) : ℝ := 1 + p.a + p.e

noncomputable def Params.lam (p : Params) : ℝ := p.lamB + 2 * p.r2

noncomputable def inWt (S : System C V) (t : C → ℝ) (D : DB C V) (ch : S.Ch) : ℝ :=
  ∑ c, if c ∈ S.rd D ch ∧ c ≠ S.last ch then t c else 0

noncomputable def ht (S : System C V) (p : Params) (l : DB C V × (C → ℝ)) (D : DB C V) : ℝ :=
  if S.ST D then p.a + p.e0 + (if ∃ c c', Wit S D c c' ∧ l.1 c ≠ none then p.e3 else 0) +
    (if ∃ c c', Wit S D c c' ∧ l.1 c ≠ none ∧ l.1 c' ≠ none then p.e4 else 0)
  else sSup {x | ∃ ch, S.bad D ch ∧ x = inWt S l.2 D ch + if l.1 (S.last ch) = none then 0 else p.a}

structure Counts (S : System C V) (q n : ℕ) (wt luck : DB C V → C → ℝ) (p : Params) : Prop where
  signs : 0 ≤ p.r2 ∧ 0 ≤ p.r ∧ 0 ≤ p.gLo ∧ 0 ≤ p.gHi ∧ 0 ≤ p.lamB ∧ 0 < p.a ∧ 0 ≤ p.e0 ∧
    0 ≤ p.e3 ∧ 0 ≤ p.e4 ∧ p.e0 + p.e3 + p.e4 ≤ p.e ∧ 0 ≤ p.μ3 ∧ (∀ i, 0 ≤ p.μ i) ∧
    (∀ i, 0 ≤ p.μ4 i) ∧ ∀ D j, 0 ≤ wt D j
  keys : ∀ j k, (chance {u | S.key j u = k} : ℝ) ≤ p.r2
  inside : ∀ D ch, S.bad D ch → S.last ch ∈ S.rd D ch ∧ ∀ c ∈ S.rd D ch, D c ≠ none
  lemmaL : ∀ (D : DB C V) ch j, ¬ S.ST D → j ∉ S.rd D ch →
    (S.bad (D.drop j) ch ↔ S.bad D ch) ∧ S.rd (D.drop j) ch = S.rd D ch
  creLo : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
    (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u))) √(p.gLo ^ 2 + p.lamB * s)
  creHi : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
    (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)) ∧ S.last (pick (E.put j u)) ≠ j)
    √(p.gHi ^ 2 + p.lamB * s)
  removal : ∀ (E : DB C V) ch j, ¬ S.ST E → S.bad E ch → E j = none →
    (chance {u | ¬ S.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} : ℝ) ≤ p.r ^ 2
  weights : ∀ i l D ch, Reach wt i l → i ≤ n → ¬ S.ST D → S.bad D ch → inWt S l.2 D ch ≤ p.e0
  inner : ∀ i l (E : DB C V) j, Reach wt i l → i < n → l.1.Within E → E j = none →
    Loose l.1 E q → (chance {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} : ℝ) ≤ p.μ i * wt l.1 j
  luck : ∀ (D D' : DB C V) j, D.Within D' → D' j = none → (S.lastChance D' j : ℝ) ≤ luck D j
  third : 0 < n → q * p.r2 ≤ p.μ3 * p.e3
  fourth : ∀ i < n, i * p.r2 ≤ p.μ4 i * p.e4

noncomputable def ampG (g lam r : ℝ) (q d n : ℕ) : ℝ :=
  √(2 * min d q * q * (g ^ 2 + lam * (q / 2 + n))) + q * (√lam + Real.pi * r)

noncomputable def ampLeft (g lam r : ℝ) (q n ql dl : ℕ) : ℝ :=
  √(min dl ql * (2 * ql * (g ^ 2 + lam * n) + lam * (q ^ 2 - (q - ql) ^ 2))) +
    ql * (√lam + Real.pi * r)

noncomputable def coreBound (p : Params) (q d n : ℕ) (xSq : ℝ) : ℝ :=
  (p.w + p.e) * ampG p.gLo p.lam p.r q d n + p.a * ampG p.gHi p.lam p.r q d n +
    p.w * p.r * √(n * q) + √(p.w * (1 + p.e) / p.a * xSq +
      ∑ i ∈ range n, (p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i) + p.w * p.r ^ 2))

noncomputable def coreFrame (S : System C V) (q n : ℕ) (wt luck : DB C V → C → ℝ) (p : Params) :
    Frame C V (DB C V × (C → ℝ)) where
  cells l := l.1
  step l j v := (l.1.put j v, Function.update l.2 j (wt l.1 j))
  Inv := Reach wt
  om l := omOf S.PP (ht S p l) p.w
  luck := luck
  q := q
  n := n
  w := p.w
  r := p.r
  ρ := (p.w + p.e + p.a) * p.r
  cl := p.w * (1 + p.e) / p.a
  G s := (p.w + p.e) * √(p.gLo ^ 2 + p.lam * s) + p.a * √(p.gHi ^ 2 + p.lam * s)
  charge i := p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i)
  gains ql dl := (p.w + p.e) * ampLeft p.gLo p.lam p.r q n ql dl +
    p.a * ampLeft p.gHi p.lam p.r q n ql dl

noncomputable def liftParams (N : Nums) (q n : ℕ) (a e : ℝ) : Params where
  r2 := N.r2
  r := r0 N
  gLo := √N.κ + √(N.R * (q + n) * N.cc)
  gHi := √0 + √(N.R * (q + n) * N.cc)
  lamB := (N.β * N.n0 + 1) * N.r2
  a := a
  e := e
  e0 := e / 2
  e3 := e / 4
  e4 := e / 4
  μ3 := 4 * q * N.r2 / e
  μ i := 2 * (N.n0 + N.R + 1) * N.β * (q + i) * N.r2 / e
  μ4 i := 4 * i * N.r2 / e

end Aggregate.Iop.Oracle.Flow
