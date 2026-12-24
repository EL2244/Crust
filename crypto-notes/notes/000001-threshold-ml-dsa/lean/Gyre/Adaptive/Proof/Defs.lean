import Gyre.Adaptive.Proof.Agree
import Gyre.Adaptive.Proof.Luck
import Gyre.Engine.Proof.CarryDefs
/-! # Carrying a win from the real game to the middle game: definitions and steps -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)

/-! ## The middle game -/
abbrev Side (p : Setup) := (Cache p × ℕ) × ℕ × List Bytes
def eager (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (u : Inner p) : Hook p Empty (fun _ => Unit) (Side p) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$>
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N k.2.2 (image (E k.2.2) k.key) call u s sid j V note v
      z.1).serve (fun x (l : ℕ × List Bytes) => pure (opensOf G H E k x (δ l.1), l.1 + 1, x.2 :: l.2)) z.2
def hostMiddle (g : ℕ) {N : ℕ} (k : KeyDraw) (δ : Fin N → G.Draw) : Move p → (State p × Inner p) × Side p →
    Act p Empty (fun _ => Unit) (List Fq × (State p × Inner p) × Side p) :=
  answer Γ H E (eager G H E g N k fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
    fun j s u z => mend Γ H E g k.2.2 (image (E k.2.2) k.key) j s u z.1
def middle (g N : ℕ) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) :
    Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × (State p × Inner p) × Side p) :=
  aside Ask.law (𝒜.serve (hostMiddle G H E g k δ) ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), ([], 0), 0, []))
/-- The win of the middle game. -/
def Forged (k : KeyDraw) (x : Name p × Bytes × Sig) (z : Side p) : Prop :=
  Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) x.2.1 x.2.2 ∧ x.2.1 ∉ z.2.2
def middleWins (g N : ℕ) (𝒜 : Adversary p) : ℝ :=
  letI := G.fin; letI := G.inh
  Env.closed.Pr do
    let x ← sample (unif (Coins p × KeyDraw × (Fin N → G.Draw)))
    let y ← middle G H E g N 𝒜 x.1 x.2.1 x.2.2
    pure (Forged H E x.2.1 y.1 y.2.2)
/-- The real game is won without luck, under key number `g`. -/
def Won (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (ω : Coins p) (x : Name p × Bytes × Sig) (s : State p)
    (F : Finset (Party p)) : Prop :=
  Valid H (x.1.rho, E x.1.rho) x.1.t x.2.1 x.2.2 ∧ (∃ i, (s.stored i x.1).isSome) ∧ ¬ Excused s F x.1 x.2.1 ∧
    s.born[g]? = some x.1.members ∧ (s.first.map (·.2.2)).sum ≤ N ∧ ¬ Lucky Γ H E ω s
/-- The heart of the proof. -/
def Carries : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (g N : ℕ), p.Ok → p.C = ∅ →
  (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => Common.ind (Won Γ H E g N ω y.1 y.2.1.1 y.2.1.2.fallen)) ≤
    ENNReal.ofReal (middleWins G H E g N 𝒜)

/-! ## The falls of a run -/
/-- The party, the state without its stored shares, and the vectors that spent batches have opened. -/
abbrev Fall (p : Setup) := Party p × State p × (Sid p → View p → List Fq)
def blank (s : State p) : State p := { s with disk := [] }
def cut (g : ℕ) (s : State p) (aim : Sid p → View p → List Fq) : Sid p → View p → List Fq := fun sid V =>
  if Spent g s sid ∧ ∃ k, (sid, V, k) ∈ s.first then aim sid V else []
def fell (l : List (Fall p)) : Finset (Party p) := (l.map (·.1)).toFinset
variable (Γ) in
def solution (g : ℕ) (u : Inner p) (x : Fall p) : Fin p.procs → Rows p Fq := least (Solves Γ H E g x.2.2 u.fallen u.coins x.2.1)
variable (Γ) in
/-- What a fall does to the inner state of the reduction. -/
def after (g : ℕ) (u : Inner p) (x : Fall p) : Inner p :=
  let ω := plus u.coins (solution Γ H E g u x) (dent u.fallen x.1)
  ⟨insert x.1 u.fallen, ω, fun y => u.extra y + if Spent g x.2.1 y.1 then shift Γ H E u.fallen u.coins ω y else 0⟩
variable (Γ) in
def innerAt (g : ℕ) (ω : Coins p) (l : List (Fall p)) : Inner p := l.foldl (after Γ H E g) ⟨∅, ω, 0⟩

/-! ## Records and linked coins -/
/-- The dealers of a batch that never fall, with their processes. -/
def Deals (F : Finset (Party p)) (b : Used p) (i : Party p) (m : ℕ) : Prop :=
  ∃ D h V, b.view = .dealt D h :: V ∧ i ∈ D ∧ i ∉ F ∧ b.sid.2 i = some m
variable (Γ) in
structure Formed (F : Finset (Party p)) (π : Record p) (N : ℕ) : Prop where
  key : π.key.sid.1 = .keygen
  uses : ∀ b ∈ π.uses, ∃ name w B, b.sid.1 = .sign name w B
  nodup : (π.batches.map (·.sid)).Nodup
  head : ∀ b ∈ π.batches, ∃ D h V, b.view = .dealt D h :: V ∧ p.T ≤ #D ∧ (skeleton Γ H E b.sid b.view).2 = true ∧
    (skeleton Γ H E b.sid b.view.dropLast).2 = false ∧
    (∀ i ∈ D, i ∉ F → (∃ k ∈ h i, k.points = none ∧ k.rows = rowsOf b.sid) ∧ ∃ m ∈ b.sid.2 i, m < p.procs) ∧
    ∀ i ∈ D, i ∈ F → ∃ k ∈ h i, k.points.isSome ∨ ∃ m ∈ b.sid.2 i, ∀ b' ∈ π.batches, ∀ i', ¬ Deals F b' i' m
  apart : ∀ b ∈ π.batches, ∀ b' ∈ π.batches, ∀ i i' m, Deals F b i m → Deals F b' i' m → b = b' ∧ i = i'
  calls : π.calls.Nodup ∧ π.calls.length ≤ N ∧ ∀ c ∈ π.calls, ∃ b ∈ π.uses, b.sid = c.1
/-- The coefficients of `bump F`. -/
def bumpCoef (F : Finset (Party p)) : Poly p := fun k => (bump F).coeff k
/-- How the real coins `ω₁` stand to the last coins `ω₂`, the key `k` and the draws `δ` of the middle game. -/
structure Linked (F : Finset (Party p)) (π : Record p) {N : ℕ} (ω₁ ω₂ : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) : Prop where
  moved : ∃ W, ω₁ = plus ω₂ W (bumpCoef F) ∧ ∀ n : Fin p.procs, W n = 0 ∨ ∃ b ∈ π.batches, ∃ D h V i, b.view = .dealt D h :: V ∧
    Deals F b i n ∧ ∀ k ∈ h i, total k.gamma (trim k.rows (W n)) = 0
  true : ∀ b ∈ π.batches, ∀ D h V s1, b.view = .dealt D h :: V → (clear Γ H E ω₁ b.sid D h s1).True V →
    ∀ s2, (clear Γ H E ω₂ b.sid D h s2).True V
  key : TrueView Γ H E ω₁ π.key.sid π.key.view → (materialOf ω₁ π.key).isSome → materialOf ω₁ π.key = some k.material
  ready : ∀ b ∈ π.uses, TrueView Γ H E ω₁ b.sid b.view → ∀ name w B, b.sid.1 = .sign name w B →
    ∀ (j : Fin N) a, π.calls[j.val]? = some (b.sid, a) → ∀ r ∈ (readyOf E ω₁ b)[a]?, r = G.ready (E name.rho) (Γ.pub r) (δ j)
def ThetaExists : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (N : ℕ) (F : Finset (Party p)) (π : Record p), Bound F →
  Formed Γ H E F π N → ∃ Θ : Coins p × KeyDraw × (Fin N → G.Draw) ≃ Coins p × KeyDraw × (Fin N → G.Draw), ∀ x,
    Linked G H E F π (Θ x).1 x.1 x.2.1 x.2.2
variable (Γ) in
/-- The state can still end in a run that is counted: only parties of `F` fall, no luck, the record `π`, at most `N` attempts. -/
def Hopeful (g N : ℕ) (F : Finset (Party p)) (π : Record p) (ω : Coins p) (s : State p) : Prop :=
  Reached Γ H E ω F s ∧ ∃ s', Later Γ H E ω F s s' ∧ ¬ Lucky Γ H E ω s' ∧ record Γ H E g s' = π ∧ (s'.born[g]?).isSome ∧
    (s'.first.map (·.2.2)).sum ≤ N
def HopefulFormed : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E (g N : ℕ) (F : Finset (Party p)) (π : Record p) ω s, Bound F →
  Hopeful Γ H E g N F π ω s → Formed Γ H E F π N
def KeyIs : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (F : Finset (Party p)) (π : Record p) (ω₁ ω₂ : Coins p)
  (k : KeyDraw) (δ : Fin N → G.Draw) s i name, Bound F → Linked G H E F π ω₁ ω₂ k δ → Hopeful Γ H E g N F π ω₁ s →
  (s.stored i name).isSome → s.born[g]? = some name.members →
    name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key ∧ (fun c => (keyPoly Γ H E ω₁ name c).eval 0) = modq k.key.1
end Gyre.Adaptive
