import Nilas.Statement.Scheme
import Nilas.Statement.QuantumU
/-! # Nilas in the common game, against quantum adversaries

`BoundQuantum` is the claim of `Nilas.Statement.Scheme` at the classical shadow of a quantum adversary, for Theorems A and B.
`Solvers` says that each reduction of the claim, run on `toGame M A`, is a quantum program around the adversary in the sense of
`Common.Hop.Reduction`, with the routine, tables and counts of quantum calls that `Nilas.Solvers` and `Nilas.U.Solvers` give it.
Their prices stand here too. The rules of the model `M` are code of the reduction, so the claim says something only for a
model whose rules are cheap to test. No machine is corrupt at the start, the assumptions are those that
`Nilas.Statement.Scheme` names, and the figures at the rows are given for Theorem A alone. -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ} (M : Threshold.Model (scheme P I n))

/-- The reduction `F` of Nilas's game, run on `toGame M A`, answers a call of an oracle by the routine of `F`. It makes `k` calls
for a call and `c` for a slot of the usual model. A move is charged the calls of `toGame` and two moves of `F`, of `m` calls each,
which is a loose count, since `toGame` makes one move at most. -/
def Solves {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool)
    (F : Adversary P I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k m c : ℕ) : Prop :=
  ∃ (σ : Type) (first host last : _) (data : σ → Unit × T) (ans : _),
    (∀ x s, host (.oracle x) s = (·, s) <$> right (route (data s).2 x)) ∧
    Hop.Reduction (⟨σ, Empty ⊕ Z, Two Nothing V, laws (V₀ := Nothing) (fun e => e.elim) ν, first, host, last⟩ :
        Layer (((Rho × Mat) × List I.PK) × (Fin n → Option (Machine P I n))) (Threshold.Move.Reply (S := scheme P I n))
          (Claim I n) I' R' α')
      Threshold.Move.isOracle o' (fun A => F (toGame M A)) data (fun t => fits t.2) ans (kinds P) k ((P.T + 2) * k + 2 * m) c
/-- The common game answers a call of an oracle by that one call, and the six reductions are solvers. The cuts change nothing
by `Nilas.Solvers` and `Nilas.U.Solvers`, since `toGame` keeps the number of signatures (`Carries`). -/
def Solvers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] [Inhabited I.Sig] (W : Widths)
  (σ0 : ℝ × ℝ) (n U w qI : ℕ) (M : Threshold.Model (scheme P I n)), Bounded I qI →
  Law.Pointwise Threshold.Move.isOracle (fun _ => true) 1 M.answer ∧
  (∀ p, Solves M Point.law Sum.isLeft (toEuf P I n p) (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x))
    1 (perMove P n qI) 1) ∧
  Solves M Point.law (fun _ : Bytes => true) (fun 𝒜 => toMsis P I n (cut w 𝒜)) (fun _ : Unit => True)
    (fun _ x => plainly P I [] (.inl x)) 1 (perMove P n qI + 3 * w) 1 ∧
  (∀ u, Solves M (laws Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (Small P U) (fromTables P I) 2 (perMove P n qI + 2 * (P.cap + 7 * w + 2)) 3 ∧
    Solves M (laws Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (Small P U) (fromTables P I) 2 (perMove P n qI + 2 * (P.cap + 3 * w + 2)) 3) ∧
  (∀ u, Solves M (laws (Nilas.U.Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Many.toKeyT W σ0 U u (Nilas.U.toCoreU P I U n none u (cut w 𝒜)) i.1 i.2)
    (Nilas.U.SmallU P U) (Nilas.U.fromBox P I) 2 (Nilas.U.perMoveU P n U w qI) 3) ∧
  ∀ g, Solves M (laws (Nilas.U.Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
      Many.toSisMany W U (Many.cut w (Nilas.U.toCoreU P I U n (some g) 0 (cut w 𝒜)).out) i.1 i.2)
    (Nilas.U.SmallU P U) (Nilas.U.fromBox P I) 2 (Nilas.U.perMoveU P n U w qI) 3
/-- **Against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers and `h` classical calls. The
game and the reductions run its classical shadow. Theorem B's side asks that each output names a list of distinct keys. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] [Inhabited I.Sig] (W : Widths)
  (eS μ : ℝ) (n qS U w qI q d h : ℕ) (M : Threshold.Model (scheme P I n))
  (A : Quantum.Attacker (((Rho × Mat) × List I.PK) × (Fin n → Option (Machine P I n))) (Threshold.Move (scheme P I n))
    Threshold.Move.Reply (Claim I n)),
  (signer P).Fit W eS μ → Bounded I qI → Moved A.shadow qS U w → A.Caps Threshold.Move.isOracle 1 q d h →
  let v := (Rules.quantum q d h).under id ((P.T + 2) * qS)
  let twins := v.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
  adv M (short M) A.shadow ≤ rulesSide P I W eS μ n qS U w qI (toGame M A.shadow) v + twins ∧
    ∀ σ0, Many.Splits (signer P) W σ0 → (∀ i, Leaves (fun c => c.origin.key.keys.Nodup) (A.shadow i)) →
      adv M (short M) A.shadow ≤ Nilas.U.rulesSide P I U W σ0 eS μ n 1 qS w qI (toGame M A.shadow) v + twins
/-- **At the rows against quantum adversaries**: the figures of `Nilas.AtRowsQuantum`, where `N` also bounds the calls of
`toGame`, and `N^3 / 2^508` for the collision. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ) (M : Threshold.Model (scheme (rowParams w T) (stock L) n))
  (A : Quantum.Attacker (((Rho × Mat) × List (stock L).PK) × (Fin n → Option (Machine (rowParams w T) (stock L) n)))
    (Threshold.Move (scheme (rowParams w T) (stock L) n)) Threshold.Move.Reply (Claim (stock L) n)),
  A.Caps Threshold.Move.isOracle 1 q d h → Moved A.shadow qS U m →
  q + h + (own (rowParams w T) n qS m (2 * L + 4) + (T + 2) * qS) ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
  let 𝒜 := toGame M A.shadow
  adv M (short M) A.shadow ≤ outer w T L n 𝒜 m + 1.006 * lattice w T L n U 𝒜 +
    N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 + N ^ 3 / 2 ^ 508
end Nilas.Shared
