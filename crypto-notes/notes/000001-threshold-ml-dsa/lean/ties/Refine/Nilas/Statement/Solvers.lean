import Refine.Nilas.Statement.GameU
import Nilas.Statement.QuantumU
import Common.Hops.Statement.Growing
/-!
# The solvers of the bounds on the code are quantum programs

In the quantum halves of `SecureAtRows`, `SecureStock` and `SecureStockU` each term runs a reduction of the model on `toModel mat` of a classical shadow,
which reads the oracles at all points of a layer. The claim here states both steps as one. Around a quantum adversary of the game of
`Statement/Game.lean`, each such term is the advantage of a quantum program with the adversary's calls and layers, and of a circuit of the usual
model. Calls are counted and gates are not. The private random functions, the memory of the tables and the draws that the reduction makes at a
corruption are not priced.
-/
noncomputable section
namespace Refine.Nilas.Direct
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code
variable {Y : Setting}

/-- The reduction `F` of the model, run on `toModel mat A`, answers a call of an oracle by the routine of `F`, with `k` calls. A slot of the usual
model costs `2 k` calls, and a move is charged two moves of `F`, of `m` calls each. -/
def Solves (mat : Rho × Mat → Rho → Mat) {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (o' : Q' → Bool) (F : Nilas.Adversary Y.P Y.I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Nilas.Point Bytes Y.P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k m : ℕ) : Prop :=
  ∃ (σ : Type) (first host last : _) (data : σ → Unit × T) (ans : _),
    (∀ x s, host (.point x) s = (·, s) <$> right (route (data s).2 x)) ∧
    Hop.Growing (⟨σ, Empty ⊕ Z, Two Nothing V, laws (V₀ := Nothing) (fun _ => .pure ()) ν, first, host, last⟩ :
        Layer ((Rho × Mat) × List Bytes) (Move.Reply (Y := Y)) Output I' R' α') Move.isOracle o'
      (fun A => F (toModel mat A)) data (fun _ t => fits t.2) ans (Nilas.kinds Y.P) k (fun N => 2 * m * (N + 2)) (2 * k)
open Fips204 in
/-- **The whole chain is quantum.** The six reductions of the model's forms of Theorems A and B of proofs/nilas.md and both forgers of
`Code.ForgersSolve`, with the routines and tables that `Nilas.Solvers`, `Nilas.U.Solvers` and `Code.ForgersSolve` name. -/
def Solvers : Prop := ∀ (Y : Setting) (mat : Rho × Mat → Rho → Mat) (W : ShortLived.Widths) (σ0 : ℝ × ℝ)
  (n U w qI : ℕ), Nilas.Bounded Y.I qI → let m := Nilas.perMove Y.P n qI
  (∀ p, Solves mat Nilas.Point.law Sum.isLeft (Nilas.toEuf Y.P Y.I n p) (fun _ : Unit => True)
    (fun _ x => Nilas.byOracle Y.P Y.I p [] (.inl x)) 1 m) ∧
  Solves mat Nilas.Point.law (fun _ : Bytes => true) (fun B => Nilas.toMsis Y.P Y.I n (Nilas.cut w B)) (fun _ : Unit => True)
    (fun _ x => Nilas.plainly Y.P Y.I [] (.inl x)) 1 (m + 3 * w) ∧
  (∀ u, Solves mat (laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toKey W (ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (m + 2 * (Y.P.cap + 7 * w + 2)) ∧
    Solves mat (laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toSis W (ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (m + 2 * (Y.P.cap + 3 * w + 2))) ∧
  (∀ u, Solves mat (laws (Nilas.U.Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
    (fun B (i : (Rho × Mat) × Vec 6 Fq) =>
      ShortLived.Many.toKeyT W σ0 U u (Nilas.U.toCoreU Y.P Y.I U n none u (Nilas.cut w B)) i.1 i.2)
    (Nilas.U.SmallU Y.P U) (Nilas.U.fromBox Y.P Y.I) 2 (Nilas.U.perMoveU Y.P n U w qI)) ∧
  (∀ g, Solves mat (laws (Nilas.U.Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
    (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.Many.toSisMany W U
      (ShortLived.Many.cut w (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 (Nilas.cut w B)).out) i.1 i.2)
    (Nilas.U.SmallU Y.P U) (Nilas.U.fromBox Y.P Y.I) 2 (Nilas.U.perMoveU Y.P n U w qI)) ∧
  ∀ Λ G p, Solves mat Nilas.Point.law Sum.isLeft (forger (Y := Y) Λ n p) (fun _ : Unit => True)
      (fun _ => byBlock Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))) 1 m ∧
    Solves mat Nilas.Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger (Y := Y) Λ n p B pk.1)
      (fun _ : Unit => True) (fun _ => byBlock Λ (R := IdealReplies) fun x =>
        (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*>
          call (R := Two IdealReplies _) (.inl (.inl (.inr x)))) 2 (2 * m)
/-- The cuts to `w` signatures change nothing for an adversary that outputs at most `w`. -/
def Cuts : Prop := ∀ (Y : Setting) (A : Adversary Y) qS U w, Moves A qS U w → ∀ mat n qI, Nilas.Bounded Y.I qI → let B := toModel mat A
  Nilas.cut w B = B ∧ (∀ u, ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B) = Nilas.toCore Y.P Y.I n U u B) ∧
    ∀ g, ShortLived.Many.cut w (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 B).out = (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 B).out
end Refine.Nilas.Direct
