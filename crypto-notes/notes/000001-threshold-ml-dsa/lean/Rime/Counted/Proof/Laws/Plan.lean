import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Library.Programs.LawValue
open Cost Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call)
open Rime.Shake (spot)
variable (x : Caps) {I' Q' α' Z Z' Z₁ : Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {V₁ : Z₁ → Type}

abbrev kemP := limited (toKem x.T (Model.claim x.weak) x.U x.dl) Keygen.Op.isOra (ops x) (noOp x)
abbrev pairP (j : ℕ) (m : Fin x.W.qRun) := limited (toPair' x j m) (fun _ => false) (ops x) (noPair x)
abbrev prfP := limited (toPrf x.T (Model.claim x.weak) x.U x.dl) Keygen.Op.isOra (ops x) (noOp x)
abbrev bottomP := limited (bottom x.T x.U x.dl) Keygen.Op.isOra (ops x) (noOp x)
abbrev sumsP := limited (Share.toSums (W := x.W) x.U) Dealt.Call.isOra (2 * x.N + 2) (noDealt x)
abbrev kem₁ (r j : ℕ) (m : Fin x.W.qRun) := ((upChain x r).comp (kemP x)).comp (pairP x j m)
abbrev prf₁ (r : ℕ) (i : HiddenKey x.G) := ((upChain x r).comp (prfP x)).comp (toKey x.W₀.prf i)
abbrev lat₁ (r : ℕ) := (((upChain x r).comp (bottomP x)).comp (sumsP x)).comp (idealL x)
abbrev Solve (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) :=
  Layer (Key × Mat) (Core.Call.Reply (t := .cells x.ρ.t)) (Bytes × Bytes) I' R' α'
abbrev endP (M : Solve x I' R' α') := limited M Core.Call.isOra (x.ρ.K * (4 * x.N + 10)) (noCore x)
@[reducible] def pinned (M : Solve x I' R' α') (y : (Key × Mat) × M.σ) : Solve x I' R' α' := { M with first := fun _ => pure y }
abbrev keyAt (rho : Key) (i : Mat × Vec 6 Fq) := pinned x (Core.toKey (frame x) (.claim x.weak))
  ((rho, i.1), ⟨rho, i.1, none, fun _ => i.2, none, false, [], fun _ => none⟩)
abbrev sisAt (rho : Key) (i : Mat × Vec 6 Fq) := pinned x (Core.toSis (frame x))
  ((rho, i.1), ⟨rho, i.1, none, (i.2 - ·), none, false, [], fun _ => none⟩)
def fWay (y : Bytes) : Own x Out := oraWay x false (.f y)
abbrev keyOn (r : ℕ) (rho : Key) (i : Mat × Vec 6 Fq) := (latChain x r).comp (endP x (split (keyAt x rho i) (Piece.law x.L) (fWay x)))
abbrev sisOn (r : ℕ) (rho : Key) (i : Mat × Vec 6 Fq) := (latChain x r).comp (endP x (sisAt x rho i))
instance {r rho i} : Merges x (keyOn x r rho i).V := inferInstanceAs (Merges x (Two (Two (Boxed x) Nothing) (Piece.Ans x.L)))
instance {r rho i} : Merges x (sisOn x r rho i).V := inferInstanceAs (Merges x (Two (Two (Boxed x) Nothing) Nothing))

def join (g : (z : Z) → Prog Z₁ V₁ (V z)) (g' : (z : Z') → Prog Z₁ V₁ (V' z)) : (z : Z ⊕ Z') → Prog Z₁ V₁ (Two V V' z)
  | .inl z => g z | .inr z => g' z
def void : (e : _root_.Empty) → Prog Z₁ V₁ (Nothing e) := fun e => e.elim
def upWay : (z : _root_.Empty ⊕ _root_.Empty) → Own x (Two Nothing Nothing z) := join void void
abbrev kemWay := join (join (upWay x) (boxWay x false)) (V' := fun _ : Fin x.W.qRun => Dig) (pairWay x)
abbrev prfWay := join (join (upWay x) (boxWay x false)) (V' := fun c : HiddenKey x.G × Use => c.2.Ans) (keyWay x)
abbrev latWay := join (join (join (upWay x) (boxWay x true)) (sideWay x)) (V' := Nothing) void
def Called : Share.Low x.ρ x.W → Prop | .f _ | .mk .. => False | _ => True
abbrev All : Z → Prop := fun _ => True
abbrev latP : (((_root_.Empty ⊕ _root_.Empty) ⊕ Ora x.T ⊕ Cell x.G) ⊕ Share.Low x.ρ x.W) ⊕ _root_.Empty → Prop := Sum.elim (Sum.elim All (Called x)) All

structure Ready (X : Chain x I' R' α') [Merges x X.V] (at₀ : X.σ → Option Key) (ρ₀ : Option Key) (A : Mat) (i : I') (Inv : X.σ → Prop) : Prop where
  first : Leaves (Inv ·.2) ((merged x X).first i)
  moves : ∀ y s, Inv s → Leaves (Inv ·.2) ((merged x X).host (.inr y) s)
  still : ∀ z s, Leaves (·.2 = s) ((merged x X).host (.inl z) s)
  kept : ∀ s, Inv s → at₀ s = ρ₀
  mat : ∀ rho s F, Inv s → Library.Programs.Yields (merged x X) s (fun _ _ => False) F (.inl (.a rho))
    (if ρ₀ = some rho then A else fun r c => Wide.intt (Wide.rej (F (.xof (spot (rho, r, c))))))
end Rime.Counted.Laws
