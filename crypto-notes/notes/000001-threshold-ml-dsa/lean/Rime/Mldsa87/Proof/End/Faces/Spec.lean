import Rime.Mldsa87.Masked.Statement
import Rime.Mldsa87.Proof.ForgeShape
/-! # The masked form at ML-DSA-87: the reductions of the end at key-only forgery, on typed oracles

Four lists the four reductions of this end: the forger that sees all of t, the same forger on a fresh low part of t,
and the two distinguishers of MLWE that judge them. At an input of 1,088 bytes a forger first asks for the digest of μ
and then for the hash, so its routine makes up to two calls of the problem's hash. The limits of
Rime.Mldsa87.Masked.Statement.Solvers hold, and the counts of own calls are loose. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
section
open Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Solver with adds, where a routine makes at most n calls of the problem's hash. -/
def SolverAt (n : ℕ) (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k w : ℕ) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) n) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (∀ code : (β : Type) → β → A.S.V, (∀ x, o x → Injective (code (R x))) →
      (∀ y, Reached o ans y → Injective (code (Two R' L.V y))) → A.Usual o (fun x => code (R x)) q d h →
      ∃ (B : Quantum.Attacker Unit (Q' ⊕ L.Z) (Two R' L.V) α') (e : A.S.V ≃+ B.S.V) (side : ∀ z, L.V z → A.S.V),
        let enc := Hop.codes (fun y => code (R' y)) side
        (∀ y, Reached o ans y → m y ∧ Injective (enc y)) ∧
        B.Meets (fun _ => false) (Once (decide <| Reached o ans ·) fun y r => e (enc y r)) ((2 * k - 1) * q) ((2 * k - 1) * d) 0 ∧
        Alike (B.tree ()).skel (P.tree ()).skel ∧
        (∀ N, Sends o (fun j => (A.tree j).skel) N → Law.Calls m (B.tree ()).skel (w * (N + 2) + k * h)) ∧
        (∀ (σ : Type) (host : ∀ y, σ → PMF (Two R' L.V y × σ)) t, Still m host →
          lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
        ∀ (ν : ∀ y, PMF (Two R' L.V y)) (K : α' → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool),
          lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true)
end
/-- SolverAt 1 is Solver with adds, and each SolverAt gives Solver without. -/
def Weights : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' F
  (data : L.σ → T) fits k w, (SolverAt 1 L o o' F data fits k w ↔ Solver L o o' F data fits k w True) ∧
    ∀ n, SolverAt n L o o' F data fits k w → Solver L o o' F data fits k w False
open Rime.Mldsa87.End
variable {I Q α I₁ Q₁ α₁ I₂ Q₂ α₂ T₁ T₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- A claim on a layer, the marks on its problem's oracle, its run, its data and their cap. -/
abbrev OnRow (I : Type) {Q : Type} (R : Q → Type) (α : Type) := ∀ {I' Q' α' U : Type} {R' : Q' → Type} (X : Layer I R α I' R' α'),
  (Q' → Bool) → ((I → Prog Q R α) → I' → Prog Q' R' α') → (X.σ → U) → (U → Prop) → Prop
/-- The four reductions below the layers D, L and J, with their data. The two forgers meet P, and the two distinguishers
meet P'. -/
def Four (F : Core.Frame) (D : Layer I R α I₁ R₁ α₁) (L : Layer I₁ R₁ α₁ I₂ R₂ α₂)
    (J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)) (d₁ : D.σ → T₁) (d₂ : L.σ → T₂)
    (f₁ : T₁ → Prop) (f₂ : T₂ → Prop) (P P' : OnRow I R α) : Prop :=
  let M := Core.toMu F; let E (A : I → Prog Q R α) : KeyOnly := rename (M.run (J.run (L.run (D.run A))))
  P (D.comp (L.comp (J.comp (M.comp renamer)))) (fun _ => true) E
    (fun s => (d₁ s.1, d₂ s.2.1, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2))
    (fun d => f₁ d.1 ∧ f₂ d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.length ≤ 64) ∧
  P (D.comp (L.comp (J.comp (M.comp (renamer.comp filling))))) (fun _ => true) (fun A => fillLow (E A))
    (fun s => (d₁ s.1, d₂ s.2.1, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, ()))
    (fun d => f₁ d.1 ∧ f₂ d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64) ∧
  P' (D.comp (L.comp (J.comp (M.comp (renamer.comp (judging id)))))) (fun _ => false) (fun A => judge id (E A))
    (fun s => (d₁ s.1, d₂ s.2.1, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, ()))
    (fun d => f₁ d.1 ∧ f₂ d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64) ∧
  P' (D.comp (L.comp (J.comp (M.comp (renamer.comp (filling.comp (judging shownHigh))))))) (fun _ => false)
    (fun A => judge shownHigh (fillLow (E A))) (fun s => (d₁ s.1, d₂ s.2.1, (), (s.2.2.2.1.g, s.2.2.2.1.set), s.2.2.2.2.1, (), ()))
    (fun d => f₁ d.1 ∧ f₂ d.2.1 ∧ Written F.na d.2.2.2.1 ∧ d.2.2.2.2.1.length ≤ 64)
/-- The four rows in the form of the usual model, with k calls for a call and n own calls for a message. -/
def SecondEnd (F : Core.Frame) (D : Layer I R α I₁ R₁ α₁) (L : Layer I₁ R₁ α₁ I₂ R₂ α₂)
    (J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)) (o : Q → Bool) (d₁ : D.σ → T₁) (d₂ : L.σ → T₂)
    (f₁ : T₁ → Prop) (f₂ : T₂ → Prop) (k n : ℕ) : Prop :=
  Four F D L J d₁ d₂ f₁ f₂ (fun X o' G d f => SolverAt 2 X o o' G d f k n) fun X o' G d f => Solver X o o' G d f k n True
/-- The four rows in run r of the masked form. -/
def SecondEndMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let w := Share.work ρ; let F := Core.Many.frame ρ W x.tries
  SecondEnd F (toDealt (Masked.signer ρ W) C' ld r) (Share.toSums C') (Core.Many.toIdeal C') Call.isOra (·.2.1.data) (·.cells)
    (·.Fits ld) (Cells W.qC) (width (Masked.setting ρ W))
    (atop (Masked.setting ρ W) w 2 (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5))))
/-- The four rows at each row of parameters and each run. -/
def EndRows : Prop := Each fun _ _ C' ld x => ∀ r, SecondEndMasked C' ld x r
/-- The private oracles of the layers of this end are uniform. -/
def EndFlat : Prop := (∀ F, Flat (Core.toMu F).ν) ∧ Flat renamer.ν ∧ Flat filling.ν ∧ ∀ f, Flat (judging f).ν
end Rime.Mldsa87.MaskedForm.Bound
