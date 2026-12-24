import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Proof.Costs.Spec
import Rime.Estimates.Repair.Proof.JoinSpecCd
import Rime.Proof.End.Faces.CountSpec
import Rime.Proof.End.Faces.SmallSpec
/-! # Suites 7 and 11: the end of the chain in key-only forgery

The end of the chain is the smaller of SelfTargetMSIS and forgery under a uniform key with all of t shown.
Rime.End.Keys and Hides bound the latter by key-only forgery of ML-DSA-65 and one term of its MLWE. Four lists the
four solvers that these bounds name: the forger, the same forger on a fresh low part of t, and the two distinguishers
of MLWE that judge them. Rows states them as quantum programs, Own counts their own calls by kinds of moves, and Sized
is the number of Proof.Statement.Small with this end. -/
open Rime.Bound Rime.Estimates.Bound Rime.Estimates.Recorded Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Costs Rime.Estimates.Repair.Recorded Rime.Estimates.Repair.Strict
noncomputable section
namespace Rime.Estimates.Repair.End
open Rime.Estimates.Bound (Reached Solver Written Clause Flat Choice Fit Capped Full)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.End
section
open Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Solver with the form in the usual model, where a routine makes at most n calls of the problem's hash. -/
def SolverAt (n : ℕ) (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : T → Prop) (k w : ℕ) (ok : Clause) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ ∃ ans c, c 1 = k ∧ L.Reads o o' data ans c ∧
  (∀ t x, o x → Law.Calls (onBelow fun _ => true) (ans t x) n) ∧ ∀ i (A : Quantum.Attacker I Q R α) q d h,
    let x := L.wrap fits ans data i; let P := A.wrap x
    (∀ N, A.Caps o 1 q d h → Sends o A.shadow N → Same (F A.shadow i) (aside L.ν (P.shadow ())) ∧
      P.Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧ x.Counted o o' A.shadow (w * (N + 2)) ∧
      (P.tree ()).Live m A.start (w * (N + 2) + k * h)) ∧
    (∀ code : (β : Type) → β → A.S.V, ok _ code → (∀ x, o x → Injective (code (R x))) →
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
/-- SolverAt 1 is Solver with that form, and each SolverAt gives Solver without it. -/
def Weights : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' F
  (data : L.σ → T) fits k w ok, (SolverAt 1 L o o' F data fits k w ok ↔ Solver L o o' F data fits k w True ok) ∧
    ∀ n, SolverAt n L o o' F data fits k w ok → Solver L o o' F data fits k w False ok
/-- A claim on a layer below the ideal box, with the marks on its problem's oracle, its run, its data and their cap. -/
abbrev OnBox (t : ℕ) := ∀ {I' Q' α' U : Type} {R' : Q' → Type}
  (Z : Layer Rest.Core.Shown (Rest.Core.Call.Reply (t := t)) (Bytes × Bytes) I' R' α'),
  (Q' → Bool) → (Rest.Core.Reader t → I' → Prog Q' R' α') → (Z.σ → U) → (U → Prop) → Prop
/-- The four solvers meet P, each at the calls of the problem's hash that a routine makes. -/
def Four (F : Rest.Core.Frame) (P : ℕ → OnBox F.t) : Prop := let M := Rest.Core.toMu F
  P 2 (M.comp renamer) (fun _ => true) (fun B => rename (M.run B)) (fun s => ((s.1.g, s.1.set), s.2))
    (fun d => Bound.Written F.na d.1 ∧ d.2.length ≤ 64) ∧
  P 2 (M.comp (renamer.comp filling)) (fun _ => true) (fun B => fillLow (rename (M.run B))) (fun s => ((s.1.g, s.1.set), s.2.1, ()))
    (fun d => Bound.Written F.na d.1 ∧ d.2.1.length ≤ 64) ∧
  P 1 (M.comp (renamer.comp (judging id))) (fun _ => false) (fun B => judge id (rename (M.run B)))
    (fun s => ((s.1.g, s.1.set), s.2.1, ())) (fun d => Bound.Written F.na d.1 ∧ d.2.1.length ≤ 64) ∧
  P 1 (M.comp (renamer.comp (filling.comp (judging shownHigh)))) (fun _ => false) (fun B => judge shownHigh (fillLow (rename (M.run B))))
    (fun s => ((s.1.g, s.1.set), s.2.1, (), ())) (fun d => Bound.Written F.na d.1 ∧ d.2.1.length ≤ 64)
variable [Caps] {I Q α U : Type} {R : Q → Type} {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
/-- The row below a layer D of key generation, with k calls for a call and n own calls for a move. -/
def Below (D : Layer I R α (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Masked.signer ρ W)) Dealt.Output) (o : Q → Bool)
    (data : D.σ → U) (fits : U → Prop) (k n : ℕ) (ok : Clause) (m : ℕ) : OnBox ρ.t := fun Z o' E d f =>
  let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  SolverAt m (D.comp (X.comp (L.comp (J.comp Z)))) o o' (fun A => E (J.run (L.run (X.run (D.run A)))))
    (fun s => (data s.1, (), s.2.2.1.cells, (), d s.2.2.2.2)) (fun e => fits e.1 ∧ Bound.Cells W.qC e.2.2.1 ∧ f e.2.2.2.2) k n ok
/-- The same for the signer with checks against faults. -/
def BelowLax (D : Layer I R α (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Strict.Masked.signer ρ W)) Dealt.Output)
    (o : Q → Bool) (data : D.σ → U) (fits : U → Prop) (k n : ℕ) (ok : Clause) (m : ℕ) : OnBox ρ.t := fun Z o' E d f =>
  let Y := laxFlags ρ W; let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  SolverAt m (D.comp (Y.comp (X.comp (L.comp (J.comp Z))))) o o' (fun A => E (J.run (L.run (X.run (Y.run (D.run A))))))
    (fun s => (data s.1, (), (), s.2.2.2.1.cells, (), d s.2.2.2.2.2)) (fun e => fits e.1 ∧ Bound.Cells W.qC e.2.2.2.1 ∧ f e.2.2.2.2.2) k n ok
/-- The row behind SHAKE256 on bytes, with no form in the usual model. -/
def Past (C : Whole.Coding (Masked.signer ρ W)) (whole : Bool) (D : Layer (Fin ρ.n → Option W.identity.VK) (Call.Reply (T := Masked.signer ρ W))
    (Forgery (Masked.setting ρ W)) (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Masked.signer ρ W)) Dealt.Output)
    (data : D.σ → U) (fits : U → Prop) (k n : ℕ) : OnBox ρ.t := fun Z o' E d f =>
  let B := Whole.toTyped C whole; let X := Shown.toShown C'; let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'
  Solver (B.comp (D.comp (X.comp (L.comp (J.comp Z))))) Whole.Ask.isOra o' (fun A => E (J.run (L.run (X.run (D.run (B.run A))))))
    (fun s => ((), data s.2.1, (), s.2.2.2.1.cells, (), d s.2.2.2.2.2)) (fun e => fits e.2.1 ∧ Bound.Cells W.qC e.2.2.2.1 ∧ f e.2.2.2.2.2)
    (Whole.weight whole k) (2 * n) False
/-- The four rows in each run: on typed oracles, with SHAKE128 under ExpandA, both for the signer with checks against
faults, and behind SHAKE256 on bytes. -/
def Rows (p : Wide.Route) : Prop := EachFlags fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let T := Masked.signer ρ W; let T' := Strict.Masked.signer ρ W; let w := Rest.Share.work ρ
  let F := Rest.Core.Many.frame ρ W x.tries; let k := p.width G
  let n := 16 + (ρ.n + 2) * (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))
  Four F (Below C' (p.S.toDealt T C' ld r) Call.isOra (p.data T C' ld ·.2.2) (p.fits ld) k (Bound.atop p.toRoute G w 2 n) p.codes) ∧
  Four F (Below C' (Wide.planted p T C' ld r) Wide.mark (Wide.stored p) (p.fits ld ·.1) k (Wide.atop p G w 2 n) p.codes) ∧
  Four F (BelowLax C' (p.S.toDealt T' C' ld r) Call.isOra (p.data T' C' ld ·.2.2) (p.fits ld) k (Bound.atop p.toRoute G w 2 (2 * n))
    p.codes) ∧
  Four F (BelowLax C' (Wide.planted p T' C' ld r) Wide.mark (Wide.stored p) (p.fits ld ·.1) k (Wide.atop p G w 2 (2 * n)) p.codes) ∧
  ∀ C whole, Four F fun _ => Past C' C whole (p.S.toDealt T C' ld r) (p.data T C' ld ·.2.2) (p.fits ld) k (Bound.atop p.toRoute G w 2 n)
/-- The private oracles of the new layers are uniform. -/
def Flats : Prop := (∀ F, Flat (Rest.Core.toMu F).ν) ∧ Flat renamer.ν ∧ Flat filling.ν ∧ ∀ f, Flat (judging f).ν
variable (p : Bound.Route)

/-- The own calls of the four solvers, by kinds of moves. -/
def Own : Prop := EachFlags fun ρ W C' ld x => ∀ r,
  let G := Masked.setting ρ W; let v := 3 * Rest.Share.work ρ + 16; let F := Rest.Core.Many.frame ρ W x.tries
  Four F fun _ _ _ _ _ _ Z o' _ _ _ => Spent p C' ld r costFlags ((p.S.toDealt (Masked.signer ρ W) C' ld r).comp
    ((Shown.toShown C').comp ((Rest.Share.toSums C').comp ((Rest.Core.Many.toIdeal C').comp Z)))) o'
    (total G 2 (2 * v) (W.qOff + 32 * ((x.tries + 1) * F.na) + 39))
/-- At 2^92 offers, 2^68 commitments, 2^64 sessions and moves that cost at most 2^60 steps of key generation, each of the four
solvers makes at most 3 · 2^92 calls of its own. The caps of the number do not bound this cost. -/
def Sizes : Prop := ∀ ρ, Ranged ρ → ∀ W : World ρ.n, W.qOff = 2 ^ 92 → W.qC = 2 ^ 68 → W.qS = 2 ^ 64 →
  let G := Masked.setting ρ W
  total G 2 (2 * (3 * Rest.Share.work ρ + 16)) (W.qOff + 32 * (513 * (W.qS * ρ.K)) + 39) (2 ^ 60 * keyed G) ≤ 3 * 2 ^ 92

/-- The advantage in the problem that hides the piece is at most δ, and so is the sum of the advantages on the way e to
key-only forgery. -/
def EndBox (e : Rime.Bound.Route) (F : Rest.Core.Frame) (weak : Bool) (E : Rest.Core.Reader F.t) (δ : ℝ) : Prop :=
  Piece.problem F.dist F.hints ((Rest.Core.toGrid F (.claim weak)).run E) ≤ δ ∧ e.gain (rename ((Rest.Core.toMu F).run E)) ≤ δ
/-- HardKey, and EndBox for the solvers of each run. -/
def Hard (e : Rime.Bound.Route) (ld : Fin ρ.n) (c : Win) (A : Attacker (Masked.signer ρ W)) (ε δ : ℝ) : Prop :=
  Bound.HardKey p _ c C' ld A ε δ ∧ ∀ r < W.qG, EndBox e (Rest.Core.Many.frame ρ W 512) (c = .weak)
    ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run ((Shown.toShown C').run ((p.S.toDealt _ C' ld r).run A)))) δ
/-- The number with this end: 64 δ in the inner game, and 64 δ + 2^-100 in the game with the specification's checks, under
the premises in the header of Proof.Statement.Small. -/
def Sized : Prop := ∀ e (δ : ℝ), 1 / 2 ^ 73 ≤ δ →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Bound.Foe _) q d h N,
  Bound.Fit C' ld → Bound.Capped W → Bound.Moved → Bound.Keeps A q d h N → ∀ c, Hard C' p e ld c A.shadow (δ / 2 ^ 29) δ →
    ((game _ c).chance A.shadow ≤ 64 * δ ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 64 * δ)) ∧
    (Plain.game _ c).chance A.shadow ≤ 64 * δ + 1 / 2 ^ 100 ∧
      (c = .released → (Plain.recorded _ Released).chance A.shadow ≤ 64 * δ + 1 / 2 ^ 100)
/-- At each row, with T - 1 corrupt parties, an adversary that makes no call and no move meets these premises with no
advantage. -/
def Idle : Prop := ∀ ρ ∈ rows, ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Bound.Foe (Masked.signer ρ W)),
  #W.C = ρ.t - 1 ∧ Bound.Fit C' ld ∧ Bound.Full W ∧ Bound.Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ ∀ e c, Hard C' p e ld c A.shadow 0 0
/-- Hard for the signer with checks against faults. -/
def HardLax (e : Rime.Bound.Route) (ld : Fin ρ.n) (c : Win) (A : Attacker (Strict.Masked.signer ρ W)) (ε δ : ℝ) : Prop :=
  Bound.HardKey p _ c C' ld A ε δ ∧ ∀ r < W.qG, EndBox e (Rest.Core.Many.frame ρ W 512) (c = .weak) ((Rest.Core.Many.toIdeal C').run
    ((Rest.Share.toSums C').run ((Shown.toShown C').run ((laxFlags ρ W).run ((p.S.toDealt _ C' ld r).run A))))) δ
/-- Sized for that signer, in the inner game. -/
def SizedLax : Prop := ∀ e (δ : ℝ), 1 / 2 ^ 73 ≤ δ →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Bound.Foe (Strict.Masked.signer ρ W))
  q d h N, Bound.Fit C' ld → Bound.Capped W → Bound.Moved → Bound.Keeps A q d h N → ∀ c, HardLax C' p e ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 64 * δ ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 64 * δ)
/-- Idle for that signer. -/
def IdleLax : Prop := ∀ ρ ∈ rows, ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n)
  (A : Bound.Foe (Strict.Masked.signer ρ W)), #W.C = ρ.t - 1 ∧ Bound.Fit C' ld ∧ Bound.Full W ∧
    Bound.Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ ∀ e c, HardLax C' p e ld c A.shadow 0 0
/-- The rows, counts and numbers on both routes. -/
def Claims : Prop := Weights ∧ Flats ∧ Rows Wide.tested ∧ Rows Wide.digested ∧ Own Bound.tested ∧ Own digested ∧ Sizes ∧
  Sized Bound.tested ∧ Sized digested ∧ SizedLax Bound.tested ∧ SizedLax digested
/-- The idle adversaries, and a control on the count of the layer that renames μ. -/
def Witnessed : Prop := Idle Bound.tested ∧ Idle digested ∧ IdleLax Bound.tested ∧ IdleLax digested ∧ Costs.EndNeeded
end Rime.Estimates.Repair.End
