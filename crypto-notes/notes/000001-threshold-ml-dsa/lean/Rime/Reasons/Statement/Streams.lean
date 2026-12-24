import Rime.Proof.End.Faces.Spec
import Rime.Reasons.Statement
import Rime.Reasons.Statement.AdaptiveClaims
import Rime.Reasons.Statement.Shake.Claims
/-! # Rime with reasons: quantum solvers on whole streams, and for the party with the fewest runs

On faces that show whole streams, the layers below the game that shows secrets read random functions of their own, so
Shown.Lifts has no clause for them. These faces carry the bounds under adaptive corruption on bytes and on both hashes,
since the reduction that guesses the corrupt set plays on whole streams. Streams names each solver of these right sides
as a layer, and says that around a quantum adversary it is a quantum program with the same slots and layers and with
counted calls (Common.Hop.Solver). Complete says that the terms of the right sides are a function of the runs of these
solvers. With the identity scheme as code, Moved lifts the step to the world that counts the runs of another party, so
the rows at that party apply, and Ends adds the rows of the key-only forgers. The two clauses Joined name the quantum
adversary to which these rows apply, from one whose cap on moves holds on the branches that can happen: under adaptive
corruption on both hashes, and with the identity scheme as code at the party with the fewest runs. The distinguisher of
ML-KEM in these right sides draws a seed for each run up to the cap Q_run in its first step. Late gives the rows of the
one that draws each seed when a call first needs it, which has the same advantage.

*Limits.* A call costs one or two calls more than on typed points. They read tables of the solver's own: the bytes past
those of a point, streams that do not run out, and streams off the inputs of ExpandA. A call for a stream of ExpandA asks
the solver for a whole matrix, and some layers find the point of a string by choice. No row here has the form of the usual
model, with one call a slot. The counts of own calls are loose, at 12 or 48 times those on typed points, and at 96 times and
more with the identity scheme as code. That each term is read at a listed solver itself is read from the formulas, and
not proved, and with the identity scheme as code no clause like Complete stands. -/
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- A claim on a solver of the inner game on typed points, with j calls for a call and n calls of its own for a message:
its layer, the marks on its problem's oracle, its run, the data that it reads at a call, and their cap. -/
abbrev OnSolver (ρ : Row) (W : World ρ.n) :=
  ℕ → ℕ → OnRow (Keys ρ W) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W))
/-- The solvers that the right sides name meet P: the two forgers of each identity key with named rnd and the two under
EUF-CMA of the hedged signer, and in each run the solvers of ML-KEM, F, MLWE and SelfTargetMSIS and the four of the
key-only end. -/
def Named (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (y : Choice) (weak : Bool) (P : OnSolver ρ W) : Prop :=
  let G := setting ρ W; let T := signer ρ W; let u := work G (Share.work ρ); let n := u * (u + 2)
  let E := Shell.toEuf T; let R := Whole.toRec T; let L := Share.toSums U; let J := Core.Many.toIdeal U
  let B := Core.Many.frame ρ W y.tries; let own (k : ℕ) := atop G (Share.work ρ) 2 (Share.work ρ + 3 * ((ρ.K + 1) * k))
  (∀ i : HonestParty G, let S := toSigner W.identity i
    P 1 u (E.comp S) (fun _ => false) (fun A => S.run (E.run A)) (fun _ => ((), ())) (fun _ => True) ∧
    P 1 (2 * u) (R.comp (E.comp S)) (fun _ => false) (fun A => S.run (E.run (R.run A))) (fun _ => ((), (), ())) (fun _ => True) ∧
    ∀ d, let F := (Identity.toRedraw T).comp (S.comp (Identity.strip W.identity d))
      P 1 u F (fun _ => false) (Identity.forger T i d) (fun _ => ((), (), ())) (fun _ => True) ∧
      P 1 (2 * u) (R.comp F) (fun _ => false) (fun A => Identity.forger T i d (R.run A)) (fun _ => ((), (), (), ())) fun _ => True) ∧
  ∀ r, let V := upper U dl T r; let D := toDealt T U dl r
    (∀ m i, P 1 n ((V.comp (toKem T (claim weak) U dl)).comp (toPair W.kem (ρ.n ^ 2) m i)) (fun _ => false)
      (fun A => (toPair W.kem (ρ.n ^ 2) m i).run ((toKem T (claim weak) U dl).run (V.run A))) (fun _ => ((), ())) fun _ => True) ∧
    (∀ i, P 1 (2 * n + 1) ((V.comp (toPrf T (claim weak) U dl)).comp (toKey W.prf i)) (fun _ => false)
      (fun A => (toKey W.prf i).run ((toPrf T (claim weak) U dl).run (V.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits dl)) ∧
    P (width G) (own (9 * (y.tries + 1))) (D.comp (L.comp (J.comp (Core.toKey B (.claim weak))))) (fun _ => false)
      (fun A => (Core.toKey B (.claim weak)).run (J.run (L.run (D.run A))))
      (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
      (fun d => d.1.Fits dl ∧ Bound.Cells W.qC d.2.1 ∧ Written (8 * B.na) d.2.2.2) ∧
    P (width G) (own (16 * (y.tries + 1))) (D.comp (L.comp (J.comp (Core.toSis B)))) (fun _ => true)
      (fun A => (Core.toSis B).run (J.run (L.run (D.run A))))
      (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
      (fun d => d.1.Fits dl ∧ Bound.Cells W.qC d.2.1 ∧ Written B.na d.2.2.2) ∧
    FourMasked U dl y r P
/-- The distinguishers of ML-KEM that draw keys late meet P. -/
def NamedLate (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (weak : Bool) (P : OnSolver ρ W) : Prop :=
  let T := signer ρ W; let u := work (setting ρ W) (Share.work ρ)
  ∀ r m (i : Fin W.qRun), let V := upper U dl T r; let K := toKem T (claim weak) U dl
    let X := Tool.Hyb.toPairLate W.kem (ρ.n ^ 2) m i
    P 1 (2 * (u * (u + 2)) + 1) ((V.comp K).comp X) (fun _ => false) (fun A => X.run (K.run (V.run A))) (fun _ => ((), ())) fun _ => True
section
variable (C : Whole.Coding (signer ρ W))
/-- The solver X below the layers of Shown.onBytes, on whole streams of SHAKE256, is a quantum program. -/
def belowBytes : OnSolver ρ W := fun j n _ _ _ _ _ X o F data fits =>
  Solver ((down ρ W _).comp ((toBytes C true).comp ((Whole.toTyped C true).comp X))) Sum.isLeft o
    (fun A => F (Shown.fromBytes (whole := true) A)) (fun s => ((), (), (), data s.2.2.2)) (fits ·.2.2.2) (j + 1) (12 * n) False
/-- The solver X below the layers of Shown.onFull, on whole streams of both hashes, is a quantum program. -/
def belowFull : OnSolver ρ W := fun j n _ _ _ _ _ X o F data fits =>
  Solver ((toSpots C ShownValues).comp ((toMat C ShownValues).comp ((down ρ W _).comp ((toBytes C true).comp
      ((Whole.toTyped C true).comp X))))) Sum.isLeft o (fun A => F (Shown.fromBytes (narrowed A)))
    (fun s => ((), (), (), (), (), data s.2.2.2.2.2)) (fits ·.2.2.2.2.2) (j + 2) (48 * n) False
end
/-- The rows on whole streams, for adversaries of the game that shows secrets. -/
def Streams : Prop := EachMasked fun _ _ U dl y => ∀ w weak,
  Named U dl y weak (belowBytes (code w)) ∧ Named U dl y weak (belowFull (code w))
/-- If each solver of Named is the same program around two adversaries of the inner game, the right sides have the same
terms at both. -/
def Complete : Prop := ∀ (ρ : Row) (W : World ρ.n) U dl y weak (B B' : Rime.Attacker (signer ρ W)),
  Named U dl y weak (fun _ _ _ _ _ _ _ _ _ F _ _ => F B = F B') → ∀ (m : Notion W.identity) v N,
    terms m U dl y (claim weak) B v N = terms m U dl y (claim weak) B' v N ∧ heading m B v N = heading m B' v N
/-- Adaptive corruption on both hashes, at the guess cs. The reduction is pre, a host that is pointwise on oracle calls,
and fin. B is the tree of the cut adversary under this host and then under explains. Its shadow is the program at which
the right side reads the advantages, and it meets the premises of belowFull. -/
def Adaptive.Joined : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)), Wired w → ∀ x cs,
  let V := cutStreams w; let read := Shake.text (code (Model.Adaptive.Moves.wire cs w))
  ∃ (σ : Type) (pre : Keys ρ (recast W cs) → Below (V.low cs) (Keys ρ W × σ))
    (host : (y : V.face.O ⊕ Model.Adaptive.Act ρ W) → σ → Below (V.low cs) (Replies V.face y × σ))
    (fin : Output ρ W → σ → Below (V.low cs) (Output ρ (recast W cs))),
  (∀ A vk, V.reduce x cs A vk = pre vk >>= fun z => (A z.1).serve host z.2 >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : QuantumAdversary V.face) out q d h N, F.Caps Sum.isLeft 1 q d h →
    Sends Sum.isLeft F.shadow N → let G := stopped F Sum.isLeft out N
    let B : Reasons.QuantumAdversary (V.low cs) ShownValues := ⟨F.S, F.start, fun vk => Hosted.tree (explains read)
      (fun a _ => .ret a) (Quantum.after (pre vk) fun z => Hosted.tree host fin (G.tree z.1) z.2) (opened vk)⟩
    B.shadow = explain read (V.reduce x cs G.shadow) ∧ Sends Sum.isLeft B.shadow N ∧
      B.Caps Sum.isLeft 1 q d (h + V.own N + own (recast W cs) 30 N)
end Rime.Reasons

namespace Rime.Shake.Reasons
open Classical Common Rime.Bound Rime.Keygen
open Rime.Reasons (ShownValues Why stopped)
variable {ρ : Row} {W : World ρ.n} {σ : Type}
/-- How Least.Shown.moved answers: a call passes on, and a move goes to the world that counts the runs of the party h. -/
def carries (L : ℕ) (h : Fin ρ.n) : (y : Hash ⊕ Move ρ W σ) → Unit →
    Prog (Hash ⊕ Move ρ (Model.counting W h) σ) (Shown.Replies ρ (Model.counting W h) σ L) (Shown.Replies ρ W σ L y × Unit)
  | .inl z, s => (·, s) <$> call (Sum.inl z)
  | .inr y, s => (fun r => ((Least.backReply h y r.1, r.2), s)) <$> call (Sum.inr (Least.moveMove h y))
/-- moved makes of a quantum adversary F the one whose tree is F's tree under carries, which is pointwise on oracle
calls. It has F's registers, first vector, acts and counts. -/
def Moved : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (w : Encoding.Wire (setting ρ W)) (h : Fin ρ.n),
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (carries (W := W) (σ := σ) (code w).L h) ∧
  ∀ (F : QuantumAdversary ρ W σ (code w).L ShownValues) q d c, F.Caps Sum.isLeft 1 q d c →
    let F' : QuantumAdversary ρ (Model.counting W h) σ (code (wire h w)).L ShownValues := ⟨F.S, F.start, fun vk => Hosted.tree
      (carries (code w).L h) (fun f _ => .ret ⟨Least.moveRec h f.record, f.ctx, f.msg, f.sig⟩) (F.tree vk) ()⟩
    F'.shadow = Least.Shown.moved h F.shadow ∧ F'.Caps Sum.isLeft 1 q d c
/-- B is the tree of the cut adversary under explains and then under carries. Its shadow is the program at which the term
of the party h in Least.Shown.fewest reads the advantages, and it meets the premises of the rows at that party. -/
def Joined : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (w : Encoding.Wire (setting ρ W)) (S : Coded (code w).L W.identity.VK σ) c,
  S.Ok c → ∀ (F : QuantumAdversary ρ W σ (code w).L (Option Why)) out q d n N h, F.Caps Sum.isLeft 1 q d n →
    Sends Sum.isLeft F.shadow N → let G := stopped F Sum.isLeft out N
    let B : QuantumAdversary ρ (Model.counting W h) σ (code (wire h w)).L ShownValues := ⟨F.S, F.start, fun vk => Hosted.tree
      (carries (code w).L h) (fun f _ => .ret ⟨Least.moveRec h f.record, f.ctx, f.msg, f.sig⟩)
      (Hosted.tree (explains (code w) S) (fun a _ => .ret a) (G.tree vk) (opened vk)) ()⟩
    B.shadow = Least.Shown.moved h (explain (code w) S G.shadow) ∧ Sends Sum.isLeft B.shadow N ∧
      B.Caps Sum.isLeft 1 q d (n + spent W c N)
/-- The rows of the four solvers of the key-only end, below the layers of Shown.side. -/
def Ends : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (U : PieceSet (setting ρ (marked W₀ lab σ))) dl y r, Bound.Fit U dl →
  FourMasked U dl y r fun j n _ _ _ _ _ X o F data fits => Rows.Shown.Over S c X o F data fits j n
end Rime.Shake.Reasons

open Common Rime.Bound in
/-- Drawing keys late keeps the advantage against ML-KEM. The rows of this distinguisher stand on whole streams and, with
the identity scheme as code, below the layers of Shown.side. -/
def Rime.Reasons.Late : Prop :=
  (∀ (K : Kem) (n c j : ℕ) (i : Fin n) B, cca K ((Tool.Hyb.toPairLate K c j i).run B) = cca K ((toPair K c j i).run B)) ∧
  (EachMasked fun _ _ U dl _ => ∀ w weak, NamedLate U dl weak (belowBytes (code w)) ∧ NamedLate U dl weak (belowFull (code w))) ∧
  Shake.Always fun ρ W₀ _ σ lab _ S c => ∀ (U : PieceSet (setting ρ (Shake.marked W₀ lab σ))) dl weak, Bound.Fit U dl →
    NamedLate U dl weak fun j n _ _ _ _ _ X o F data fits => Shake.Rows.Shown.Over S c X o F data fits j n

/-- The claims of this file. -/
def Rime.Reasons.FurtherSolvers : Prop :=
  Streams ∧ Complete ∧ Adaptive.Joined ∧ Shake.Reasons.Moved ∧ Shake.Reasons.Joined ∧ Shake.Reasons.Ends ∧ Late
