import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The coin of a list, against calls in superposition: a pair of small games, and the steps over them -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Game Layer Nothing Gains Sends onBelow)
open Graupel.Proof.Sign (Positive)
namespace Toss.Steady
variable {Z : Type} {V : Z → Type} (S : Setup)
/-- A call of the oracle that may come in superposition, a classical call, the claim of a coin that is due, the draw of a
piece with the points that it makes due, and the end of the claims. -/
inductive Call | look (p : S.X) | plain (p : S.X) | claim (p : S.X) | opens (f : Digest → List S.X) | close
def Call.isLook {S : Setup} : Call S → Bool | look _ => true | _ => false
def Call.reads {S : Setup} : Call S → Bool | plain _ | claim _ => true | _ => false
/-- The number of draws, the points that are due, those that were claimed, and a flag for a call out of order. -/
structure State where (draws : ℕ) (pending claimed : List S.X) (bad : Bool)
/-- A claimed coin comes from fresh, if it is given. A look at a point that is due or claimed shows nothing. -/
def host (base : S.X → Prog Z V Digest) (fresh : Option (S.K → Digest → Prog Z V Digest)) :
    Call S → State S → Prog Z V (Digest × State S)
  | .look p, s => (·, s) <$> if p ∈ s.pending ∨ p ∈ s.claimed then pure 0 else base p
  | .plain p, s => (·, { s with bad := s.bad || decide (p ∈ s.pending ∨ p ∈ s.claimed) }) <$> base p
  | .claim p, s => (·, { s with
      pending := s.pending.filter (· ≠ p), claimed := p :: s.claimed
      bad := s.bad || decide (p ∉ s.pending ∨ ∃ p' ∈ s.claimed, S.key p' = S.key p) }) <$>
      fresh.elim (base p) fun f => sample (unif Digest) >>= f (S.key p)
  | .opens f, s => (fun u => (u, { s with
      draws := s.draws + 1, pending := if s.draws < S.cap then (f u).filter fun p => u ∈ (S.pieces p).take 128 else []
      bad := s.bad || decide (s.pending ≠ []) })) <$> sample (unif Digest)
  | .close, s => pure (0, { s with pending := [], bad := s.bad || decide (s.pending ≠ []) })
def real : Game Unit (fun _ : Call S => Digest) Bool :=
  Hop.box (V := fun _ : S.X => Digest) (fun _ => unif Digest) ⟨0, [], [], false⟩ (host S call none) (¬ ·.bad)
def ideal : Game Unit (fun _ : Call S => Digest) Bool :=
  Hop.box (V := fun _ : S.X ⊕ S.K × Digest => Digest) (fun _ => unif Digest) ⟨0, [], [], false⟩
    (host S (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))) (¬ ·.bad)
/-- The points that a fresh piece makes due may get fresh values. -/
def Bound : Prop := ∀ S B (v : Gains) (n : ℕ), Positive v → v.Bounds Call.isLook B → Law.Calls Call.reads (B ()) n →
  Near ((real S).chance B) ((ideal S).chance B) (v.freshX 1 n S.cap (1 / 2 ^ 505)) (v.freshE 1 n S.cap (1 / 2 ^ 505))
end Toss.Steady

namespace Wide.Steady
variable {Q π τ : Type} {R : Q → Type} {E : Evaluator} (P : Setting E)
/-- Runs f at each point of a finite type. -/
def everywhere {ι β : Type} [Finite ι] (f : ι → Prog Q R β) : Prog Q R (ι → β) :=
  (fun v i => v (Finite.equivFin ι i)) <$> each _ fun k => f ((Finite.equivFin ι).symm k)
/-- The oracle's streams behind all commitments to pieces of coins. -/
def coinStreams : Prog (Q ⊕ Table') (Two R Table'.Ans) (Stem × Digest → Stream) :=
  (fun a => fun | (.coin tid j, c) => a (tid, j, c) | _ => 0) <$>
    everywhere fun z : Digest × Party × Digest => table (.own (.inr (.coin z.1 z.2.1, z.2.2)))
/-- The points of the lists that are ripe and have no coin, at the table gs of streams. -/
def ripened (gs : Stem × Digest → Stream) (m : Memory E) (s : Seals') (kept : Wide.Coins) : List Toss :=
  (m.listed.filter fun y => Ripe P m s y ∧ kept y = none).map fun y =>
    (P.tid y.1, y.2, y.1.signers.sort.map fun k => (back gs s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1)
/-- These points once party j has opened the piece u of its batch, on the list L if it is given. -/
def foresee (gs : Stem × Digest → Stream) (m : Memory E) (s : Waiting π τ) (j : Party) (string : Seed) (L : Option (ByParty Digest))
    (u : Digest) : List Toss :=
  ((m.slot j string).bind fun y => (handle none y.no).map fun h => ripened P gs
    { m with listed := L.elim m.listed fun L => (y.t, L) :: m.listed } (s.seals.openAt h (.coin (P.tid y.t) j) (y.c, (u, 0)) 0) s.kept).getD []
/-- The replies of the games on coins, and the points that the next piece makes due. -/
abbrev Tossed : Toss.Steady.Call coins → Type := fun _ => Digest
abbrev Ahead := Digest → List Toss
/-- The routine on coins over these games. -/
def boxed : Toss.Call coins → Ahead → Prog (_ ⊕ Table') (Two Tossed Table'.Ans) (Digest × Ahead)
  | .ask p false, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.plain p))
  | .ask p true, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.claim p))
  | .draw, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.opens f))
/-- Before an opening, the points that it makes due. -/
def ahead : Call E → Memory E → Waiting π Ahead → Prog (Q ⊕ Table') (Two R Table'.Ans) (Waiting π Ahead)
  | .reveal j string L, m, s => (fun gs => { s with coins := foresee P gs m s j string (some L) }) <$> coinStreams
  | .bare j string, m, s => (fun gs => { s with coins := foresee P gs m s j string none }) <$> coinStreams
  | _, _, s => pure s
omit P
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- The steps with late openers over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Call.Reply (E := E)) Output Unit Tossed Bool :=
  vault F n N rel Table'.law (fun z => table (.top z))
    (fun P κ => waiting (π := Book (Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z)) boxed)
    (fun P => waitingExtra P boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p)))
      (fun z b => if Readable P b z then table (.pad z) else pure 0) (ahead P)
      fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close))
    (.start .start fun _ => []) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
/-- Values wait for the opening, and each coin is claimed when it is due. -/
def Waits : Prop := Always fun _ F n N rel B =>
  (Commit.last _).chance ((committed F n N rel).run B) ≤ (Toss.Steady.real coins).chance ((tossing F n N rel).run B)
/-- The game with fresh coins. -/
def Claimed : Prop := Always fun _ F n N rel B =>
  (Toss.Steady.ideal coins).chance ((tossing F n N rel).run B) ≤ (realPads F n N rel).chance B
/-- The three steps give the hop, with the counts of the layer tossing. -/
def Tossing : Prop := Waits → Toss.Steady.Bound → Claimed → Coins
end Wide.Steady
end Graupel.Falls
