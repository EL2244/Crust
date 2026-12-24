import Graupel.Statement.IdealKeygen.Game
import Graupel.Statement.Resharing.Release
/-! # Graupel across resharing after the ideal key generation: the game

Committee 0 gets its sharing by a choice and a change as in IdealKeygen.Game, and the key then moves along the line as in
Resharing.Game. The adversary first sees ρ, t, the seed of the table, all ML-KEM encapsulation keys and the states of the
corrupt machines, with no half c0. It makes its choice and sees the halves c0. It then changes the table, Γ, the seed values
and the shares of committee 0 once, and it picks the keys of pairs with a corrupt party and the handle of the first sharing.
No machine runs a step before the change. A message counts as signed at a true release in a committee on the key's line,
read under the opening key.

The picked handle enters the first group key, and the machines hold the hash of this group key as the name of their sharing,
as after a resharing and as the specification has it. In IdealKeygen.Game the picked value is the name itself, so a line of
one committee is not that game, and no claim ties the two. If no handle is picked, the name is that of a dealt key, on the
changed table. A forgery does not count if an honest new party stores a share under the picked handle. This is the abort of
proofs/graupel-keygen.md, section 10. No party tests it, honest parties go on after it, and no claim here bounds its chance: the
hash is a fixed function here, and it has no input of key generation from which the handle could come. The proof needs the
abort only where the later group key equals the first.

A forgery counts only if the changed table has short errors, which no party tests. The game differs from KG* of proofs/graupel-keygen.md in the
points that IdealKeygen.Game lists. ρ and the seed of the table are independent, and IdealKeygen.Seeds does not carry over,
since each name hashes the table with its seed. The links and the PRF are real, and honest decapsulation keys stay with the
game (Claim has the form with ideal links). The limits of Resharing.Game hold too. The protocol of key generation is not
modelled, the set-up makes all ML-KEM keys, and each later machine has the changed table from the change on. -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Test)
open Graupel.IdealKeygen (Choice Drawn fill)
open Graupel.Release (padInputs)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The first sharing -/
/-- All encapsulation keys and all key stores. -/
abbrev Rings (L : Line) (kem : Kem) := (Seat L → kem.EK) × (Seat L → Ring kem)
variable (L) in
/-- The dealer of Resharing.Game, which here returns all its keys with the shares. -/
def dealing : Prog Oracle Oracle.Ans (Keys × (Party → RQ)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  pure (κ, fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k)
/-- The machines at the start, where committee 0 holds the shares x under this name. -/
def machines (ek : Seat L → kem.EK) (table : Table) (name : Digest) (x : Party → RQ) (s : Seat L) : Core E L :=
  let c := cores F ek table x s; { c with held := c.held.map fun p => { p with secrets.handle := name } }
/-- What the adversary is shown first. All halves c0 and the name are set to 0. -/
def view (k : Issued L kem) (table : Table) (x : Party → RQ) : Given F :=
  ((fill 0 table, k.1), fun s => (k.2 s).map (machines F k.1 (fill 0 table) 0 x s, ·, k.1))
/-- The input whose hash names the first sharing: the group key with the picked handle, or the input of a dealt key. -/
def title (handle : Option Digest) (table : Table) : Hashed E L :=
  handle.elim (.inl (.sharing table.toPublished (L.t 0) (L.n 0))) fun h => .inr (.group table.toPublished (L.t 0) (L.n 0) h)
/-- The honest machine s of committee 0 shares its key j with a corrupt party. -/
def Picked (s : Seat L) (j : Party) : Prop := s.1 = 0 ∧ s ∉ C ∧ (0, j) ∈ C
/-- The stores with the picked keys. -/
def picked (d : Change) (k : Rings L kem) : Rings L kem :=
  (k.1, fun s => { k.2 s with held := fun j => if Picked C s j then d.keys (min s.2 j, max s.2 j) else (k.2 s).held j })
/-- The shares of committee 0 after the change. -/
def shares (d : Change) (κ : Keys) (x : Party → RQ) (i : Party) : RQ := d.share (bad C 0) (ringElement κ.ok) i (x i)
/-- The log and all states at the change, from the keys, the shares and the stores before it. -/
def changed (d : Change) (κ : Keys) (x : Party → RQ) (k : Rings L kem) : Config (scheme F) := let t := d.table κ.table
  ⟨⟨(t, k.1), C.toList.map .corrupt⟩,
    fun s => (machines F k.1 t (F.hash (title d.handle t)) (shares C d κ x) s, (picked C d k).2 s, k.1), ()⟩

/-! ## The records -/
variable (test : Test E)
/-- The entries that a move adds, from the machines before it: one for each attempt that a step W3 answers and that meets the
test. -/
def entries (κ : Keys) (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List (Release.Entry L)
  | .step i run (.inr (.inl (.values v'))), some (.inl (.responseShares _), _) => (core i).held.elim [] fun s =>
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test κ s.secrets a k l then some (i, run, padInputs F.base s.secrets (F.base.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The handle under which a new party stores its share in round 7. -/
def handles (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List Digest
  | .step i run (.inr (.inr (.lists l))), some (.inr (.stored _), _) =>
    match (core i).runs run with | .listed _ _ view .. => [F.hash (.inr (.handle view l))] | _ => []
  | _, _ => []

/-! ## The game -/
abbrev Call := (Move (scheme F) ⊕ Change) ⊕ Choice
abbrev Reply : Call F → Type := Drawn (Tamper.Named (Moves F) Change) Choice IdealKeygen.Bodies
abbrev Adversary := Given F → Prog (Call F) (Reply F) (Forgery (types L kem.EK))
/-- Before the draw, before the change, and after it, with the picked handle, the state of Resharing.Game and both records. -/
inductive Phase
  | dealt (κ : Keys) | drawn (κ : Keys)
  | running (κ : Keys) (handle : Option Digest) (g : Config (scheme F)) (record : List (Release.Entry L)) (formed : List Digest)
/-- Before the change, calls of oracles are answered and messages are refused. -/
def waiting : (x : Move (scheme F)) → Prog Oracles Oracles.Ans x.Reply
  | .oracle z => call z | .step .. | .corrupt _ => pure none | .ideal _ x => x.elim
/-- The game's answers, for the stores k and the shares x. Only the first choice counts, and the first change after it. -/
def answer (k : Rings L kem) (x : Party → RQ) : (y : Call F) → Phase F → Prog Oracles Oracles.Ans (Reply F y × Phase F)
  | .inl (.inl y), .running κ h g l f => let core (s : Seat L) := (g.state s).1
      (fun r => (r.1, .running κ h r.2 (entries F test κ core y r.1 ++ l) (handles F core y r.1 ++ f))) <$> (model F).answer y g
  | .inl (.inl y), s => (·, s) <$> waiting F y
  | .inl (.inr d), .drawn κ => pure ((), .running (d.moved κ) d.handle (changed F C d κ x k) [] [])
  | .inl (.inr _), s => pure ((), s)
  | .inr c, .dealt κ => (fun κ => (some (κ.table.bodiesSk, κ.table.bodiesOk), .drawn κ)) <$> sample (c.draw κ)
  | .inr _, s => pure (none, s)
/-- The errors are short, no new share was stored under the picked handle, and the signature is valid under a protected key,
on a message that no committee on the key's line released. -/
def goal (f : Forgery (types L kem.EK)) : Phase F → Prog Oracles Oracles.Ans Prop
  | .running κ h g l formed => (fun forged => Short κ ∧ (∀ y ∈ h, y ∉ formed) ∧ forged) <$> (model F).forged 4 (Release.Unsigned F l) f g
  | _ => pure False
/-- The chance that A forges, with the machines of C corrupt. -/
def forge (A : Adversary F) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← closed (rings L kem); let y ← (dealing L).via fun z => call (Sum.inl z)
  let r ← (A (view F (issued C k) y.1.table y.2)).serve (answer F C test k y.2) (.dealt y.1)
  goal F r.1 r.2
end Graupel.Reshare.AfterKeygen
