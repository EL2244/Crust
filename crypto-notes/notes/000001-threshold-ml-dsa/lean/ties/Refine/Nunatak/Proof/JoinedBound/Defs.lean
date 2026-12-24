import Refine.Nunatak.Statement.JoinedBound
import Refine.Nunatak.Proof.Joined.Defs
import Refine.Nunatak.Proof.Keygen.Bound.Defs
import Nunatak.Engine.Keygen.Proof.Bind.Inv
/-! # The model's run on fixed tables, with the named pair read as one run -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (Raw Agree BatchReply)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open _root_.Nunatak.Engine.Keygen.Bind (hostOn draws byFunction)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output sigOf)

variable {B : Keygen.Hashes}
abbrev Both (B : Keygen.Hashes) := Keygen.Bound.Runs B (Raw padLen)
variable (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (F : Prf B) (c : Party) (keys : Identity)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- The model's runs of key generation, over the oracles and on the table. -/
abbrev real := hostOn (κ := kem B) c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys))
  fun _ => draws
def modelRuns (x : (Pairs B c).O) (rs : Both B) : world.Prog ((Pairs B c).RO x × Both B) :=
  (real F c keys g x rs).via fun z => pure (T.1 z)
theorem modelRuns_eq (x rs) : modelRuns T F c keys g x rs = Keygen.Bound.modelHost g T.1 F c keys x rs := by
  unfold modelRuns Keygen.Bound.modelHost
  rw [Nunatak.Engine.Keygen.Bind.host_eq, via_via]
  congr 1
/-- The two instances of pair k as one run at place 0. An instance whose run has not started stands at its first state. -/
def fused (rs : Both B) (k : ℕ) : Held B :=
  [⟨.refl _, Classical.arbitrary _, fun i => (rs[runOf c k i]?).elim (.init i (.refl _) 0) (·.run.party i), 0, fun _ _ _ => none,
    (fun _ => none, fun _ _ => none)⟩]
abbrev Reply2 (B : Keygen.Hashes) (c : Party) := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))
/-- The model's run on the tables: whether the forger won, and whether a MAC of signing was forged with no slip and no forged body, on a pair that
counts when it is named. -/
def clean (J : Set ℕ) (strong : Bool) (A : Adversary B) : world.Prog (Prop × Prop) := do
  let (((k, x), _), rs) ← (toBound c D.O.mac A).one.serve (modelRuns T F c keys g) []
  if ¬ Counts c J (k, True) (rs.map (·.note)) then pure (False, False) else
  match keptAt (fused c rs k) 0 (c + 1), keptAt (fused c rs k) 0 (c + 2) with
  | some u, some v =>
    if Agree c expandA u v ∧ copyAt (fused c rs k) 0 (c + 1) c = copyAt (fused c rs k) 0 (c + 2) c then do
      let (r, _, z) ← (staged D c A k x u.key).serve (fun
        | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> modelRuns T F c keys g y s.1
        | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> (scene D T c h (fused c rs k) 0 u v).host y s.2) (rs, Whole.firstU)
      let (m, σ, lost) := (bytes r.1.msg.val, sigOf (bytes r.1.sig.val), Nunatak.Engine.Bad z.1.1 ∨ z.2)
      pure ((Accepts u.key.1 u.key.2 m σ ∧ if strong then (m, some σ) ∉ z.1.2.proto.log else m ∉ z.1.2.proto.log.map Prod.fst) ∨ lost,
        r.2.2.notes.forged = true ∧ ¬ lost)
    else pure (True, False)
  | some u, none | none, some u => do
    let (r, _) ← (closed k (second c D.O.mac x.1 (A.rest x.2.1 u.key false) x.2.2 u.key false)).serve (fun
      | .inl y, s => modelRuns T F c keys g y s
      | .inr y, s => pure (refused T y, s)) rs
    pure (Accepts u.key.1 u.key.2 (bytes r.1.msg.val) (sigOf (bytes r.1.sig.val)), False)
  | none, none => pure (False, False)
/-- On each table with no node as a point, a win on the code is a win or a forgery in the model's run. -/
def Tabled : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (F : Prf B) (c : Party) (keys : Identity) (J : Set ℕ) (strong : Bool) (A : Adversary B)
  (T : Keygen.Game.Tables B × Whole.Tables),
  Keygen.Game.Takes B → Keygen.Game.Expands B F → Keyed keys → A.Short → Keygen.Game.Points B T.1 →
  Code.odds (game C D T c keys J strong A) ≤ Code.odds ((fun r => r.1 ∨ r.2) <$> clean D T F c keys h g J strong A)

end Refine.Nunatak.Joined.Bound
