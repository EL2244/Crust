import Refine.NunatakCores.Statement.Layout
import Refine.SeedEngine.Statement.Gr
import Refine.SeedEngine.Statement.WideRoots
/-! # A caller's turn between two rounds

The calls start, take, settle, send, stop and finish of the engine are taken as they return, since the programs for nonces, kits and keys run
on values modulo 2^n and P. Between them a caller reads vectors of the run, computes, and gives vectors back. Its turn is a machine on the
state of the run, which halts where the caller would read a vector of another kind, length or range, or give out of turn. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)

/-- A turn gives a value or a refusal with the new state, or it halts. -/
abbrev Turn := ExceptT Abort (StateT run.Run Option)
namespace Turn
def need (p : Prop) : Turn Unit := fun r => if p then some (.ok (), r) else none
def look {α : Type} (f : run.Run → Option α) : Turn α := fun r => (f r).map (.ok ·, r)
def refuses {α : Type} (x : Except Abort α) : Turn α := fun r => some (x, r)
def plan : Turn Plan := look (some ·.plan)
def done : Turn ℕ := look (some ·.done.val)

/-! ## Reads -/
/-- The points and the values of a wire, and a public vector, each with the count that the plan names. Counts lie under 2^32. -/
def point (w : Wire) : Turn (store.Data × ℕ) := look fun r => do pure (← r.store.points.val[w.val]?, (← r.plan.nodes.val[w.val]?).count.val)
def value (w : Wire) : Turn (store.Data × ℕ) := look fun r => do pure (← r.store.values.val[w.val]?, (← r.plan.nodes.val[w.val]?).count.val)
def told (u : Public) : Turn (store.Data × ℕ) := look fun r => do pure (← r.store.publics.val[u.val]?, (← r.plan.publics.val[u.val]?).count.val)
/-- The private reply of a loose place toward this party, once its round is over. -/
def replied (x : Place) : Turn (store.Data × ℕ) := look fun r => do
  let s ← r.plan.steps.val[x.val]?
  if s.kind = .Loose r.me ∧ s.round.val ≤ r.done.val then pure (← r.store.handed.val[x.val]?, s.count.val) else none
/-- The words of planes for count values modulo 2^n or P, with this many words a value. -/
def wides (each : ℕ) (x : store.Data × ℕ) : Turn (List U64) := match x.1 with
  | .Wide l => do need (l.val.length = each * x.2 ∧ 0 < x.2 ∧ x.2 < 2 ^ 32); pure l.val
  | _ => look fun _ => none
/-- Points modulo 2^n in m planes, public numbers, and residues modulo P. -/
def ring (m n : ℕ) (x : store.Data × ℕ) : Turn (List (GR m n)) := pointsG m n x.2 <$> wides m x
def numbers (x : store.Data × ℕ) : Turn (List ℕ) := nats <$> wides 1 x
def primes (x : store.Data × ℕ) : Turn (List Fp) := do let l ← wides 1 x; need (RedP l); pure (l.map resP)
/-- The words of this many planes of bits. -/
def bitWords (each : ℕ) (x : store.Data × ℕ) : Turn (List U64) := match x.1 with
  | .Words l => do need (l.val.length = each * ((x.2 + 63) / 64) ∧ x.2 < 2 ^ 32); pure l.val
  | _ => look fun _ => none
/-- Points of bits in m planes, and bits in the clear. -/
def planes (m : ℕ) (x : store.Data × ℕ) : Turn (List K) := lanesOf m m x.2 <$> bitWords m x
def clear (x : store.Data × ℕ) : Turn (List Bool) := (fun l => (List.range x.2).map (bit l)) <$> bitWords 1 x
/-- Residues modulo q, and elements of K and of F. -/
def residues (x : store.Data × ℕ) : Turn (List Fq) := match x.1 with
  | .Residues l => do need (l.val.length = x.2 ∧ x.2 < 2 ^ 32 ∧ Red l.val); pure (l.val.map res)
  | _ => look fun _ => none
def overK (x : store.Data × ℕ) : Turn (List K) := match x.1 with
  | .K l => do need (l.val.length = x.2 ∧ x.2 < 2 ^ 32); pure (elsK l.val)
  | _ => look fun _ => none
def overF (x : store.Data × ℕ) : Turn (List F) := match x.1 with
  | .F l => do need (l.val.length = x.2 ∧ x.2 < 2 ^ 32 ∧ RedF l.val); pure (elsF l.val)
  | _ => look fun _ => none

/-! ## Gifts -/
def u64 (n : ℕ) : U64 := ⟨.ofNat _ n⟩
def u32 (n : ℕ) : U32 := ⟨.ofNat _ n⟩
/-- A reply was taken last, that of this round or an earlier one. -/
def Until (r : run.Run) (round : ℕ) : Prop := (r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val ≤ round
/-- Gives count points of a wire of this ring. -/
def give (w : Wire) (ring : Ring) (count : ℕ) (d : store.Data) : Turn Unit := fun r =>
  let n := node r.plan w.val
  if w.val < r.plan.nodes.val.length ∧ w.val < r.store.points.val.length ∧ n.ring = ring ∧ n.count.val = count ∧ count < 2 ^ 32 ∧
    n.op = .Given ∧ Until r n.ready.val then some (.ok (), { r with store.points := vec (r.store.points.val.set w.val d) }) else none
/-- The bits in which points modulo 2^n are held. A firm plan names those of its check ring. -/
def held (P : Plan) (n : ℕ) : ℕ :=
  P.folds.val.foldl (init := max n (if P.parties.folds then P.firm.elim 0 (·.wide.val) else 0)) fun out f => match f.ring with
    | .L w => if P.parties.folds then max n w.val else out
    | _ => out
/-- Points modulo 2^h, for a wire modulo 2^n whose points are held in h bits. -/
def giveRing (m h : ℕ) (w : Wire) (n : Usize) (x : List (GR m h)) : Turn Unit := do
  let r ← look some
  need (IsSmall r.small m ∧ held r.plan n.val = h ∧ 1 ≤ h ∧ h < 64)
  give w (.Z n) x.length (.Wide (vec ((List.range m).flatMap fun c => x.map fun y => u64 (coordsG m h y)[c]!)))
/-- The words of residues modulo q, and of elements of F and K. -/
def dataQ (x : List Fq) : store.Data := .Residues (vec (x.map fun y => u32 y.val))
def dataF (x : List F) : store.Data := .F (vec (x.map fun y => .make 11#usize (List.ofFn fun i : Fin 11 => u32 (fCoeffs y)[i.val]!)))
def dataK (x : List K) : store.Data := .K (vec (x.map fun y => .make 4#usize (List.ofFn fun i : Fin 4 => u64 (number (kBytes y) / 2 ^ (64 * i.val)))))
def givePrimes (w : Wire) (x : List Fp) : Turn Unit := give w .P x.length (.Wide (vec (x.map fun y => u64 y.val)))
def giveResidues (w : Wire) (x : List Fq) : Turn Unit := give w .Residue x.length (dataQ x)
def giveF (w : Wire) (x : List F) : Turn Unit := give w .F x.length (dataF x)
/-- Bits in words of 64, with zeros as fill. -/
def packed (x : List Bool) : List U64 := (List.range ((x.length + 63) / 64)).map fun i => u64 (Nat.ofDigits 2 (x.map (·.toNat)) / 2 ^ (64 * i))
/-- Points of bits, in m planes. -/
def giveBits (m : ℕ) (w : Wire) (x : List K) : Turn Unit := do
  need (IsSmall (← look some).small m)
  give w .Bit x.length (.Words (vec ((List.range m).flatMap fun c => packed (x.map fun y => (coords m y).testBit c))))
/-- Gives public bits. -/
def reveal (u : Public) (x : List Bool) : Turn Unit := fun r =>
  let s := shown r.plan u.val
  if u.val < r.plan.publics.val.length ∧ u.val < r.store.publics.val.length ∧ s.count.val = x.length ∧ x.length < 2 ^ 32 ∧ s.given ∧
    Until r s.ready.val then some (.ok (), { r with store.publics := vec (r.store.publics.val.set u.val (.Words (vec (packed x)))) }) else none
/-- Enters the values of bits that the party knows: an input before its round, or the word of a set. -/
def enter (w : Wire) (x : List Bool) : Turn Unit := fun r =>
  let n := node r.plan w.val
  if w.val < r.plan.nodes.val.length ∧ w.val < r.store.values.val.length ∧ n.ring = .Bit ∧ n.count.val = x.length ∧ x.length < 2 ^ 32 ∧
    r.me.val < 32 ∧ n.known.val.testBit r.me.val ∧
    (n.op = .Shown ∧ 1 ≤ n.ready.val ∧ Until r (n.ready.val - 1) ∨ (∃ U, n.op = .OfSet U) ∧ Until r n.ready.val)
  then some (.ok (), { r with store.values := vec (r.store.values.val.set w.val (.Words (vec (packed x)))) }) else none
/-- Hands in count terms of a cut place, or points of the form of a loose place. -/
def hand (x : Place) (ring : Ring) (count : ℕ) (d : store.Data) : Turn Unit := fun r =>
  let s := step r.plan x.val
  if x.val < r.plan.steps.val.length ∧ x.val < r.store.handed.val.length ∧ s.ring = ring ∧ s.count.val = count ∧ count < 2 ^ 32 ∧
    ((∃ c, s.kind = .Cut c) ∨ ∃ v, s.kind = .Loose v) ∧ 1 ≤ s.round.val ∧ Until r (s.round.val - 1)
  then some (.ok (), { r with store.handed := vec (r.store.handed.val.set x.val d) }) else none
/-- settle, as it returns. -/
def settle : Turn Unit := fun r => if h : ∃ a, run.Run.settle r = .ok a then match h.choose with
  | (.Ok _, r) => some (.ok (), r)
  | (.Err e, r) => some (.error e, r) else none

/-! ## Lifted bits -/
/-- The lifted wire of a source and its square, with the reply of the place under it, if there is one. Test at an odd reply. -/
def lifted (m h count : ℕ) (x : Wire × Public) (under : Option Public) : Turn (List (GR m h)) := do
  let ϱ ← ring m h (← point x.1)
  let θ ← numbers (← told x.2)
  let e ← under.elim (pure (List.replicate count false)) fun u => do clear (← told u)
  need (ϱ.length = count ∧ θ.length = count ∧ e.length = count)
  if ∃ x ∈ θ, Odd x then throw .Test
  pure ((List.range count).map fun i => liftedG (ϱ.getD i 0) (θ[i]! : ℕ) e[i]!)
/-- Adds c times y, lane by lane. -/
def plusTimes {R : Type} [CommRing R] (x : List R) (c : ℤ) (y : List R) : List R := List.zipWith (fun a b => a + c * b) x y
end Turn

/-! ## A round -/
abbrev Answer (α : Type) := core.result.Result α Abort
/-- No bytes. -/
def nothing : Slice U8 := .from [] (by simp)
/-- take, the turn, and send. A refusal in the turn stops the run. The outcome is none if the turn halts. -/
def round [seed_engine.Ext] (turn : Turn Unit) (r : run.Run) (k : keys.Keys) (reply : Slice U8) :
    Result (Option (Answer (alloc.vec.Vec U8) × run.Run)) := do
  let a ← run.Run.take r k reply
  match a with
  | (.Err e, r) => pure (some (.Err e, r))
  | (.Ok _, r) => match turn r with
    | none => pure none
    | some (.error e, r) => (fun x => some (.Err e, x)) <$> run.Run.stop r
    | some (.ok _, r) => some <$> run.Run.send r k
/-- finish, and what the caller reads at its pass. -/
def pass {α : Type} (read : Turn α) (r : run.Run) (reply : Slice U8) : Result (Option (Except Abort (Array U8 64#usize × α))) := do
  let a ← run.Run.finish r reply
  match a with
  | (.Err e, _) => pure (some (.error e))
  | (.Ok d, r) => pure ((read r).map fun a => a.1.map (d, ·))

end Refine.Serac
