import Gyre.Party.Bridge.Proof.Width
import Gyre.Keyed.Proof.TypedTop
/-! # The steps of the proof that the translator plays the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset MeasureTheory
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In)

variable {p : Setup} (κ : Fixed) (wide : Bool)
/-- A table on bytes from a typed table and a private one: the typed value stands in front of the private bytes. -/
def glued (gt : (x : In p (prims κ)) → x.Out) (gp : Table) : Table := fun x =>
  match decode κ wide (x.1, x.2.1) with
  | some y => lift κ y x.1 (gt y) (gp x)
  | none => gp x
instance (x : In p (prims κ)) : MeasurableSpace x.Out := ⊤
/-- A uniform table on bytes is a uniform typed table beside a uniform private table. -/
def Tables : Prop := ∀ (p : Setup) κ wide (F : Table → ℝ≥0∞), p.N < 256 →
  mean (unif Table) F = ∫⁻ gt, mean (unif Table) (fun gp => F (glued κ wide gt gp)) ∂Measure.infinitePi fun x : In p (prims κ) => (In.law x).toMeasure
/-- The private table as the fixed table `gp`. -/
def onTable (gp : Table) : (x : Calls p κ ⊕ Label × Input) → Prog (Calls p κ) (Replies p κ) (Inner p κ x)
  | .inl x => call x
  | .inr x => pure (gp x)

/-! ## The game with typed inputs on fixed tables -/
section Right
variable {π : Primitives}
/-- The real service as a host. -/
def realSvc (z : Seeds p.N π) (x : Service p.N π) (b : Book p.N π) : PMF (x.Reply × Book p.N π) :=
  fixed (fun _ => ()) (Gyre.Keyed.service (Q := Empty) (R := Gyre.Keyed.Nil) p.C False False z x b)
/-- A host beside a typed oracle drawn as it is read, where a nonce is a fresh draw that is not kept. -/
def freshly (h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)) :
    (x : Service p.N π ⊕ In p π) → Book p.N π × Tab (In.Out (p := p) (π := π)) → PMF (Two Service.Reply In.Out x × Book p.N π × Tab (In.Out (p := p) (π := π)))
  | .inr (.nonce ..), s => (unif Digest).map fun v => (v, s)
  | x, s => Gyre.Keyed.Typed.lazily In.law h x s
/-- The same beside a fixed typed table. -/
def fixedN (gt : (x : In p π) → x.Out) (h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)) :
    (x : Service p.N π ⊕ In p π) → Book p.N π → PMF (Two Service.Reply In.Out x × Book p.N π)
  | .inr (.nonce ..), b => (unif Digest).map fun v => (v, b)
  | x, b => Gyre.Keyed.Typed.fixedly gt h x b
end Right
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- Two processes of one party have dealt under one name of a batch. -/
def Twin (s : Gyre.Keyed.Typed.State p (prims κ)) : Prop := ∃ n m : ℕ, n ≠ m ∧ ∃ x ∈ s.procs[n]?, ∃ y ∈ s.procs[m]?, x.party = y.party ∧
  ∃ b ∈ x.batch, ∃ c ∈ y.batch, b.sid = c.sid
/-- The game with drawn secrets, on a fixed table. -/
def Drawn.run [Width] (g : Table) (NG N : ℕ) (𝒜 : Party.Adversary) : Prog Empty (fun _ => Unit) Prop := do
  let ids ← sample (unif (Fin p.N → Seed))
  let kem ← sample (unif (Fin p.N → Seed)); let coins ← sample (unif (Fin p.N → Fin p.N → Seed32))
  let ((name, m, σ), s) ← (𝒜 ((upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else [])).serve
    (Drawn.answer κ g H E Ends wd ids) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩
  if s.Clash then return True
  let some h := s.disk.find? fun x => x.2.sharing.name = name | pure False
  let k := h.2.sharing
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opens.map (·.2.2.2)).sum ≤ N)
end Gyre.Party.Bridge
