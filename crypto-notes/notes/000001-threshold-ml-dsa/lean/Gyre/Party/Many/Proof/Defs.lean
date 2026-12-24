import Gyre.Party.Bridge.Proof.Width
import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Many.Proof.Codec
import Gyre.Records.Proof.TypedTop
/-! # The steps of the proof that the translator plays the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Classical Finset MeasureTheory
open scoped BigOperators ENNReal
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest)
open Gyre.Records (Primitives Seeds Service Book Slot Tag tag)
open Gyre.Records.Typed (In)
export Gyre.Party.Bridge (Width wd su Pub Stage overlay signedHeader parcelAt parcelOf interp soft echoKind showKind proofsOf mat parsed twins suiteOf)

variable {p : Setup} (κ : Fixed) {K : ℕ} (wide : Bool)
/-- A table on bytes from a typed table and a private one: the typed value stands in front of the private bytes. -/
def glued (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) : Table := fun x =>
  match decode κ K wide (x.1, x.2.1) with
  | some y => lift κ K y x.1 (gt y) (gp x)
  | none => gp x
instance (x : In p (primitives p κ K)) : MeasurableSpace x.Out := ⊤
/-- A uniform table on bytes is a uniform typed table beside a uniform private table. -/
def Tables : Prop := ∀ (p : Setup) κ K wide (F : Table → ℝ≥0∞),
  mean (unif Table) F = ∫⁻ gt, mean (unif Table) (fun gp => F (glued κ wide gt gp)) ∂Measure.infinitePi fun x : In p (primitives p κ K) => (In.law x).toMeasure
/-- The private table as the fixed table `gp`. -/
def onTable (gp : Table) : (x : Calls p κ K ⊕ Label × Input) → Prog (Calls p κ K) (Replies p κ K) (Inner p κ K x)
  | .inl x => call x
  | .inr x => pure (gp x)

/-! ## The game with typed inputs on fixed tables -/
section Right
variable {π : Primitives}
/-- The real service as a host. -/
def realSvc (z : Seeds p.N π) (x : Service p.N π) (b : Book p.N π) : PMF (x.Reply × Book p.N π) :=
  fixed (fun _ => ()) (Gyre.Records.service (Q := Empty) (R := Gyre.Keyed.Nil) p.C False False z x b)
/-- The seeds of the service, the coins of each slot for each key, the link keys drawn so far, and the seats of the parties for each purpose. -/
structure Ring (p : Setup) (π : Primitives) extends Seeds p.N π where
  (coins : Slot π → π.kem.EK → Key) (drawn : Records.Typed.Drawn p π) (seat : Digest → Party p → Option (Fin π.seats))
/-- The slot from which a seat links to slot `b`: it has the purpose of `b` for dealings, and the purpose of the old record for gifts. -/
def sender (σ : Records.Typed.Drawn p π) (seat : Digest → Party p → Option (Fin π.seats)) (t : Tag π.seats) (b : Slot π) : Option (Slot π) :=
  σ[b.val]?.bind fun y => σ.slot fun x => seat x.2.1 x.1 = some t.divNat ∧ (if t = tag t.divNat false then x.2.1 = y.2.1 else y.2.2.1 = some x.2.1)
/-- The real service, where each encapsulation takes its coins from the table. -/
def tabSvc (z : Ring p π) : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)
  | .link t a, b => .pure ((sender z.drawn z.seat t a).map fun s => π.wrap (z.kem a).1 (z.coins s (z.kem a).1), b)
  | .wrap a ek, b => .pure (some (π.wrap ek (z.coins a ek)), b)
  | x, b => realSvc z.toSeeds x b
/-- A host beside a typed oracle drawn as it is read, where a nonce is a fresh draw that is not kept. -/
def freshly (h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)) :
    (x : Service p.N π ⊕ In p π) → Book p.N π × Tab (In.Out (p := p) (π := π)) → PMF (Two Service.Reply In.Out x × Book p.N π × Tab (In.Out (p := p) (π := π)))
  | .inr (.nonce ..), s => (unif Digest).map fun v => (v, s)
  | x, s => Gyre.Records.Typed.lazily In.law h x s
/-- The same beside a fixed typed table. -/
def fixedN (gt : (x : In p π) → x.Out) (h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)) :
    (x : Service p.N π ⊕ In p π) → Book p.N π → PMF (Two Service.Reply In.Out x × Book p.N π)
  | .inr (.nonce ..), b => (unif Digest).map fun v => (v, b)
  | x, b => Gyre.Records.Typed.fixedly gt h x b
end Right
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
/-- Two processes with one number have dealt under one name of a batch. -/
def Twin (s : Gyre.Records.Typed.State p (primitives p κ K)) : Prop := ∃ n m : ℕ, n ≠ m ∧ ∃ x ∈ s.procs[n]?, ∃ y ∈ s.procs[m]?,
  x.num x.party = y.num y.party ∧ ∃ b ∈ x.batch, ∃ c ∈ y.batch, b.sid = c.sid
/-- The game with drawn secrets, on a fixed table and fixed seeds. -/
def Drawn.run [Width] (dec : Decoder) (g : Table) (ids : Fin p.N → Seed) (v : Vault K) (NG N : ℕ) (𝒜 : Adversary p) :
    Prog Empty (fun _ => Unit) Prop := do
  let ((name, m, σ), s) ← (𝒜 (keys κ ids)).serve (Drawn.answer κ K ids g H E Ends dec wd v) ⟨[], [], [], [], [], []⟩
  if Drawn.Clash s then return True
  let some h := s.disk.find? (·.held.sharing.name = name) | pure False
  let k := h.held.sharing
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧ s.Open κ ids (Party.oracles κ g) (·.sharing) Drawn.log NG N h m)
end Gyre.Party.Many
