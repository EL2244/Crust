import Gyre.Party.Many.Proof.Defs
import Gyre.Party.Many.Proof.LinksGood
import Gyre.Party.Many.Proof.LinksWorth
import Gyre.Records.Proof.TypedSame
/-! # The translator's run on a table of coins for links, and the claim that ties it to the real service -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Primitives Seeds Service Book Slot Tag)
open Gyre.Records.Typed (In)
open Gyre.Records.Typed.Givers (marked)
open Gyre.Party.Bridge (Width wd su mat Seed32 bitsOf)
variable [Width] {p : Setup} (κ : Fixed) {K : ℕ} (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

abbrev TState (p : Setup) (κ : Fixed) (K : ℕ) := Records.Typed.State p (primitives p κ K)
abbrev TBook (p : Setup) (κ : Fixed) (K : ℕ) := Book p.N (primitives p κ K)
/-- A desk, a typed state with its mark, and a book. -/
abbrev Side (p : Setup) (κ : Fixed) (K : ℕ) := Desk p × (TState p κ K × Prop) × TBook p κ K
/-- A move of the translator against the parties with typed inputs on fixed tables, where links read the table of coins. -/
def rightMove (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K)) (mv : Move p) (d : Desk p) (s : TState p κ K)
    (b : TBook p κ K) : PMF (((mv.Reply × Desk p) × TState p κ K) × TBook p κ K) :=
  lawWith (fixedN gt (tabSvc { z with drawn := s.seeds, seat := Records.Typed.Linking.seatsOf s.procs }))
    ((((answerM κ K wd H E Ends z.public mv).run d).via (onTable κ gp)).serve (Records.Typed.answer enc (mat E) su H E z.public) s) b
/-- The same against the parties with a mark. -/
def markedMove (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K)) (mv : Move p) (d : Desk p) (s : TState p κ K × Prop)
    (b : TBook p κ K) : PMF (((mv.Reply × Desk p) × TState p κ K × Prop) × TBook p κ K) :=
  lawWith (fixedN gt (tabSvc { z with drawn := s.1.seeds, seat := Records.Typed.Linking.seatsOf s.1.procs }))
    ((((answerM κ K wd H E Ends z.public mv).run d).via (onTable κ gp)).serve (marked enc (mat E) su H E z.public) s) b
/-- The same as a host. -/
def hostR (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K)) (x : Move p) (u : Side p κ K) : PMF (x.Reply × Side p κ K) :=
  (markedMove κ H E Ends gt gp z x u.1 u.2.1 u.2.2).map fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)
/-- The translator's run against the parties with typed inputs, with its desk in view. -/
def tRun (gp : Table) (z : Seeds p.N (primitives p κ K)) (𝒜 : Adversary p) :
    Records.Typed.Code p (primitives p κ K) (((Bytes × Bytes × Sig) × Desk p) × TState p κ K × Prop) :=
  ((inner κ K wd H E Ends 𝒜 z.public).via (onTable κ gp)).serve (marked enc (mat E) su H E z.public) (⟨[], [], [], [], []⟩, False)
/-- The seeds beside a table of coins by slot and by a value `dg` of the other key. -/
def ringOf (z : Seeds p.N (primitives p κ K)) (dg : Bytes → Seed) (coins : Fin K → Seed → Seed32) : Ring p (primitives p κ K) :=
  { z with coins := fun a ek => bitsOf (coins a (dg ek)), drawn := [], seat := fun _ _ => none }
/-- The seeds whose links have the coins `k`. -/
def linked {π : Primitives} (z : Seeds p.N π) (k : Tag π.seats → Slot π → Key) : Seeds p.N π := { z with link := fun t b => π.wrap (z.kem b).1 (k t b) }
/-- A twin has appeared, or the mark is set. -/
def Side.Stops (u : Side p κ K) : Prop := u.1.twin = true ∨ Twin κ u.2.1.1 ∨ u.2.1.2
/-- The value of the run on the table of coins, which is followed through good states until it stops. -/
def tabWorth (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K)) (dg : Bytes → Seed)
    (φ : Bytes × Bytes × Sig → TState p κ K → Prop) (𝒜 : Adversary p) : ℝ≥0∞ :=
  worth (hostR κ H E Ends gt gp z) (Side.Stops κ) (fun u => Records.Typed.Linking.Good z.kem dg u.2.1.1 u.2.2) (fun a u => φ a u.2.1.1)
    (𝒜 fun j => if j ∈ p.C then [] else z.public j) (.empty, (⟨[], [], [], [], []⟩, False), .empty)
/-- On a uniform table of coins the run is worth no more than the chance of a win, the mark or a twin on the real service, whose links have uniform coins. -/
def Links : Prop := ∀ (p : Setup) κ K H E Ends (gt : (x : In p (primitives p κ K)) → x.Out) gp (z : Seeds p.N (primitives p κ K)) dg φ (𝒜 : Adversary p),
  mean (unif (Fin K → Seed → Seed32)) (fun c => tabWorth κ H E Ends gt gp (ringOf κ z dg c) dg φ 𝒜) ≤
    mean (unif (Tag p.T → Fin K → Key)) fun k => mean (lawWith (fixedN gt (realSvc (linked z k))) (tRun κ H E Ends gp (linked z k) 𝒜) .empty)
      fun r => Common.ind ((φ r.1.1.1 r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)
end Gyre.Party.Many
