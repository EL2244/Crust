import Refine.Serac.Statement.Attempts
import Refine.Serac.Statement.Kits
import Refine.Serac.Statement.Nonces
import Refine.Serac.Statement.Party
import Refine.SeedEngine.Statement.Safe
/-! # What each kind of batch gives to the holder and to the coordinator

Kinds are numbered as in orders: 0 for attempts, 1 for nonces and 2 for kits. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.party (Party Running)
open seed_engine (run.Run keys.Keys keys.Terms)
open seed_engine.program (Plan)
open Refine.SeedEngine.Batch (Aligns Reached OnFields GuardedFields IsShown)
variable [X : serac.Ext]

section
variable (aes : Cipher)
/-- The engine lacks good strings in this round of the run r: at the reply, or at the message after the caller's turn T. -/
def Dry (k : keys.Keys) (r : run.Run) (reply : Slice U8) (T : run.Run → run.Run → Prop) : Prop :=
  (∃ x, Batch.Runs r x ∧ x.take aes k (bytes reply.val) = .error .dry) ∨
  ∃ r₁ r₂ x, run.Run.take r k reply = .ok (.Ok (), r₁) ∧ T r₁ r₂ ∧ Batch.Runs r₂ x ∧ x.send aes k = .error .dry
/-- The run holds a state that the engine reaches. -/
def Engaged (r : run.Run) : Prop := ∃ x, Reached aes x ∧ Batch.Runs r x
/-- After a reply that is taken, the turn T leaves such a state too. -/
def Hands (k : keys.Keys) (r : run.Run) (reply : Slice U8) (T : run.Run → run.Run → Prop) : Prop :=
  ∀ r₁ r₂, run.Run.take r k reply = .ok (.Ok (), r₁) → T r₁ r₂ → Engaged aes r₂

def runOf : Running → run.Run | .Attempts B => B.run | .Nonces B => B.run | .Kits B => B.run
/-- The turn of a batch takes the run r₁ to r₂. -/
def Turned (sh : key.Share) : Running → run.Run → run.Run → Prop
  | .Attempts B, r₁, r₂ => ∃ y y', Attempts.Prepares sh B y ∧ Attempts.work sh B.layout y r₁ = some (.ok y', r₂)
  | .Nonces B, r₁, r₂ => Nonces.turn sh B.layout r₁ = some (.ok (), r₂)
  | .Kits B, r₁, r₂ => Kits.turn sh.group.profile B.layout r₁ = some (.ok (), r₂)
/-- On the reply b the pass of the batch does not halt, nor does its round unless the engine runs dry. A pass gives what memory takes,
under the digest of the run. -/
def Flows (sh : key.Share) (k : keys.Keys) (o : order.Order) (b : Slice U8) (B : Running) : Prop :=
  let (p, j, wet) := (sh.group.profile, sh.me.val, ¬ Dry aes k (runOf B) b (Turned sh B))
  Engaged aes (runOf B) ∧ match B with
  | .Attempts B => (∃ y, Attempts.Prepares sh B y ∧ (wet → (∃ a, Attempts.round sh B.layout y B.run k b = .ok (some a)) ∧
        Hands aes k B.run b fun r₁ r₂ => ∃ y', Attempts.work sh B.layout y r₁ = some (.ok y', r₂)) ∧ ∃ a, pass (Attempts.made sh B.layout y) B.run b = .ok (some a)) ∧
      ∀ made, attempts.Batch.finish B sh b = .ok (.Ok made) → FitMade p j o made ∧ made.digest = B.run.g
  | .Nonces B => Nonces.Shaped p B.layout ∧
      (wet → (∃ a, round (Nonces.turn sh B.layout) B.run k b = .ok (some a)) ∧ Hands aes k B.run b (Turned sh (.Nonces B))) ∧
      (∃ a, pass (Nonces.made sh B.layout) B.run b = .ok (some a)) ∧
      ∀ x, nonces.Batch.finish B sh b = .ok (.Ok x) → FitNonces p j o x.2.val ∧ x.1 = B.run.g
  | .Kits B => Kits.Shaped p B.layout ∧
      (wet → (∃ a, round (Kits.turn p B.layout) B.run k b = .ok (some a)) ∧ Hands aes k B.run b (Turned sh (.Kits B))) ∧
      (∃ a, pass (Kits.made p B.layout) B.run b = .ok (some a)) ∧
      ∀ x, kits.Batch.finish B sh b = .ok (.Ok x) → FitKits p o x.2.1.val x.2.2 ∧ x.1 = B.run.g
end

/-- Inv holds of each batch of this kind from its start on, and gives Flows. -/
structure Sound (aes : Cipher) (kind : ℕ) (Inv : key.Share → keys.Keys → order.Order → Running → Prop) : Prop where
  starts : ∀ P b s q o places (at' : Slice Usize) fresh, FitParty P → admitted P b = .ok (s, q, o, places) → kindOf o.task = kind →
    nats at'.val = places → ∃ x, begin P s q o at' fresh = .ok x ∧ ∀ a, x = .Ok a → Inv P.share P.keys o a.1
  flows : ∀ sh k o B b, Inv sh k o B → Flows aes sh k o b B
  steps : ∀ P o B b out B', Inv P.share P.keys o B → ¬ Dry aes P.keys (runOf B) b (Turned P.share B) → stepOf P b B = .ok (.Ok out, B') →
    Inv P.share P.keys o B'
/-- From Join on, each batch of this kind flows on all replies. -/
def Kind (kind : ℕ) : Prop := Words64 → ∀ aes, Aes inferInstance aes → Aligns inferInstance → ∃ Inv, Sound aes kind Inv

/-- The cut place of the plan replies J' for n attempts, and the bits for void attempts. -/
def CutShown (P : Plan) (L : attempts.Layout) (n t : ℕ) : Prop :=
  let s := Batch.step P L.difference.1.val
  L.difference.1.val < P.steps.val.length ∧ s.mask = none ∧ s.public = some L.difference.2.1 ∧ s.voids = some L.difference.2.2 ∧
  IsShown P L.difference.2.1.val .Residue (n * 1536) ∧ IsShown P L.difference.2.2.val .Bit (n * t)
/-- The program returns. Its plan lies on fields, in the sealed form but for its guards. -/
def PlansAttempts : Prop := Words64 → ∀ p t (S A : U32) τ names, Row p → Valid t → Attempts.Sized p names →
  ∃ r, Attempts.program p t S A τ (NunatakCores.lists names.val) = .ok r ∧ ∀ a, r = .Ok a →
    (if p.sealed then GuardedFields a.2 else OnFields a.2) ∧ CutShown a.2 a.1 names.val.length (T p)

/-- **Batches of attempts meet no halt** (a read or a give out of place, as in Turns). -/
def AttemptsFlow : Prop := Kind 0 ∧ PlansAttempts

end Refine.Serac
