import Refine.OutsideTables.Statement.Helper
import Refine.OutsideTables.Statement.Desk
import Refine.Frazil.Statement.Dense
import Refine.Frazil.Statement.Ends
/-! # Batches and key generation return on all bytes

The other files take the calls of the engine, of a batch and of key generation as they return. Here the states are those that calls reach
from the start, on any bytes, by steps that find their strings. In these states the premises on shapes and rounds hold, and each call
returns unless a stream holds too few good strings. -/
noncomputable section
namespace Refine.OutsideTables.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.key (Share Keygen Host)
open outside_tables.batch (Batch)
open outside_tables.helper (Helper)
open outside_tables.coordinator (Coordinator)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open Refine.SeedEngine.Batch (Aligns Reached Runs Plain Coordinates)
open Refine.Frazil (Serves Rich ShareOn GroupOn Listed)
open Refine.Frazil.Batch (Laid Took Passed Shaped Refuses)
open Refine.Frazil.Joined (KeyWet Dense)
variable [X : Ext] (aes : Cipher)

/-! ## A batch -/
section
variable (sh : Share) (k : Keys)
/-- The streams of the engine hold enough good strings for the reply b, and for the message that follows the work of the helper. -/
def WetReply (B : Batch) (b : Slice U8) : Prop := ∀ x, Reached aes x → Runs B.run x → x.take aes k (bytes b.val) ≠ .error .dry
def Wet (B : Batch) (b : Slice U8) : Prop := WetReply aes k B b ∧ ∀ r d y, Run.take B.run k b = .ok (.Ok (), r) →
  (if r.done.val = 0 then Drew (ofBatch aes k (bytes r.rid.val)) (pro sh) B.order d else d = B.drawn) →
  Reached aes y → Runs (worked sh B d r).run y → y.send aes k ≠ .error .dry
/-- The states after start and after each step that is not refused and finds its strings. -/
inductive Reaches : Batch → Prop
  | start s q o without B out : SeedEngine.Formed q → Fits (pro sh) o → Batch.start sh k s (q, o) without = .ok (.Ok (B, out)) → Reaches B
  | step B b out B' : Reaches B → Wet aes sh k B b → Batch.step B sh k b = .ok (.Ok out, B') → Reaches B'
end
/-- The calls on AES, on hashes and on alignment behave. -/
def Outside : Prop := Standard X aes ∧ Aligns X.toFrazil.toSeedEngine

/-- **The premises on shapes hold,** the run holds a state of the engine's machine before a reply and after the work, where each wire that
is due is given, and step and finish return on all bytes, and start on all requests that decode. -/
def Flows : Prop := ∀ aes, Outside aes → ∀ sh k, FitShare sh → Fit k → k.me = sh.me → let p := pro sh
  (∀ s q o without, SeedEngine.Formed q → ∃ x, Batch.start sh k s (q, o) without = .ok x) ∧ ∀ B (b : Slice U8), Reaches aes sh k B → let o := inner B.order
    (Fits p B.order ∧ Serves k.terms p.inner ∧ ∃ x, Reached aes x ∧ Runs B.run x) ∧
    (∀ r, WetReply aes k B b → Run.take B.run k b = .ok (.Ok (), r) → Laid p.inner o B.layout r.plan ∧ Took p.inner o B.layout r ∧
      (r.done.val ≠ 0 → Drawn p B) ∧ B.x.val.val.length < 2 ^ 30 ∧
      ∀ d, ¬ Refuses B.layout r → ∃ y, Reached aes y ∧ Runs (worked sh B d r).run y ∧ y.Complete) ∧
    (∀ g r, Run.finish B.run b = .ok (.Ok g, r) → Shaped p.inner o B.layout ∧ Passed p.inner o B.layout r ∧ Drawn p B ∧ Nonces p B) ∧
    (Wet aes sh k B b → ∃ x, Batch.step B sh k b = .ok x) ∧ (Dense → Wet aes sh k B b) ∧
    Batch.finish B sh b ⦃ x => ∀ m, x = .Ok m → FitMade p m ⦄

/-- The helper is in shape, and its batch in work is in a state that is reached. -/
def Running (H : Helper) : Prop := FitHelper H ∧ ∀ B ∈ H.work, Reaches aes H.share H.keys B
/-- **A helper runs on.** From new on all calls but record and used, which HelperJoins states, return on all bytes and keep Running, on rich and dense streams and while its counts stay
under 2^63. -/
def RunsOn : Prop := ∀ aes, Outside aes → Rich → Dense →
  (∀ sh k x, FitShare sh → Fit k → FitPairs x → Helper.new sh k x ⦃ r => ∀ H, r = .Ok H → Running aes H ⦄) ∧
  ∀ H (b : Slice U8), Running aes H → Helper.abandon H ⦃ Running aes ⦄ ∧ (∀ S, ∃ x, Helper.enrol H S = .ok x) ∧
    (∃ x, Helper.waits_for_verdict H = .ok x) ∧ (∀ fresh, Helper.impl.salt H fresh ⦃ _ H' => Running aes H' ⦄) ∧
    ((∀ x ∈ H.used.val, x.val < 2 ^ 63) → Helper.join H b ⦃ _ H' => Running aes H' ⦄) ∧ Helper.step H b ⦃ _ H' => Running aes H' ⦄ ∧
    ∀ fresh, Helper.verdict H fresh b ⦃ _ H' => Running aes H' ⦄

/-! ## The coordinator -/
/-- The coordinator holds the board b, and its relay holds a state of the engine's coordinator on the plan of the order. -/
def Leading (c : Coordinator) (b : Desk.Board) : Prop := Desk.At c b ∧ ∀ w ∈ b.work, ∃ G x,
  frazil.batch.plan c.record.profile.inner c.terms (inner w.1) = .ok (.Ok G) ∧ Plain G ∧ Coordinates G w.2.2 x
def Leads (c c' : Coordinator) : Prop := c'.record = c.record ∧ c'.terms = c.terms ∧ ∃ b, Leading c' b
/-- **The coordinator leads on.** From new on all calls that change its state return on all bytes and keep Leading, on rich streams and
while its counts stay small. A request that it admits is not refused by the plan. -/
def LeadsOn : Prop := ∀ aes, Standard X aes → Rich →
  (∀ g t s, FitRecord g → Coordinator.new g t s ⦃ r => ∀ c, r = .Ok c → c.record = g ∧ ∃ b, Leading c b ⦄) ∧
  ∀ c b, Leading c b → Desk.Small b →
    Coordinator.fail c ⦃ Leads c ⦄ ∧ Coordinator.discard c ⦃ Leads c ⦄ ∧ Coordinator.abandon c ⦃ Leads c ⦄ ∧
    Coordinator.resume c ⦃ _ c' => Leads c c' ⦄ ∧ (∀ s, Coordinator.reschedule c s ⦃ _ c' => Leads c c' ⦄) ∧
    (∀ S, Coordinator.retire c S ⦃ _ c' => Leads c c' ⦄ ∧ ∀ ctx M, Coordinator.begin c S ctx M ⦃ _ c' => Leads c c' ⦄) ∧
    (∀ o, Fits c.record.profile o → ∃ G, frazil.batch.plan c.record.profile.inner c.terms (inner o) = .ok (.Ok G)) ∧
    ∀ m : Messages, (∀ S, Coordinator.enrolled c S m ⦃ _ c' => Leads c c' ⦄) ∧ (∀ o, Coordinator.request c o m ⦃ _ c' => Leads c c' ⦄) ∧
      Coordinator.batch c m ⦃ _ c' => Leads c c' ⦄ ∧ Coordinator.handed c m ⦃ _ c' => Leads c c' ⦄ ∧
      Coordinator.round c m ⦃ _ c' => Leads c c' ⦄

/-! ## Key generation -/
/-- The states of a helper that calls with the keys k and x, after steps that find their strings, and those of the coordinator. -/
inductive Makes (k : Keys) (x : Pairs) : Keygen → Prop
  | new fresh K out : Keygen.new k x fresh = .ok (.Ok (K, out)) → Makes k x K
  | step K b r K' : Makes k x K → KeyWet aes k K.inner b → Keygen.step K k b = .ok (r, K') → Makes k x K'
inductive Hosted : Host → Prop
  | new p t setup tie H : Host.new p t setup tie = .ok (.Ok H) → Hosted H
  | round H m r H' : Hosted H → Host.round H m = .ok (r, H') → Hosted H'
/-- **Key generation runs on.** The premises on shapes of the base hold in each state that is reached, and all calls return on all bytes,
unless a stream holds too few good strings. A share that finish gives is in shape and was made on these keys, which serve its row. -/
def MakesOn : Prop := ∀ aes, Outside aes →
  (∀ k x, Fit k → FitPairs x → (∀ fresh, ∃ y, Keygen.new k x fresh = .ok y) ∧ ∀ K (b : Slice U8), Makes aes k x K →
    (Frazil.Keygen.Fits K.inner ∧ Frazil.Keygen.Same K.inner k ∧ Serves k.terms K.inner.profile ∧ K.inner.profile = x.profile.inner) ∧
    (∀ r₀ ∈ K.inner.run, ∀ r, KeyWet aes k K.inner b → Run.take r₀ k b = .ok (.Ok (), r) →
      Frazil.Keygen.Serves K.inner.profile K.inner.layout r ∧ ∃ σ h, Frazil.Keygen.Before aes K.inner k r σ h) ∧
    (∀ r₀ ∈ K.inner.run, ∀ g r, Run.finish r₀ b = .ok (.Ok g, r) →
      Frazil.Keygen.Ends K.inner.layout r ∧ ∃ w ∈ K.inner.work, ∃ σ h, ∃ d ≥ 3, Frazil.Keygen.Holds σ K.inner.profile d w h) ∧
    (∀ fresh base, frazil.keygen.Keygen.finish K.inner k b fresh = .ok (.Ok base) → ShareOn Listed base ∧ base.group.profile = x.profile.inner) ∧
    (KeyWet aes k K.inner b → ∃ y, Keygen.step K k b = .ok y) ∧ (Dense → KeyWet aes k K.inner b) ∧ (∃ y, Keygen.waits_for_verdict K = .ok y) ∧
    ∀ fresh, Keygen.finish K k x b fresh ⦃ r => ∀ sh, r = .Ok sh → FitShare sh ∧ MadeOn sh k x ∧ sh.record.group.setup = k.«name» ∧ Serves k.terms (pro sh).inner ⦄) ∧
  (∀ p t setup tie, ∃ y, Host.new p t setup tie = .ok y) ∧
  ∀ H, Hosted H → (Listed H.inner.profile ∧ Serves H.inner.terms H.inner.profile ∧ ∀ v ∈ H.inner.relay, seed_engine.relay.Relay.ended v = .ok true →
      Frazil.Keygen.HasRho v.publics.val H.inner.layout ∧ Frazil.Keygen.HasT v.publics.val H.inner.layout) ∧
    (∀ g, frazil.keygen.Host.group H.inner = .ok (some g) → GroupOn Listed g) ∧ (∀ m, ∃ y, Host.round H m = .ok y) ∧ Host.record H ⦃ r => ∀ g, r = .Ok g → FitRecord g ∧ g.profile = H.profile ⦄

omit X in
/-- **On rich streams** an enrolment, a hand-off, each message to a signer and each round of the coordinator have a value. -/
def Ends : Prop := Rich → (∀ sh layer, (∀ S, (enrolment sh layer S).isSome) ∧ ∀ m fresh, (handOff sh layer m fresh).isSome) ∧
  (∀ s (m : Memory) A b, (m.sign s A b).isSome) ∧
  ∀ (g : key.Record) (b : Desk.Board) answers, Desk.FitBoard g.profile b → (b.round g answers).isSome

end Refine.OutsideTables.Joined
