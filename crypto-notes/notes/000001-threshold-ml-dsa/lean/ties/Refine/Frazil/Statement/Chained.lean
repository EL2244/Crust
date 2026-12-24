import Refine.Frazil.Statement.Batch
import Refine.Frazil.Statement.Keygen
/-! # From the first call of a batch or of key generation to the last

Facts on the code for all bytes and all runs that are not firm, where the calls return. They join the claims on single calls: what a later call asks of
the state, the earlier calls give. -/
noncomputable section
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine
open frazil.key (Share)
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
variable [X : Ext]

/-! ## A run -/
def rounds (r : Run) : ℕ := r.plan.rounds.val.length
/-- The plan, the name, the holder and its field stay, and so does the kind of run. -/
def Same (r r' : Run) : Prop := r'.plan = r.plan ∧ r'.rid = r.rid ∧ r'.me = r.me ∧ r'.small = r.small ∧ r'.firm = r.firm
/-- **A run counts its rounds by one,** takes its name from the request, keeps plan and name, stops at each refusal, and passes after Verdict only, which follows the
last round. -/
def Counts : Prop := ∀ k (b : Slice U8),
  (∀ s q G r out, Run.start k s q b G = .ok (.Ok (r, out)) → r.plan = G ∧ r.me = k.me ∧ r.stage = .Joined ∧ r.done.val = 0 ∧ r.firm = none ∧
    (Words64 → q.body.val.length < 2 ^ 32 → q.salts.val.length < 2 ^ 32 → bytes r.rid.val = rid q (bytes b.val))) ∧ ∀ r : Run, r.firm = none →
  (∀ a r', Run.take r k b = .ok (a, r') → Same r r' ∧ match a with
    | .Ok _ => r'.stage = .Ready ∧ (r.stage = .Joined ∧ r'.done = r.done ∨ r.stage = .Sent ∧ r'.done.val = r.done.val + 1)
    | .Err _ => r'.stage = .Stopped) ∧
  (∀ a r', Run.send r k = .ok (a, r') → Same r r' ∧ r'.done = r.done ∧ match a with
    | .Ok _ => r'.stage = if r.done.val = rounds r then .Verdict else .Sent
    | .Err _ => r'.stage = .Stopped) ∧
  ∀ a r', Run.finish r b = .ok (a, r') → Same r r' ∧ r'.done = r.done ∧ match a with
    | .Ok g => r.stage = .Verdict ∧ r'.stage = .Passed ∧ g = r.g
    | .Err _ => r'.stage = .Stopped
/-- The places of the next round, and vectors that agree outside the list l. -/
def next (r : Run) : List seed_engine.program.Step :=
  ((r.plan.rounds.val[r.done.val]?).elim [] (·.val)).filterMap fun p => r.plan.steps.val[p.val]?
def Outside (l : List Usize) (v v' : alloc.vec.Vec seed_engine.store.Data) : Prop := ∀ i ∉ nats l, v'.val[i]? = v.val[i]?
/-- The run forms no given or kept wire by itself, and it drops only bits that are no output. -/
def Tabled (r : Run) : Prop := (∀ l ∈ r.waiting.val, ∀ w ∈ l.val, ∀ x ∈ r.plan.nodes.val[w.val]?, x.op ≠ .Given ∧ x.op ≠ .Shown) ∧
  ∀ l ∈ r.dropped.val, ∀ w ∈ l.val, ∀ x ∈ r.plan.nodes.val[w.val]?, x.ring = .Bit ∧ x.output = false
/-- **A run keeps what it holds** over one call. No claim carries a value of the run's store to the pass. Statement.Joined shows that the
plans of batches on the eleven rows, and of key generation on these and the robust rows, have no link and no later checks. A reply changes public vectors at the
places of the next round alone, and an accepted reply to a round changes
points at their masks and kept wires alone. A message and finish
change no public vector. On a plan with no link and no later checks, a message before Verdict on a Tabled run (start gives Tabled, and take and send keep it)
keeps the given and kept wires that are
outputs or no bits, and a pass keeps the wires of the caller. -/
def Keeps : Prop := ∀ k (b : Slice U8), (∀ s q G r out, Run.start k s q b G = .ok (.Ok (r, out)) → Tabled r) ∧ ∀ r : Run, r.firm = none →
  (∀ a r', Run.take r k b = .ok (a, r') → (Tabled r → Tabled r') ∧
    Outside ((next r).flatMap fun s => s.public.toList ++ s.voids.toList) r.store.publics r'.store.publics ∧ (r.stage = .Sent → a = .Ok () →
      Outside ((next r).flatMap fun s => s.mask.toList ++ s.out.toList ++ s.also.val.flatMap fun x => [x.1, x.2]) r.store.points r'.store.points)) ∧
  (∀ a r', Run.send r k = .ok (a, r') → r'.store.publics = r.store.publics ∧ (Tabled r → Tabled r' ∧
    ((∃ out, a = .Ok out) → r.plan.link = none → r.plan.checks.val = [] → r.done.val ≠ rounds r → ∀ (w : ℕ), ∀ x ∈ r.plan.nodes.val[w]?,
      x.op = .Given ∨ x.op = .Shown → x.ring ≠ .Bit ∨ x.output → r'.store.points.val[w]? = r.store.points.val[w]?))) ∧
  ∀ a r', Run.finish r b = .ok (a, r') → r'.store.publics = r.store.publics ∧
    ((∃ g, a = .Ok g) → ∀ w < r.plan.own_wires.val, r'.store.points.val[w]? = r.store.points.val[w]?)

/-! ## A batch -/
open Batch in
/-- The states after start and after each step that is not refused, with the runs after all replies so far. The plan has the given wires, the lifts and the
opened bits of adders of the layout, with the nonces due by the
last round, and the engine holds what is due after each reply. -/
inductive Reaches (sh : Share) (k : Keys) : batch.Batch → List Run → Prop
  | start s q held o without B out : batch.Batch.start sh k s (q, held) o without = .ok (.Ok (B, out)) → Laid sh.group.profile o B.layout B.run.plan →
      (∀ l ∈ B.layout.nonces.val, (node B.run.plan l.x.val).ready.val ≤ rounds B.run) → Reaches sh k B []
  | step B past b r out B' : Reaches sh k B past → Run.take B.run k b = .ok (.Ok (), r) → Took sh.group.profile B.order B.layout r →
      batch.Batch.step B sh (k, k) b = .ok (.Ok out, B') → Reaches sh k B' (r :: past)
open Batch in
/-- **A batch holds what step and finish ask,** but for Took, Passed and the number of the share in the run, under each row on which any T holders sign and on
keys of each kind. Its sources are drawn under the name of its run, and before a pass it holds the points that
it formed in the round in which the nonces were due. -/
def Batches : Prop := ∀ aes, Real X aes → ∀ sh k B past (b : Slice U8), let p := sh.group.profile
  ShareOn Loose sh → Seeded k → Reaches sh k B past → Serves k.terms p ∧ Admits p B.order ∧
  (∀ r, Run.take B.run k b = .ok (.Ok (), r) →
    Laid p B.order B.layout r.plan ∧ (r.done.val ≠ 0 → Drawn p k.me.val B) ∧ B.x.val.val.length < 2 ^ 30) ∧
  ∀ g r, Run.finish B.run b = .ok (.Ok g, r) → Shaped p B.order B.layout ∧ Drawn p k.me.val B ∧ Formed p B ∧
    (ofBatch aes k (bytes r.rid.val)).Drew p B.order B.drawn ∧
    ∀ l ∈ B.layout.nonces.val, ∃ x ∈ past, x.done = (node r.plan l.x.val).ready ∧ B.x.val.val = formed p B.order B.layout x

/-! ## Key generation -/
open Keygen in
/-- The states after new, firm or sealed, which leave the keys k, and after each step on k that is not refused, with the runs after all replies so far. The plan has 15 rounds or
more, and the engine serves the program after each reply. -/
inductive Goes (p : Profile) (k : Keys) : keygen.Keygen → List Run → Prop
  | new kems fresh K out x : plannedOn p k.terms = .ok (.Ok x) → 15 ≤ x.1.rounds.val.length → keygen.Keygen.new p k kems fresh = .ok (.Ok (K, out)) →
      Goes p k K []
  | firm fresh K out x : p.firm → p.f = k.terms.f → plannedOn p k.terms = .ok (.Ok x) → 15 ≤ x.1.rounds.val.length →
      keygen.Keygen.firm k fresh = .ok (.Ok (K, out)) → Goes p k K []
  | sealed k₀ kems fresh K out x : Either k₀ → plannedOn p k₀.terms = .ok (.Ok x) → 15 ≤ x.1.rounds.val.length →
      keygen.Keygen.sealed p k₀ kems fresh = .ok (.Ok (K, out), k) → Goes p k K []
  | join K b out K' : Goes p k K [] → K.waiting.isSome → keygen.Keygen.step K k b = .ok (.Ok out, K') → Goes p k K' []
  | step K past b out K' r₀ r : Goes p k K past → K.waiting = none → K.run = some r₀ → Run.take r₀ k b = .ok (.Ok (), r) →
      Keygen.Serves K.profile K.layout r → keygen.Keygen.step K k b = .ok (.Ok out, K') → Goes p k K' (r :: past)
open Keygen in
/-- The sums of key and mask that the holder keeps are those that round 3 opened. -/
def OpenedIn (past : List Run) (l : keygen.Layout) (h : Held) : Prop :=
  ∃ x ∈ past, x.done.val = 3 ∧ h.opened = fun i => MoulinTables.unwrapped (l.moved.val.flatMap fun y => shown x y.2)[i]!
open Keygen in
/-- **Key generation holds what step and finish ask,** under each row on which any T holders sign and on keys of each kind. Before a share 15 rounds or more are done, the masks are those of the name of
the run, the key has moved on what round 3 opened, and the verdict b₁ b₂ has opened as 1. -/
def Keygens : Prop := ∀ aes, Real X aes → ∀ p on k K past (b : Slice U8), Loose p → EitherBy on k → Seeded k → Goes p k K past →
  FitsOn Loose K ∧ K.profile = p ∧ Keygen.Same K k ∧ Frazil.Serves k.terms p ∧ ∀ r₀ ∈ K.run, let σ := ofMove aes k (bytes r₀.rid.val)
    (∀ r, Run.take r₀ k b = .ok (.Ok (), r) → ∃ h, Before aes K k r σ h ∧ (3 < r.done.val → OpenedIn past K.layout h)) ∧
    ∀ g r, Run.finish r₀ b = .ok (.Ok g, r) → 15 ≤ r.done.val ∧ (∃ w ∈ K.work, ∃ h, Holds σ p r.done.val w h ∧ OpenedIn past K.layout h) ∧
      ∃ x ∈ past, x.done.val = 13 ∧ shown x K.layout.verdict.2 = [1]

end Refine.Frazil.Chained
