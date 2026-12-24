import Refine.MoulinMajorityFull.Proof.JoinPlanKeys
import Refine.MoulinMajorityFull.Proof.JoinPlanSettle
import Refine.MoulinMajorityFull.Proof.JoinPlanSigns
import Refine.MoulinMajorityFull.Proof.JoinPlanWireEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanWireStart
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

section
variable (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {r : RunOf G} {l m l'}
include hG
theorem key_plan {ρ : ℕ} (ht : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hj : r.party ∈ G.members ρ) (hk : r.kind = 1) (hf : r.round = 1)
    (home : r.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee])) (origin : r.origin = d.origin) {k}
    (e : next X (Run.prog (startRun K d (keyRest K d)) (Here.begin r.party (.keygen ρ) r.parts)) l = .wait m k l') :
    RoundPlan X keyView d (.keygen ρ) r k :=
  key_plan' K X d hG ht hj hk hf home origin e
theorem batch_plan {S key} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (hj : r.party ∈ S) (hk : r.kind = 2) (hf : r.round = 1)
    {k} (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key n) r.parts)) l = .wait m k l') :
    RoundPlan X poolView d (.batch S key n) r k :=
  batch_plan' K X d hG ht hj hk hf e
theorem reshare_plan {S key ρ} (ht : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) (hj : r.party ∈ S ∪ G.members ρ)
    (hk : r.kind = if r.party ∈ S then 3 else 4) (hf : r.round = 1) (key' : KeyInfo) (ρ' : ℕ)
    (new : r.party ∉ S → r.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee]) ∧ r.origin = d.origin ∧ r.rho = key'.rho ∧ r.t = key'.t)
    {k} (e : next X (Run.prog (startRun K d (reshareRest K d key' ρ')) (Here.begin r.party (.reshare S key ρ) r.parts)) l = .wait m k l') :
    RoundPlan X keyView d (.reshare S key ρ) r k :=
  reshare_plan' K X d hG ht hj hk hf key' ρ' new e
theorem online_plan {S key} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (hj : r.party ∈ S) (hk : r.kind = 5) (hf : r.round = 1)
    {H : Here G} (keep : OutputShares) (p : ReadyBatch) {ts : List ℕ} (msg : Bytes) (task : H.l.task = .batch S key n) (seat : H.l.party = r.party)
    (bare : H.bare = false) (start : H.l.start = H.l.n) (low : 3 ≤ H.l.n) (tries : H.l.attempts = ts.length ∧ r.attempts = ts.length)
    (live : H.l.live = 0) (hts : ts ≠ [] ∧ ts.Nodup) {k}
    (e : next X (Run.prog (late K keep (serve d keep) (signingHere H.l.task H.l.party p ts msg)) H) l = .wait m k l') :
    RoundPlan X onlineView d (.batch S key n) r k :=
  online_plan' K X d hG ht hj hk hf keep p msg task seat bare start low tries live hts e
end

variable (k : Kit G) (X : Tables) (ch : Pick)
theorem reply_early_fine (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) (hk0 : p.H.l.task.slots = 0) :
    Fine X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) :=
  reply_early_fine' k X ch hX hM hE hshare out hL common private' n h f hH hfeed hcalls hw0 hk0
theorem reply_early_fine_packed (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) (hk : p.H.l.task.slots ≠ 0) :
    FineAll X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) :=
  reply_early_fine_packed' k X ch hX hM hE hshare out hL common private' n h f hH hfeed hcalls hw0 hk
theorem reply_late_fine (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {keep : OutputShares} {d : Duty G} {γ : Type}
    {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} (hM : MirrorL k.K s c p keep (serve d keep) fin rest)
    (out : β → Option Bytes) (hL : EndsL out fin rest) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hk0 : p.H.l.task.slots = 0) :
    Fine X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) :=
  reply_late_fine' k X ch hX hM out hL common private' n h f hH hk0
theorem start_link {s : OnState G} {j data parts t keys} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) (f : Feed) {l}
    (e : (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1.1.links[s.1.1.links.length]? = some l) :
    l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0 :=
  start_link' k X ch hT f e

variable {k X}
theorem Agree.plan {view : β → Ending} {d t} {r : RunOf G} {p : Paused G β} {c common private' φ h out tries M D} {g : Moved G}
    (hP : RoundPlan X view d t r p.prog) (hAt : r.At t p.H) (hs : h.sound = true) (hF : Fine X c p common private' φ h g)
    (hM : ∀ s' p', M s' p' → ∃ l, s'.1.1.links[c]? = some l ∧ Same l p'.H.l ∧ l.isOpen = true)
    (hA : Agree k out tries h M D g (next X (p.prog (some (common, private', φ))) (stepLine h)))
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := by assumption) :
    let r' := (r.heard X common private').kept t (g.1.getD [])
    Agree k out tries h (fun s' p' => M s' p' ∧ RoundPlan X view d t r' p'.prog ∧ r'.At t p'.H) D g
      (next X (p.prog (some (common, private', φ))) (stepLine h)) :=
  Send.plan_next hP hAt hs hF hM hA hpass
end Refine.MoulinMajorityFull
