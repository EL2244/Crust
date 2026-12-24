import Refine.MoulinMajorityFull.Proof.ClaimFedGame
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.Task
/-! # What the model of a party's calls needs of its runs

The model partyQ takes its runs, its operations on ready batches and the cap on a dealing as parts. QParts.Sound says
that these parts meet the runs on bytes of Proof.LocalRuns. The modules Proof.ClaimKeeps… show from it that each kind
of move keeps the relation Tied. -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

abbrev fedQ := besideFed k (relayPlain k N fin) out last
/-- What the run on bytes reads for the need of a start, at party j of the game's task t: the host keys of the parties,
the share and pair keys if a stored share is used, the committee on which a share will be stored, the party's point,
and the name of the old share at a new party. -/
def needDuty {G : Setup} (t : MoulinMajority.Task G) (tk : Asked) (j : Party G) : NeedQ → Duty G
  | .key roster => { hostKey := fun i => hostAt roster (G.point i - 1), committee := roster, point := G.point j }
  | .batch r _ =>
    { hostKey := fun i => hostAt r.committee (G.point i - 1), share := r.share, keys := fun i => r.pair (G.point i), point := G.point j }
  | .reshare r _ nr =>
    { hostKey := fun i => if i ∈ t.parties then hostAt r.committee (G.point i - 1) else hostAt nr (G.point i - 1), share := r.share,
      keys := fun i => if i ∈ t.parties then r.pair (G.point i) else [], point := G.point j }
  | .join jq =>
    { hostKey := fun i => if i ∈ t.parties then hostAt jq.old (G.point i - 1) else hostAt jq.new (G.point i - 1), committee := jq.new,
      point := G.point j, origin := tk.keyShare.getD [] }
/-- How the values of the model's run read as the ends of a run on bytes, under view: a report, a last message or the end
of a signing session alike. A ready batch must stand for the game's (ReadyAs), with its run identifier, the name in
part 5 of the task, and the relation readyIs. -/
def ViewOfParts {G : Setup} {γ : Type} (pq : QParts B W) (X : Tables) (parts : List Bytes)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop) (view : γ → Ending) : Prop :=
  ∀ o L b, R (.Ok o) L b → match o with
    | .key rep => view b.1 = .report rep
    | .reshared l => view b.1 = .reshared l
    | .online l => view b.1 = .online l
    | .batch rb => ∃ pool keep, view b.1 = .ready pool keep ∧ ReadyAs (pq.ops X) rb pool ∧ (pq.ops X).sid rb = b.2.l.sid ∧
        List.ofFn ((pq.ops X).keyShare rb) = parts.getD 5 [] ∧ ∃ dL, pq.readyIs X rb b.2 keep dL pool
    | .helped l => view b.1 = .reshared l
/-- The model's run meets the run on bytes of the task's kind (key generation, batch or resharing), from its beginning and
on each line that starts a step with replies that fit (ShortPast). Errors read through endKindQ, and values through
ViewOfParts. -/
def StartMeets {G : Setup} (pq : QParts B W) (X : Tables)
    (run : Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result (DoneQ B) EndQ × Line)) (d : Duty G) (t : MoulinMajority.Task G)
    (j : Party G) (parts : List Bytes) : Prop :=
  match t with
  | .keygen _ => ∃ (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → Last Bytes × Here G → Prop),
      (∀ r L b, R r L b → ∃ o, r = .Ok o) ∧ ViewOfParts pq X parts R keyView ∧
      ∀ past h, ShortPast (Line.start past (some h)) → Meets X id endKindQ (run (Line.start past (some h)))
        ((startRun X.K d (keyRest X.K d)).run (Here.begin j t parts)) (Line.start past (some h)) R
  | .batch _ key _ => ∃ (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → Last (ReadyBatch × OutputShares) × Here G → Prop),
      (∀ r L b, R r L b → ∃ o, r = .Ok o) ∧ ViewOfParts pq X parts R poolView ∧
      ∀ past h, ShortPast (Line.start past (some h)) → Meets X id endKindQ (run (Line.start past (some h)))
        ((startRun X.K d (batchRestK X.K d key)).run (Here.begin j t parts)) (Line.start past (some h)) R
  | .reshare _ key ρ => ∃ (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → Last Bytes × Here G → Prop),
      (∀ r L b, R r L b → ∃ o, r = .Ok o) ∧ ViewOfParts pq X parts R keyView ∧
      ∀ past h, ShortPast (Line.start past (some h)) → Meets X id endKindQ (run (Line.start past (some h)))
        ((startRun X.K d (reshareRest X.K d key ρ)).run (Here.begin j t parts)) (Line.start past (some h)) R

/-- The parts of the model meet the runs on bytes. carried and carriedPacked: the cap on a dealing is the relay's test,
for a valid task on a committee that is laid out, on 64-bit words. starts: at each start that the model admits, on
valid committees, host keys and stored shares that agree with the game's lists, its run meets StartMeets. phases: a
signing session on a ready batch meets onlineRun, for an opening of the batch's run identifier. onlineKeeps: after the
attempts are taken, the batch stands ready with the rest, and keeps its run identifier and stored share. -/
structure QParts.Sound (pq : QParts B W) : Prop where
  carried : ∀ (G : Setup) (X : Tables) (t : Asked) (ρ : ℕ) (rb : Bytes), t.Fits → t.kind = 2 → Laid G ρ rb → G.Ok →
    System.Platform.numBits = 64 → (∀ s ∈ t.parties, ∃ i ∈ G.members ρ, G.point i = s) →
    (Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val : MoulinMajority.Task G).Ok →
    ((Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val : MoulinMajority.Task G).partyList ++
      (Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val : MoulinMajority.Task G).receiverList).length +
      2 * (Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val : MoulinMajority.Task G).f + 1 ≤
        Aeneas.Std.Usize.max →
    ((pq.rd X).carried t rb = true ↔
      Carried' (G := G) (.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ t.attempts.val))
  carriedPacked : ∀ (G : Setup) (X : Tables) (t : Asked) (ρ : ℕ) (rb : Bytes) (k w : Fin 256), t.Fits → t.kind = 4 →
    t.pack = some (k, w) → Laid G ρ rb → G.Ok → System.Platform.numBits = 64 → (∀ s ∈ t.parties, ∃ i ∈ G.members ρ, G.point i = s) →
    k ≠ 0 → (Task.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ ⟨t.attempts.val, k.val, w.val⟩ : MoulinMajority.Task G).Ok →
    ((pq.rd X).carried t rb = true ↔
      CarriedPacked (G := G) (.batch ((G.members ρ).filter fun i => G.point i ∈ t.parties) ⟨0, 0, ρ, 0, 0⟩ ⟨t.attempts.val, k.val, w.val⟩))
  starts : ∀ (G : Setup) (X : Tables) (s : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (place : ℕ) (need : NeedQ)
    (dd : Bytes) (ws : Wires G) (j : Party G) (parts : List Bytes) (t : MoulinMajority.Task G) (keys : Party G → ℕ), G.Ok →
    (∀ j : Party G, G.point j ≤ (G.members (G.committee j)).card) →
    (∀ y, X.valid y = decide (X.K.key y)) → (∀ y : Bytes, y.length = 1568 → X.K.ct y) →
    (∀ key c, (X.K.enc key c).1.length = 1568) → s.Takes X →
    (∀ a jq n, s.party.approvals.new a = some (jq, n) → ∃ (rho : Shared.Gauss.Key) (T : Vec 6 Fq), jq.key = List.ofFn rho ++ packT T) →
    taskIn dd = some tk →
    (if packedTask dd = true then PartyQ.admitPacked (pq.rd X) X { s.party with host := s.party.host.enter box } tk new
      else PartyQ.admit (pq.rd X) X { s.party with host := s.party.host.enter box } tk new) = some (place, need, true) →
    testsOf X ws j dd = some (parts, t, keys) → t.Ok → (t.partyList ++ t.receiverList)[place]? = some j →
    (∀ x ∈ ws.committees, x.2.2 = X.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1) →
    (∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x') →
    (∀ e ∈ ws.stored, e.2.1.length = 64) →
    (∃ x ∈ ws.committees, x.2.1 = s.party.committee) →
    (∀ r b, (need = .batch r b ∨ ∃ nr, need = .reshare r b nr) → ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → e.1 = j →
      r.rho = e.2.2.1.rho ∧ r.t = e.2.2.1.t ∧ (∃ x ∈ ws.committees, x.1 = e.2.2.1.committee ∧ x.2.1 = r.committee) ∧
        r.party = G.point j ∧ savedIn X (tk.keyShare.getD []) b = some r) →
    (∀ r b nr, need = .reshare r b nr → ∃ x ∈ ws.committees, x.2.1 = nr ∧ tk.new = some x.2.2) →
    (∀ jq, need = .join jq → (∃ x ∈ ws.committees, x.2.1 = jq.new ∧ tk.new = some x.2.2) ∧
      (∃ x ∈ ws.committees, x.2.2 = tk.committee ∧ x.2.1 = jq.old) ∧
      ∀ e ∈ ws.stored, e.2.1 = tk.keyShare.getD [] → (∃ x ∈ ws.committees, x.2.2 = tk.committee ∧ x.1 = e.2.2.1.committee) →
        jq.key = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t) →
    StartMeets pq X (pq.run X (dutyOf dd place need)) (needDuty t tk j need) t j parts
  phases : ∀ (G : Setup) (X : Tables) (rb : B) (H : Here G) (keep : OutputShares) (dL : Duty G) (pool : ReadyBatch) (data tries msg : Bytes)
    (wv : W) (rb' : B), System.Platform.numBits = 64 → pq.readyIs X rb H keep dL pool →
    (pq.ops X).take rb true tries msg = some (.ok (wv, rb')) → decodeParts data = some [H.l.sid, tries, msg] →
    tries = counted (tries.tail.map (·.val)) →
    ∃ R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → Last Bool × Here G → Prop,
      (∀ t L b, R t L b → ∃ o, t = .Ok o) ∧ (∀ o L b, R (.Ok o) L b → ∃ l, o = .online l ∧ onlineView b.1 = .online l) ∧
      ∀ past h, ShortPast (Line.start past (some h)) →
        Meets X id endKindQ (pq.run X (.online rb' tries msg wv) (Line.start past (some h)))
          ((onlineRun X.K dL keep pool data).run H) (Line.start past (some h)) R
  onlineKeeps : ∀ (G : Setup) (X : Tables) (rb : B) (H : Here G) (keep : OutputShares) (dL : Duty G) (pool : ReadyBatch) (tries msg : Bytes)
    (wv : W) (rb' : B), pq.readyIs X rb H keep dL pool → (pq.ops X).take rb true tries msg = some (.ok (wv, rb')) →
    pq.readyIs X rb' H keep dL { pool with image := fun τ => if τ ∈ (risingIn tries).getD [] then none else pool.image τ } ∧
      (pq.ops X).sid rb' = (pq.ops X).sid rb ∧ (pq.ops X).keyShare rb' = (pq.ops X).keyShare rb

def StepKeeps (d : Drawn) (x : Move G) : Prop :=
  ∀ n (w : World (partyQ (G := G) pq) (Tables.of k r d)) t hist u, Tied k N fin out last (Tables.of k r d) pq n hist w t →
    (x.isOra = false → n < M) → ∀ res ∈ ((fedQ k N fin out last).step (Tables.of k r d) x u t).support,
      ¬ Stop (Tables.of k r d) x u hist res.2.2 → (World.move k N (partyQ pq) (Tables.of k r d) u x w).1 = res.1 ∧
        Tied k N fin out last (Tables.of k r d) pq (n + (!x.isOra).toNat) (x.keep hist res.2.2)
          (World.move k N (partyQ pq) (Tables.of k r d) u x w).2 res.2.1

end Refine.MoulinMajorityFull
