import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesDepth
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {O Q : Type} {R : Q → Type} {o : Oracles} {κ : Party G → PairStreams × PairStreams} {τ : Party G → Vals → Mac}
  {ok : Party G → Vals → Mac → Bool} {t : Task G} {i : Party G} {l : Shares G} {c : Sessions.Coins G} {m : Memory G}

/-! ## The inner steps as functions -/
def tagsOf (τ : Party G → Vals → Mac) (a : Run G O O Q R β) : PartySteps G O Q R β → Party G → Mac
  | .send s _ => if a.party ∈ s.echo then fun j => τ j ((s.body a.own).entry j) else 0
  | _ => 0
def sendP (τ : Party G → Vals → Mac) (a : Run G O O Q R β) (p : PartySteps G O Q R β) : Out G × Run G O O Q R β :=
  ((Sessions.word a.own p, tagsOf τ a p), Sessions.next a a.own p)
theorem eval_send (late) (a : Run G O O Q R β) (p) : Hop.eval (answers o κ τ ok) (send t late a p) = sendP τ a p := by
  cases p with
  | send s k => unfold send sendP tagsOf; dsimp only; split_ifs <;> simp [Sessions.word, Sessions.next, answers]
  | _ => rfl
theorem eval_hear (late) (a : Run G O O Q R β) (r h tags) :
    Hop.eval (answers o κ τ ok) (hear t late a r h tags) = Sessions.took a r h fun j e => ok j e (tags j) := by
  unfold hear Sessions.took
  rcases a.wait with _ | k
  · rfl
  rcases a.log.head? with _ | ⟨s, b⟩
  · rfl
  simp only [eval_bind, eval_each, eval_call, eval_pure, answers]
theorem eval_proceed (a : Phase G) (p) : Hop.eval (answers o κ τ ok) (proceed t a p) = sendP τ a (Hop.eval o (Sessions.asked p)) := by
  rw [proceed, eval_bind, eval_via, eval_send]; rfl
/-- The run after it has taken the reply r. -/
def tookLate (a : Phase G) (r : Broadcast G) : Phase G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
def tookEarly (i : Party G) (c : Sessions.Coins G) (a : Batch G) (r : Broadcast G) (h : Bool → Party G → Vals) : Batch G :=
  let t := a.transcript.task; let n := a.transcript.past.length
  { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none, own := ⟨a.own.streams, t.receives n a.own.received h,
      if n = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0 then nth (c i) else a.own.dither⟩ }
def entered (i : Party G) (l : Shares G) (a : Batch G) (y : PrepResult G) : Phase G := let d := a.transcript.afterCommit
  ⟨i, d, update (y.out i a.own + Pi.single .pad (padOver i a.transcript.task.parties a.own.streams .online)) .key ((share l d.task i).getD 0), [], none, none⟩
def commitP (o : Oracles) (τ : Party G → Vals → Mac) (i : Party G) (l : Shares G) (m : Memory G) (a : Batch G) (y : PrepResult G) : Out G × Memory G :=
  match a.transcript.afterCommit.task with
  | .batch _ key _ => let z := sendP τ (entered i l a y) (Hop.eval o (Sessions.asked
      (some <$> openMaskedKey a.transcript.afterCommit.task i key (a.transcript.afterCommit.reply 4).word y.revealed)))
    (z.1, ⟨some a, update m.phases 0 (some z.2)⟩)
  | _ => ((.quiet, 0), m)
theorem eval_commit (a y) : Hop.eval (answers o κ τ ok) (commit i l m a y) = commitP o τ i l m a y := by
  unfold commit commitP; dsimp only
  split
  · rename_i e; simp only [e, eval_bind, eval_proceed, eval_pure, entered]
  · rename_i e; split
    · rename_i e'; exact (e _ _ _ e').elim
    · rfl
def loading (o : Oracles) (i : Party G) (d : Transcript G) (key : KeyInfo) (y : PrepResult G) : PostCommit G (Option ReadyBatch) :=
  Hop.eval o (Sessions.asked (some <$> openMaskedKey d.task i key (d.reply 4).word y.revealed))
theorem commit_batch {a : Batch G} {y S key n} (e : a.transcript.afterCommit.task = .batch S key n) : commitP o τ i l m a y =
    ((sendP τ (entered i l a y) (loading o i a.transcript.afterCommit key y)).1,
      ⟨some a, update m.phases 0 (some (sendP τ (entered i l a y) (loading o i a.transcript.afterCommit key y)).2)⟩) := by
  unfold commitP; split
  · rename_i u; cases e.symm.trans u; rfl
  · rename_i u; exact (u _ _ _ e).elim
theorem commit_idle {a : Batch G} {y} (e : ¬ Batched a.transcript.afterCommit.task) : commitP o τ i l m a y = ((.quiet, 0), m) := by
  unfold commitP; split
  · rename_i u; exact (e ⟨_, _, _, u⟩).elim
  · rfl
def onEarly (o : Oracles) (τ : Party G → Vals → Mac) (i : Party G) (l : Shares G) (m : Memory G) (a : Batch G) : PreCommit G (PrepResult G) → Out G × Memory G
  | .done y => commitP o τ i l m a y
  | p => ((sendP τ a p).1, { m with batch := some (sendP τ a p).2 })
theorem eval_before (a r h tags) : Hop.eval (answers o κ τ ok) (replyBefore i l c m a r h tags) =
    match Sessions.took a r h fun j e => ok j e (tags j) with
    | none => ((.quiet, 0), m)
    | some (.inl y) => ((y, 0), { m with batch := some { a with wait := none } })
    | some (.inr p) => onEarly o τ i l m (tookEarly i c a r h) p := by
  rw [replyBefore, eval_bind, eval_hear]
  rcases Sessions.took a r h fun j e => ok j e (tags j) with _ | y | p
  · rfl
  · rfl
  cases p with
  | done y => exact eval_commit ..
  | _ => exact (eval_map ..).trans (by rw [eval_send]; rfl)
theorem eval_after (k a r h tags) : Hop.eval (answers o κ τ ok) (replyAfter t m k a r h tags) =
    match Sessions.took a r h fun j e => ok j e (tags j) with
    | none => ((.quiet, 0), m)
    | some (.inl y) => ((y, 0), { m with phases := update m.phases k (some (tookLate a r)) })
    | some (.inr p) => let z := sendP τ (tookLate a r) (Hop.eval o (Sessions.asked p)); (z.1, { m with phases := update m.phases k (some z.2) }) := by
  rw [replyAfter, eval_bind, eval_hear]
  rcases Sessions.took a r h fun j e => ok j e (tags j) with _ | y | p
  · rfl
  · rfl
  · exact (eval_bind ..).trans (by rw [Sum.elim_inr, eval_proceed]; rfl)
def begun (κ : Party G → PairStreams × PairStreams) (t : Task G) (i : Party G) : Batch G := ⟨i, ⟨t, [{}]⟩, ⟨κ, 0, 0⟩, [], none, none⟩
def second (t : Task G) (i : Party G) : PreCommit G (PrepResult G) := match t.plan.party t i with | .send _ k => k {} 0 | p => p
theorem eval_begin : Hop.eval (answers o κ τ ok) (Sessions.begin t i l m) =
    if m.batch = none ∧ t.Ok ∧ Batched t ∧ i ∈ t.parties ∧ (share l t i).isSome then
      ((sendP τ (begun κ t i) (second t i)).1, { m with batch := some (sendP τ (begun κ t i) (second t i)).2 }) else ((.quiet, 0), m) := by
  unfold Sessions.begin
  by_cases u : m.batch = none ∧ t.Ok ∧ Batched t ∧ i ∈ t.parties ∧ (share l t i).isSome
  · rw [if_pos u, if_pos ⟨u.1, u.2.1, by obtain ⟨_, _, _, rfl⟩ := u.2.2.1; rfl, u.2.2.2⟩]
    simp only [eval_bind, eval_each, eval_call, eval_pure, eval_send, answers]; rfl
  · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.1, (by cases t <;> first | exact ⟨_, _, _, rfl⟩ | cases v.2.2.1), v.2.2.2⟩]; rfl
theorem admits_iff : Admits i l t ↔ t.Ok ∧ Batched t ∧ i ∈ t.parties ∧ (share l t i).isSome :=
  and_congr_right fun _ => and_congr_left fun _ => ⟨fun v => (by cases t <;> first | exact ⟨_, _, _, rfl⟩ | cases v), fun ⟨_, _, _, e⟩ => by subst e; rfl⟩
/-- A reply in slot k. -/
theorem eval_reply (level k r h tags) : Hop.eval (answers o κ τ ok) (Sessions.step (V := V) level i l c m k (.inr (.reply r h tags))) =
    match m.batch with
    | none => ((.quiet, 0), m)
    | some a => if r.request.1 ≠ [] then ((.quiet, 0), m) else match m.phases k with
      | some b => Hop.eval (answers o κ τ ok) (replyAfter a.transcript.task m k b r h tags)
      | none => if k = 0 then Hop.eval (answers o κ τ ok) (replyBefore i l c m a r h tags) else ((.quiet, 0), m) := by
  rcases e : m.batch with _ | a
  · cases k <;> simp only [Sessions.step, e] <;> rfl
  by_cases q : r.request.1 ≠ []
  · simp only [Sessions.step, e, if_pos q]; rfl
  rcases e' : m.phases k with _ | b
  · by_cases z : k = 0
    · simp only [Sessions.step, e, if_neg q, e', if_pos z]
    · simp only [Sessions.step, e, if_neg q, e', if_neg z]; rfl
  · simp only [Sessions.step, e, if_neg q, e']
def opened (i : Party G) (a : Phase G) (ts : List ℕ) (msg : Bytes) : Phase G :=
  ⟨i, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
def less (pool : ReadyBatch) (ts : List ℕ) : ReadyBatch := { pool with image := fun n => if n ∈ ts then none else pool.image n }
theorem eval_sign {level k} {a : Phase G} {r : Request (types G V)} {ts S key n pool} (e : a.transcript.task = .batch S key n) (e' : a.result = some (some pool)) :
    Hop.eval (answers o κ τ ok) (Sessions.sign t level i l m k a r ts) =
    if m.phases k = none ∧ r.share = holding G V level (l.map (·.2.1)) key ∧ r.signers = S ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧
        ∀ n ∈ ts, pool.image n ≠ none then
      let z := sendP τ (opened i a ts r.msg) (Hop.eval o (Sessions.asked ((fun _ => none) <$> signing a.transcript.task i pool ts r.msg)))
      (z.1, { m with phases := update (update m.phases 0 (some { a with result := some (some (less pool ts)) })) k (some z.2) })
    else ((.quiet, 0), m) := by
  unfold Sessions.sign
  split
  · rename_i u u'
    cases e.symm.trans u; cases e'.symm.trans u'
    split_ifs
    · simp only [eval_bind, eval_proceed, eval_pure]; rfl
    · rfl
  · rename_i u; exact (u _ _ _ _ e e').elim
theorem sign_idle {level k} {a : Phase G} {r : Request (types G V)} {ts} (e : ¬ ∃ S key n pool, a.transcript.task = .batch S key n ∧ a.result = some (some pool)) :
    Sessions.sign t level i l m k a r ts = idle m := by
  unfold Sessions.sign
  split
  · rename_i u u'; exact (e ⟨_, _, _, _, u, u'⟩).elim
  · rfl
/-- The shapes of a step. -/
theorem step_cases (i : Party G) (level k) (y : Command (types G V) ⊕ In G) :
    (∀ l c (m : Memory G), Sessions.step level i l c m k y = idle m) ∨
    (∃ t, k = 0 ∧ ∀ l c (m : Memory G), Sessions.step level i l c m k y = Sessions.begin t i l m) ∨
    (∃ r h tags, y = .inr (.reply r h tags)) ∨
    (∃ n, ∃ r : Request (types G V), ∃ ts, k = n + 1 ∧ ∀ l c (m : Memory G), Sessions.step level i l c m k y =
      m.batch.elim (idle m) fun a => (m.phases 0).elim (idle m) fun b => Sessions.sign a.transcript.task level i l m (n + 1) b r ts) ∨
    (∀ l c (m : Memory G), Sessions.step level i l c m k y = m.batch.elim (idle m) (Sessions.stop m)) := by
  rcases y with y | ⟨r, h, tags⟩ | _
  · rcases k with _ | k <;> rcases y with _ | _ | ⟨hd, S, msg, _ | ts⟩ | _ | (t | _)
    all_goals first
      | (refine .inl fun l c ⟨b, _⟩ => ?_; cases b <;> rfl)
      | (refine .inr (.inl ⟨t, rfl, fun l c ⟨b, _⟩ => ?_⟩); cases b <;> rfl)
      | (refine .inr (.inr (.inr (.inl ⟨k, ⟨hd, S, msg, .attempts ts⟩, ts, rfl, fun l c ⟨b, _⟩ => ?_⟩))); cases b <;> rfl)
  · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  · rcases k with _ | k
    · exact .inr (.inr (.inr (.inr fun l c ⟨b, _⟩ => by cases b <;> rfl)))
    · exact .inl fun l c ⟨b, _⟩ => by cases b <;> rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
