import Refine.MoulinHelped.Proof.Engine.CheckForms
import Refine.MoulinHelped.Proof.Key.Advance
import Refine.MoulinHelped.Proof.Task.Reads
open Common MoulinHelped
/-! # How key generation is read up to the commit point -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} (X : Tables)

section steps
variable (t : MoulinHelped.Task G) (i : Party G) (r : Broadcast G)
/-- The outputs of the program, and the steps from the check on. r is the third reply. -/
def keptOf (out : Outputs Affine) : PrepResult G := ⟨out.revealed, fun i o x k => (t.plan.eval t i o (out.shared x k), match x with
  | .tieMask => if t.attempts = 0 ∧ k < 1301 then (t.plan.points t i o true k).2 else 0
  | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
    if k < n.2 then (t.plan.points t i o true (n.1 + k)).2 else 0
  | .tagTest => if t.attempts = 0 ∧ k < 112 then (t.plan.points t i o true (2629 + k)).2 else 0
  | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (t.plan.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
  | _ => 0)⟩
def locking (out : Outputs Affine) : PreCommit G (PrepResult G) := .send { echo := t.parties, step := .commit } fun _ _ => .done (keptOf t r out)
def finish (x : Outputs Affine × List OpenedRelation × ℕ) : PreCommit G (PrepResult G) := t.plan.check t i x.2.1 x.2.2 >>= fun _ => locking t r x.1
def squaresSeen : List OpenedRelation := (List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)
def afterSquares : EarlyRest G := fun r _ =>
  if (∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts) then
    t.plan.openings t i (t.plan.program (signOf r) (candidateOf t r)) (startAt t.plan) (squaresSeen t r) 4
      (fun o => if t.attempts = 0 then {} else t.plan.audit t i o r) >>= finish t i r
  else .fail
theorem engine_eq : t.plan.engine t i = .send { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 t.plan.signs fun n => t.plan.eval t i o (cell false n) ^ 2, toCoordinator := t.plan.roundingMessage t i o } } (afterSquares t i) := by
  show PartySteps.send _ _ = _
  congr 1; funext r l
  show MoulinHelped.require _ >>= _ = _
  unfold MoulinHelped.require afterSquares
  split <;> rfl
/-- The steps after the reply to round m, in which the claims c have left. -/
def showing (r3 : Broadcast G) (m : ℕ) (c : List (Relation Affine)) (k : Next') (a : Bool → ℕ) (seen : List OpenedRelation) : EarlyRest G := fun r _ =>
  t.plan.openings t i (k (resultsOf c a r)) (assign c a).2 (seen ++ (lessMasks c a).zip (shownBySum c.length r)) (m + 1) (fun _ => {}) >>= finish t i r3
end steps
/-- The sum of a table's entries for the rounds before m. -/
def before (f : List ℕ) (m : ℕ) : ℕ := (f.take (m - 4)).sum
/-- The masks and the claims that the rounds before m have used. -/
structure Cursors (m : ℕ) (seen : List OpenedRelation) (a : Bool → ℕ) : Prop where
  (plain : a false = 30984 + before plainSteps m) (kept : a true = 5665 + before keptSteps m)
  (products : (seen.map (·.1.1.length)).sum = 30984 + before productSteps m) (count : seen.length = 30984 + before allSteps m)
/-- The party keeps its points of the outputs. -/
def Keeps (role : Role) (s : keygen.KeyGen) (H : Here G) (r : Broadcast G) (out : Outputs Affine) : Prop :=
  KeptIs role s ((keptOf H.l.task r out).out H.l.party H.own) ∧ out.shared .pad = 0 ∧ out.shared .wideMask = 0
variable (role : Role) (kem : Dig) (C : engine.Engine → Here G → ℕ → CheckRest G → Prop)
/-- The state s waits in H for a reply, and the steps go on as k. -/
inductive Stage (s : keygen.KeyGen) (H : Here G) : EarlyRest G → Prop
  | greet : H.l.n = 0 → Undealt s.engine H.l.task.plan → s.program.tested.val = [] → (role = .live → GreetingIs s.greeting kem H ∧ ∀ j, H.keys j = []) →
      Stage s H fun _ _ => afterFirst H.l.task H.l.party
  | deal : H.l.n = 1 → Undealt s.engine H.l.task.plan → s.program.tested.val = [] → OwnsAt role s.engine H → Stage s H fun _ _ => H.l.task.plan.engine H.l.task H.l.party
  | square : H.l.n = 2 → s.program.tested.val = [] → EngineAt role s.engine H.l.task H.l.party H.own [] (startAt H.l.task.plan) (squareClaims H.l.task.plan) 0 [] true →
      Stage s H (afterSquares H.l.task H.l.party)
  | show (r e c k a seen) : ProgAt role (Deals role H.l.task H.l.party) (atPts H.l.task H.l.party H.own) e s.program s.opened s.tied s.gram (H.l.n + 1) c k →
      Cursors (H.l.n + 1) seen a → EngineAt role s.engine H.l.task H.l.party H.own seen a c 0 [] true → Stage s H (showing H.l.task H.l.party r (H.l.n + 1) c k a seen)
  | check (r out k) : 16 ≤ H.l.n → H.l.n ≤ 21 → C s.engine H (H.l.n - 15) k → Keeps role s H r out → Stage s H fun x l => k x l >>= fun _ => locking H.l.task r out
  | lock (r out) : H.l.n = 22 → Keeps role s H r out → Stage s H fun _ _ => .done (keptOf H.l.task r out)
/-- What stays the same up to the commit point, but for the channel. y holds the bytes of committee ρ. -/
structure Early (ρ : ℕ) (y : Bytes) (s : keygen.KeyGen) (H : Here G) : Prop where
  runs : role ≠ .replay
  laid : Laid G
  task : H.l.task = .keygen ρ
  attempts : H.l.attempts = 0
  start : H.l.start = 0
  taskIs : TaskIs s.task H.l.task H.l.parts
  committee : CommitteeIs (G := G) s.committee ρ y
  extra : H.l.n ≤ 15 → s.extra.1.val = [] ∧ s.extra.2.val = []
  weights : s.weights.val = []
  idle : role = .follower → s.masks.val = [] ∧ s.masks_q.val = []
  named : H.l.n ≠ 0 → role ≠ .follower → H.Named X
  keys : role = .live → H.l.n ≠ 0 → H.keys H.l.party = [] ∧ ∀ j ∈ partyList H.l.task, j ≠ H.l.party → (H.keys j).length = 64
  past : H.past.length = H.l.n
  rid : H.l.n ≠ 0 → H.l.sid = List.ofFn (H.reply 1).sid
  long : H.l.fast = false
/-- The session keys stand from the first reply to the end of the check. -/
def keyed (n : ℕ) : Bool := n ≠ 0 ∧ n ≠ 22
structure EarlyAt (ρ : ℕ) (y : Bytes) (s : keygen.KeyGen) (H : Here G) (k : EarlyRest G) : Prop extends Early X role ρ y s H where
  (ch : ChannelIs role (keyed H.l.n) 0 s.ch H) (stage : Stage role kem C s H k) (spread : H.spread = false)
/-- The call gave r on the channel c in H, which has taken the reply, where the steps go on as f. -/
def EarlyGoes (ρ : ℕ) (y : Bytes) (c : channel.Channel) (H : Here G) (f : PreCommit G (PrepResult G))
    (r : core.result.Result Message Abort × keygen.KeyGen) : Prop :=
  r.2.ch.fields = c.fields ∧ r.2.ch.round = c.round ∧ match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ (H.l.n = 22 → Spare r.2)
  | .send S k => ∃ m, r.1 = .Ok m ∧ (S.step = if H.l.n = 22 then .commit else .other) ∧ MessageIs X role (H.sent' S) (S.body H.own) m ∧
      Staged X role (H.sent' S) ∧ EarlyAt X role kem C ρ y r.2 (H.sent' S) k
  | _ => False

variable {X role kem C} {ρ : ℕ} {y : Bytes} {s s' : keygen.KeyGen} {H : Here G} {k : EarlyRest G}
theorem plan_make (ρ : ℕ) : let P := (Task.keygen ρ : MoulinHelped.Task G).plan
    P.signs = 30984 ∧ P.masks = 6151 ∧ P.kept = 13171 ∧ P.keptModQ = 2741 ∧ P.products = 44305 ∧ P.firstKeptMask = 5665 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem k1_make (ρ : ℕ) : (Task.keygen ρ : MoulinHelped.Task G).plan.k1 = 256 ∧ (Task.keygen ρ : MoulinHelped.Task G).plan.k2 = 174 := by
  have : (Task.keygen ρ : MoulinHelped.Task G).plan.k1 = 256 := by rw [Plan.k1, (plan_make ρ).2.2.2.2.1]; decide +kernel
  exact ⟨this, by rw [Plan.k2, this, (plan_make ρ).2.2.2.2.1]; decide⟩
theorem count_make (ρ : ℕ) : let t : MoulinHelped.Task G := .keygen ρ
    t.plan.count t false = (44047, 16) ∧ t.plan.count t true = (13179, 2757) := by
  refine ⟨?_, rfl⟩
  show (30984 + 6151 + 32 + 16 * (Task.keygen ρ : MoulinHelped.Task G).plan.k1 + 16 * (Task.keygen ρ : MoulinHelped.Task G).plan.k2, 16) = _
  rw [(k1_make ρ).1, (k1_make ρ).2]
theorem small_make (ρ : ℕ) : Plan.Small (Task.keygen ρ : MoulinHelped.Task G).plan (Task.keygen ρ : MoulinHelped.Task G) :=
  ⟨⟨rfl, rfl⟩, by rw [(plan_make ρ).1]; omega, by rw [(plan_make ρ).2.2.2.2.1]; omega, fun _ _ _ h => (nomatch h),
    by rw [(count_make ρ).1, (count_make ρ).2]; decide⟩
/-- The parts of the code's state that Early reads. -/
theorem Early.code (h : Early X role ρ y s H) (e1 : s'.task = s.task) (e2 : s'.committee = s.committee) (e3 : s'.extra = s.extra)
    (e4 : s'.weights = s.weights) (e5 : role = .follower → s'.masks.val = [] ∧ s'.masks_q.val = []) : Early X role ρ y s' H :=
  ⟨h.runs, h.laid, h.task, h.attempts, h.start, e1 ▸ h.taskIs, e2 ▸ h.committee, e3 ▸ h.extra, e4 ▸ h.weights, e5, h.named, h.keys, h.past, h.rid, h.long⟩
theorem Early.sent (h : Early X role ρ y s H) (S : Outgoing G (PartyState G)) : Early X role ρ y s (H.sent' S) :=
  ⟨h.runs, h.laid, h.task, h.attempts, h.start, h.taskIs, h.committee, h.extra, h.weights, h.idle,
    fun a b => (h.named a b).congr rfl rfl rfl rfl rfl rfl, h.keys, h.past, h.rid, h.long⟩
section after
variable (o : Host) (x : Cut G) (common : Bytes)
theorem after_link : let H' := H.afterAt X o x common
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n + 1 ∧ H'.l.attempts = H.l.attempts ∧ H'.l.start = H.l.start ∧ H'.l.parts = H.l.parts ∧
    H'.l.sid = H.ridAt X x ∧ H'.past = (H.landingAt X x common).r :: H.past := by
  have T := took_afterAt X H o x common
  refine ⟨T.t, T.party, T.n, ?_, ?_, ?_, ?_, T.past⟩ <;> rw [T.link] <;> rfl
theorem after_own (hk : H.l.task.slots = 0) (hn : 2 ≤ H.l.n) : (H.afterAt X o x common).own = H.own := by
  have T := took_afterAt X H o x common
  unfold Here.own
  rw [(T.kept (by omega)).1, T.dith (by omega), T.handed, Task.receives, if_pos hk, if_neg (by omega)]
theorem rid_first (hn : H.l.n = 0) : H.ridAt X x = List.ofFn (H.landingAt X x common).r.sid := by
  have e : (H.landingAt X x common).r.sid = fun n => (H.ridAt X x).getD n.val 0 := rfl
  rw [e, Here.ridAt, if_pos hn, hashed]
  exact congrArg List.ofFn (funext fun n => by rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn])
/-- Early holds after a later reply. -/
theorem Early.after (h : Early X role ρ y s H) (hn : H.l.n ≠ 0) : Early X role ρ y s (H.afterAt X o x common) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := after_link (X := X) (H := H) o x common
  have T := took_afterAt X H o x common
  refine ⟨h.runs, h.laid, e1 ▸ h.task, e4 ▸ h.attempts, e5 ▸ h.start, e1 ▸ e6 ▸ h.taskIs, h.committee, fun a => h.extra (by omega), h.weights, h.idle,
    fun _ b => (h.named hn b).afterAt hn o, fun a _ => by rw [(T.kept hn).2.1, e1, e2]; exact h.keys a hn, by rw [e8, e3, List.length_cons, h.past], fun _ => ?_,
    by rw [T.link]; exact h.long⟩
  rw [e7, Here.ridAt, if_neg hn, h.rid hn, Here.reply, Here.reply, e8, List.reverse_cons,
    List.getD_append _ _ _ _ (by rw [List.length_reverse, h.past]; omega)]
end after
theorem Early.fields (h : Early X role ρ y s H) : H.l.fields = (Task.keygen ρ : MoulinHelped.Task G).rounds.getD H.l.n [] := by
  rw [Link.fields, if_pos h.attempts, h.task]
theorem Early.goes (h : Early X role ρ y s H) : ¬ (if H.l.fast then decide (H.l.n = H.l.start + 3) else
    if H.l.task.receivers = ∅ then decide (H.l.n = 19 ∧ H.l.task.attempts ≠ 0) else decide (H.l.party ∈ H.l.task.parties)) = true := by
  rw [h.long, h.task]; simp [Task.receivers, Task.attempts]
theorem Early.keyed' (h : Early X role ρ y s H) (hn : H.l.n ≠ 0) (hr : role = .live) : H.Keyed := fun j hj hi e => by
  have := (h.keys hr hn).2 j hj hi; rw [e] at this; cases this
theorem EarlyAt.with (h : EarlyAt X role kem C ρ y s H k) {c} (hc : ChannelIs role (keyed H.l.n) 0 c H) (m) :
    EarlyAt X role kem C ρ y { s with ch := c, more := m } H k := by
  refine ⟨h.toEarly.code rfl rfl rfl rfl h.idle, hc, ?_, h.spread⟩
  cases h.stage with
  | greet a b c d => exact .greet a b c d
  | deal a b c d => exact .deal a b c d
  | square a b c => exact .square a b c
  | «show» r e c k a seen p q u => exact .show r e c k a seen p q u
  | check r out k a b c d => exact .check r out k a b c ⟨d.1.congr, d.2⟩
  | lock r out a d => exact .lock r out a ⟨d.1.congr, d.2⟩
theorem EarlyAt.sent (h : EarlyAt X role kem C ρ y s H k) (fs ls) : EarlyAt X role kem C ρ y { s with ch := { s.ch with fields := fs, listed := ls } } H k :=
  h.with (h.ch.fields fs ls) s.more
end Refine.Helped.Key
