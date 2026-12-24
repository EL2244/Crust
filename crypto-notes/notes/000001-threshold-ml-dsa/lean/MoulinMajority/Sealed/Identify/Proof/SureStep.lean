import MoulinMajority.Sealed.Identify.Proof.SureProgram
import MoulinMajority.Sealed.Proof.CoreSteps
/-! # What a waiting process makes of the replies of a batch -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
variable {j : Party G} {a : Proc G} {armed : List (Request (types G V))}
theorem keyed' (w : World D) : Seen.Keyed w.K w.st := fun _ _ => rfl
theorem needs_eq (w : World D) (j rid old new) : needsAt w.o j (w.st j) rid old new = Core.answers (fun z => w.o (.inl z)) (streams w j rid)
    (fun k e => echoAt w.o w.K j k new e) fun k e y => decide (y = echoAt w.o w.K k j old e) := by
  funext x
  rcases x with z | ⟨_, k, _ | _⟩ | _ | _
  · rfl
  · rfl
  · rfl
  · exact Seen.wants_tag (keyed' w) ..
  · exact Seen.wants_check (keyed' w) ..
/-- The process after the reply to round 1. -/
def dealing (w : World D) (t : Task G) (j : Party G) (a : Proc G) (rid th : Dig) (s : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) : Proc G :=
  let o : PartyState G := ⟨streams w j rid, 0, 0⟩
  { a with rid := rid, first := th, th := th, memory := { batch := some ⟨j, ⟨t, [{}]⟩, o, [(s, s.body o)], some k, none⟩ } }
theorem took_first {src u nonces list rid th s k} (adm : Admits j (w.st j).1 t) (hn : nonces j = u) (hl : list j = w.o (.inr (.hash (.part 0 0 none))))
    (hr : rid = w.o (.inr (.hash (.rid t (only t.parties nonces))))) (ht : th = w.o (.inr (.hash (.view rid {} (only t.parties list)))))
    (go : (t.plan.party t j).after [({}, 0)] = .send s k) :
    took w armed j { t := t, source := src, nonce := u } (.first nonces list) = some (.deal (s.body ⟨streams w j rid, 0, 0⟩)
      ((places t j).map fun k => w.o (.inr (.bindSeed (seeds w j src th k) u j k))) ((partners t j).map fun i => w.o (.inr (.bindKey (runKey w j i rid) rid (pairOf j i)))),
      dealing w t j { t := t, source := src, nonce := u } rid th s k) := by
  have two : Core.second t j = .send s k := by
    obtain ⟨s₀, k₀, e₀⟩ := PartySteps.eq_fly_of_after _ go
    rw [Core.second, e₀]; rw [e₀] at go; exact (PartySteps.after_nil _).symm.trans go
  unfold took Proc.take
  rw [if_neg (by simp)]
  dsimp only
  rw [if_pos (by simp [Proc.depth])]
  unfold Proc.begin
  rw [eval_bind, if_neg fun v => v.elim (· hl) (· hn)]
  simp only [eval_bind, Seen.ev_hash, Seen.wants_hash, eval_pure, Seen.eval_mapM]
  rw [← hr, ← ht, Seen.eval_inner, needs_eq]
  rw [show Sessions.step (V := V) D.level j (w.st j).1 0 {} 0 (.inl (.other (.task t))) = Sessions.begin t j (w.st j).1 {} from rfl, Core.eval_begin,
    if_pos ⟨rfl, Core.admits_iff.1 adm⟩, two]
  rfl
/-- The run after a reply that it passes. -/
def grown (w : World D) (j : Party G) (a : Proc G) (b : Batch G) (r : Broadcast G) (handed : Bool → Party G → Vals) : PartyState G :=
  ⟨b.own.streams, a.t.receives b.transcript.past.length b.own.received handed,
    if b.transcript.past.length = 1 ∧ j ∈ a.t.rounders then nth fun k : Fin 64 => dithered w (seeds w j a.source a.first k) a.rid r.sid j k else b.own.dither⟩
def nexted (w : World D) (j : Party G) (a : Proc G) (b : Batch G) (r : Broadcast G) (handed : Bool → Party G → Vals) (th : Dig) (s : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (last : Bool) : Proc G :=
  let o := grown w j a b r handed
  { a with th := th, past := r :: a.past, live := !last,
           memory := { a.memory with batch := some { b with transcript := ⟨a.t, r :: b.transcript.past⟩, own := o, log := (s, s.body o) :: b.log, wait := some k } } }
/-- The inner message that it seals. -/
def inner (w : World D) (j : Party G) (a : Proc G) (y : Message G) (echo : Finset (Party G)) (th : Dig) : Inner G :=
  ({ y with seeds := fun _ => none }, fun k => (y.seeds k).map fun _ => seeds w j a.source a.first k, if j ∈ echo then fun i => echoAt w.o w.K j i th (y.entry i) else 0)
theorem took_next {b : Batch G} {s k y r handed tags sum list s' k'} {th : Dig} (live : a.live) (mem : a.memory.batch = some b) (ph : ∀ k, a.memory.phases k = none)
    (party : b.party = j) (task : b.transcript.task = a.t) (len : b.transcript.past.length = a.depth) (tries : a.t.attempts ≠ 0) (wait : b.wait = some k)
    (head : b.log.head? = some (s, y)) (sp : s.spread = false) (own : r.list j = y.entry j)
    (ok : ∀ i ∈ s.echo.erase j, i ∉ G.corrupt → tags i = echoAt w.o w.K i j a.th (r.list i))
    (hl : list j = w.o (.inr (.hash (.part handed tags sum)))) (hs : sum = if a.depth = 1 then none else some (dueAt w.o w.K .view a.th (taggers a.t a.depth) j))
    (req : r.request.1 = []) (ht : th = w.o (.inr (.hash (.view a.th r (only (taggers a.t a.depth) list))))) (next : k r r.list = .send s' k')
    {last : Bool} (hlast : last = true ↔ j ∉ a.t.signers ∧ s'.step = .commit) :
    (∃ i ∈ s.echo.erase j ∩ G.corrupt, ∃ a', took w armed j a (.reply r handed tags sum list) = some (.complaint i, a')) ∨
      took w armed j a (.reply r handed tags sum list) = some (closed w .view th (taggers a.t (a.depth + 1)) last j
        (List.ofFn (D.wire.code a.t j (r :: a.past) (inner w j a (s'.body (grown w j a b r handed)) s'.echo th))), nexted w j a b r handed th s' k' last) := by
  have dep : a.depth = a.past.length + 1 := by simp [Proc.depth, mem]
  have coins : (Core.tookEarly j (eval (wants w.o j (w.st j)) (a.coins j r.sid)) b r handed).own = grown w j a b r handed := by
    simp only [Core.tookEarly, grown, task, len, tries, ne_eq, not_false_eq_true, and_true, Proc.coins]
    split_ifs with u
    · rw [eval_bind, eval_map, eval_each, Seen.ev_seeds]; rfl
    · rfl
  have go : took w armed j a (.reply r handed tags sum list) = eval (wants w.o j (w.st j)) (do
      let y ← a.inner j D (w.st j).1 (← a.coins j r.sid) a.th th 0 (.inr (.reply r handed tags))
      let a := { a with th := th, past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent b => do
        let last := j ∉ a.t.signers ∧ commits a.memory
        let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes j D b (← want (.seeds a.source a.first)) y.1.2))
        pure (some (.sealed z, { a with live := ¬ last }))
      | .complaint j => a.drop (.complaint j)
      | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
    unfold took Proc.take
    rw [if_neg (by simp [live])]
    dsimp only
    rw [if_pos (by simp [Proc.waits, ph, mem, wait])]
    unfold Proc.reply
    by_cases hd : a.depth = 1
    · rw [if_pos hd] at hs
      simp only [eval_bind, Seen.ev_hash, Seen.wants_hash, hl, ne_eq, not_true, if_false, if_pos hd, hs, eval_pure, Option.isNone_none, req, or_self]
      rw [← ht]; rfl
    · rw [if_neg hd] at hs
      simp only [eval_bind, Seen.ev_hash, Seen.wants_hash, hl, ne_eq, not_true, if_false, if_neg hd, hs, Option.elim_some, Seen.ev_due, Seen.wants_due (keyed' w),
        decide_true, req, or_self]
      rw [← ht]; rfl
  have hz : eval (wants w.o j (w.st j)) (a.inner j D (w.st j).1 (eval (wants w.o j (w.st j)) (a.coins j r.sid)) a.th th 0 (.inr (.reply r handed tags))) =
      (((s.echo.erase j).filter fun i => decide (tags i = echoAt w.o w.K i j a.th (r.list i)) = false).min.elim
        ((.sent (s'.body (grown w j a b r handed)), (inner w j a (s'.body (grown w j a b r handed)) s'.echo th).2.2), (nexted w j a b r handed th s' k' last).memory)
        fun i => ((.complaint i, 0), { a.memory with batch := some { b with wait := none } })) := by
    rw [Seen.eval_inner, needs_eq, Core.eval_reply, mem]
    dsimp only
    rw [if_neg (by simp [req]), ph, if_pos rfl, Core.eval_before]
    simp only [Sessions.took, wait, head, sp, party, own, Bool.false_eq_true, if_false, ne_eq, not_true, and_false]
    rcases ((s.echo.erase j).filter fun i => decide (tags i = echoAt w.o w.K i j a.th (r.list i)) = false).min with _ | i
    · simp only [Option.elim, next, Core.onEarly, Core.sendP, Sessions.word, Sessions.next, Core.tagsOf, coins]
      simp only [Core.tookEarly, party, task, inner, nexted]
    · rfl
  rw [go, eval_bind, eval_bind, hz]
  rcases u : ((s.echo.erase j).filter fun i => decide (tags i = echoAt w.o w.K i j a.th (r.list i)) = false).min with _ | i
  · refine .inr ?_
    have l : (j ∉ a.t.signers ∧ commits (nexted w j a b r handed th s' k' last).memory = true) ↔ last = true := by
      rw [hlast]; simp only [commits, nexted, ph, Option.isNone_none, Bool.true_and, Option.any_some, List.head?_cons]; cases s'.step <;> simp
    have d : (nexted w j a b r handed th s' k' last).memory.batch.isSome = true := rfl
    show eval _ (want (.seeds a.source a.first) >>= _) = _
    rw [eval_bind, eval_bind, eval_pure, Seen.ev_seeds, Seen.ev_close]
    simp only [Option.elim, l, d, Proc.depth, mem, Option.isSome_some, if_true, List.length_cons, Bool.decide_eq_true, decide_not]
    refine congrArg (fun x => some (Word.sealed (wants w.o j (w.st j) (.close .view th _ x _)), _)) ?_
    exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans l)
  · have := mem_filter.1 (mem_of_min u)
    exact .inl ⟨i, mem_inter.2 ⟨this.1, by_contra fun n => by simpa [ok i this.1 n] using this.2⟩, _, rfl⟩
end MoulinMajority.Sealed.Identify.Sure
