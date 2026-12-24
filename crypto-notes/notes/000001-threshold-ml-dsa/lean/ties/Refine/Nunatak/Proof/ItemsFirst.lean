import Refine.Nunatak.Proof.Out
/-! # The items of E₁, on any host that answers as the model -/
noncomputable section
namespace Refine.Nunatak
open Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

theorem model_release (c : Corruption) (K : Keys) {st : MState} {j : ℕ} {r : Protocol.AttemptRec etaMac}
    {n : Protocol.NonceRec} {msg ch hi} (named : Option Msg4) (m : Msg4) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 1)
    (h₁ : r.message 0 = some msg) (h₂ : r.challenge 0 = some ch) (h₃ : r.topHeard = some hi) (h₄ : n.live 0 = some j)
    (h₅ : n.spent 0 = true) (got : received (c.At n.roles 2) named r.sent4 = some (some m))
    (range : InRange hi m.1 ∧ MaskRange m.2.2.2.2) : model c K (.inr (.step5 j named)) st =
    let v := (K.at r n).v ch.2.2
    let sum := v 0 + (m.2.1, joinBits hi m.1) + v 2
    let σ := assemble K.a.2 K.t n.g ch sum (fun J => dither (n.X J)) r.P m.2.2.2.1 m.2.2.2.2
    pure (if m.2.2.1 = expectedTag r ch.2.2 1 (m.2.1, joinBits hi m.1) then
      if Passes K.t ch.2.2 (ch.1, sum.2, sum.1) ∧ Exact8 n.g sum.1 (ditherSum (update (fun J => dither (n.X J)) 1 m.2.2.2.1)) ∧
        Whole ch.2.2 ∧ LeadsBack K.a.2 K.t ch σ ∧ Accepts K.a K.t msg σ
      then (some (some σ), st.put j r (n.serve 0 none) []) else (some none, st.abort c n.roles 0)
    else (none, st.abort c n.roles 0)) := by
  obtain ⟨lo, psi, τ, u, mask⟩ := m
  simp only [model, Protocol.parties, f, got, h₁, h₂, h₃]; rw [if_pos ⟨h, h₄, h₅⟩]
  by_cases e : τ = expectedTag r ch.2.2 1 (psi, joinBits hi lo)
  · rw [if_pos ⟨range.1, range.2, e⟩, if_pos e]
    split
    · rename_i o
      rw [accepts_eq]
      show (if _ then _ else _) = _
      split
      · rename_i o'; rw [if_pos ⟨o.1, o.2, o'.2.1, o'.1, o'.2.2⟩]
      · rename_i o'; rw [if_neg fun x => o' ⟨x.2.2.2.1, x.2.2.1, x.2.2.2.2⟩]
    · rename_i o; rw [if_neg fun x => o ⟨x.1, x.2.1⟩]
  · rw [if_neg fun x => e x.2.2, if_neg e]
theorem read4_range {hi x m} (h : read4 hi x = some m) : InRange hi m.1 ∧ MaskRange m.2.2.2.2 := by
  unfold read4 at h
  split at h
  · rename_i o
    cases a : residuesAt 23 (5 * 256) x 1345 <;> cases b : residuesAt 24 9 x 5025 <;> simp [a, b] at h
    subst h
    refine ⟨fun k => ?_, fun i => ?_⟩
    · have : bitsAt 7 x 1 k < 128 := bitsAt_lt 7 x 1 k
      simpa [Nat.mod_eq_of_lt this] using o.1 k
    · have := o.2 i i.isLt
      constructor <;> simp only <;> omega
  · cases h

section Out
variable (mac : Mac) (c c' : Corruption) (K : Keys) (p : Party) (r : Protocol.AttemptRec etaMac) (k : Protocol.NonceRec)
  (N : Notes) (st : MState)
/-- Step 1 on attempt t. -/
def startOut (msg : Bytes) (t : ℕ) : Outcome Bytes :=
  let id := (N.party p).id t
  let j := N.names.attempt id
  let log := header id.1 id.2 msg
  let m : Msg1 etaMac := (r.eta 0, (r.tag 0).2.2)
  let x := step1 (K.at r k) (N.linkAt mac p t) log
  ((.ok (0 :: (id.1 ++ le 4 id.2 ++ le 4 x.length ++ x)), (N.seal id.1 "1" (log ++ body1 m)).upd p fun n =>
      Note.onSteps { n.use t with made := min (n.made + 1) (2 ^ 64 - 1) } (· ++ [.started t (log ++ x)])),
    st.put j { r with message := update r.message 0 (some msg), sent1 := some m } (k.serve 0 (some j))
      (if c'.At k.roles 2 then [(msg, none)] else []))
/-- Step 3 on attempt t at position pos. -/
def openOut (pos t : ℕ) (log msg x : Bytes) : Outcome (Bytes × Bool) :=
  let id := (N.party p).id t
  let j := N.names.attempt id
  let N₁ := N.flag c p t "2" (log ++ x.take 3872)
  match step3 (K.at r k) (N.linkAt mac p t) log msg x with
  | .error e => ((.error e, (if x.length = 3904 ∧ (N.linkAt mac p t).Sealed "2" log x then N₁ else N).upd p (·.drop t)),
      if e = .Tag then st.endSession p else st)
  | .ok (none, y) => ((.ok (item 2 pos y, false), (N₁.seal id.1 "close" (log ++ x)).upd p (·.free t)),
      st.put j { r with closed := true } (k.serve 0 none) [])
  | .ok (some (ch, hi), y) =>
    let out : Msg3 := ((K.at r k).v ch.2.2 0, proverTag r ch.2.2 0)
    ((.ok (item 1 pos y, true), (N₁.seal id.1 "3" (log ++ x ++ body3 out)).upd p fun n =>
        (n.drop t).onSteps (·.set pos (.opened t (log ++ x ++ y) hi))),
      st.put j { r with challenge := update r.challenge 0 (some ch), topHeard := some hi, sent3 := some out } (k.spend 0)
        (if c'.role k.roles = 2 then entry c' K k r msg else []))
/-- A release or a reject, by its length and first byte. -/
def Shaped4 (x : Bytes) : Prop := x.length = 7004 ∧ x.head? = some 1 ∨ x.length = 33 ∧ x.head? = some 0
/-- Step 5 on attempt t. -/
def finishOut (t : ℕ) (log msg : Bytes) (ch : Challenge) (hi : Vec 6 (Fin (2 ^ 16))) (x : Bytes) : Outcome (Option Bytes) :=
  let N₁ := N.flag c p t "4" (log ++ x.take (x.length - 32))
  match step5 (K.at r k) (N.linkAt mac p t) log msg ch hi x with
  | .error e => ((.error e, (if Shaped4 x ∧ (N.linkAt mac p t).Sealed "4" log x then N₁ else N).upd p (·.drop t)),
      if e = .Tag ∨ e = .Verify then st.endSession p else st)
  | .ok o => ((.ok o, N₁), st.put (N.names.attempt ((N.party p).id t)) r (k.serve 0 none) [])
/-- A skip of attempt t. -/
def skippedOut (t : ℕ) (log x : Bytes) : Outcome Unit :=
  match notice (N.linkAt mac p t) "skip" log x with
  | .error e => ((.error e, N.upd p (·.drop t)), st)
  | .ok _ => ((.ok (), N.flag c p t "skip" log), st.put (N.names.attempt ((N.party p).id t)) r (k.serve 0 none) [])
end Out

variable {mac : Mac} {c c' : Corruption} {K : Keys} {p : Party} {r : Protocol.AttemptRec etaMac} {k : Protocol.NonceRec}
  {N : Notes} {st : MState} {h : Host} {t pos : ℕ} {log msg x : Bytes}
/-- The host answers the steps of signer i on attempt t as the model does under c', in which that signer is honest. -/
structure Answers (h : Host) (c' : Corruption) (K : Keys) (p : Party) (N : Notes) (st : MState) (t : ℕ)
    (r : Protocol.AttemptRec etaMac) (k : Protocol.NonceRec) (i : Signer) : Prop where
  find : st.find (N.names.attempt ((N.party p).id t)) = some (r, k)
  own : k.roles (roleOf i) = p
  honest : ¬ c'.At k.roles (roleOf i)
  model : ∀ a, stepOf a = some (N.names.attempt ((N.party p).id t), i) → h (.inr a) st = model c' K (.inr a) st
theorem Answers.alone {i} (f : st.find (N.names.attempt ((N.party p).id t)) = some (r, k)) (own : k.roles (roleOf i) = p) :
    Answers (alone K) (peer k i) K p N st t r k i :=
  ⟨f, own, by rw [peer_at]; fin_cases i <;> decide, fun _ e => alone_step K e f⟩
theorem received_peer {α : Type} (i : Signer) (a : α) (s : Option α) :
    received ((peer k i).At k.roles (roleOf i.rev)) a s = some a := if_pos ((peer_at i _).2 rfl)

theorem startOne_eq (A : Answers h c' K p N st t r k 0) (h₁ : r.message 0 = none) (h₂ : k.spent 0 = false)
    (h₃ : k.live 0 = none) : sem h (startOne mac p msg t) N st = pure (startOut mac c' K p r k N st msg t) := by
  unfold startOne
  have id' : ∀ n : Note, Note.id { n.use t with made := min ((n.use t).made + 1) (2 ^ 64 - 1) } t = n.id t := fun n => use_id n t t
  rw [sem_bind_ok _ _ _ (sem_use ..), sem_bind_ok _ _ _ (sem_change' ..), sem_bind_ok _ _ _ (sem_me ..), upd_upd, upd_party]
  simp only [Function.comp, id']
  refine Eq.trans (sem_index_ask (N := N) (fun j => .step1 j msg) ?_
    ((A.model _ rfl).trans (model_step1 c' K msg A.find A.honest h₁ h₂ h₃)) _) ?_
  · exact ⟨rfl, by rw [upd_party]; exact id' _⟩
  simp only [pure_bind, sem_bind, sem_send, sem_inSession, sem_pure, upd_party, Function.comp_apply, id', Notes.linkAt, upd_link]
  simp only [startOut, step1, Notes.upd, Notes.seal, update_idem, update_self, Notes.linkAt, Note.onSteps, use_made,
    Function.comp_apply]
theorem openItem_spent (s : (N.party p).spent t = true) :
    sem h (openItem mac c p pos t log x) N st = pure ((.error .Used, N.upd p (·.drop t)), st) := by
  unfold openItem
  simp only [sem_bind, sem_me, pure_bind, s, if_true, sem_fail]
theorem openItem_eq (A : Answers h c' K p N st t r k 0) (h₁ : r.message 0 = some msg)
    (h₂ : k.live 0 = some (N.names.attempt ((N.party p).id t))) (h₃ : k.spent 0 = false)
    (unspent : (N.party p).spent t = false) (got : x.length = 3904 → (N.linkAt mac p t).Sealed "2" log x →
      received (c'.At k.roles 2) (read2 x) r.sent2 = some (read2 x)) :
    sem h (openItem mac c p pos t log x) N st = pure (openOut mac c c' K p r k N st pos t log msg x) := by
  unfold openItem openOut step3
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  simp only [unspent, Bool.false_eq_true, if_false]
  rw [sem_bind, sem_receive']
  by_cases l : x.length = 3904
  swap; · simp [l]
  by_cases s : (N.linkAt mac p t).Sealed "2" log x
  swap; · simp [l, s]
  simp only [l, s, ne_eq, not_true, if_false, pure_bind, and_self, if_true, Nat.reduceSub]
  by_cases d : EarlyRule.specified.drops (read2 x).2.2
  · simp only [d, if_true, sem_bind, sem_fail, pure_bind, reduceCtorEq, if_false]
  simp only [d, if_false, pure_bind]
  refine (sem_index_ask (N := N) (fun j => .step3 j (read2 x)) ⟨by simp, by simp⟩
    ((A.model _ rfl).trans (model_step3 c' K msg _ _ A.find A.honest h₁ h₂ h₃ (got l s) d)) _).trans ?_
  by_cases e : (read2 x).2.1 = etaMac.tag (r.key 1).2.2 (read2 x).1
  swap; · simp only [e, if_false, pure_bind, sem_fail, not_false_eq_true, if_true, abort_eq A.honest A.own]
  simp only [e, if_true, not_true, if_false]
  generalize challengeAt (muOf K.a K.t msg) (r.maskedW1 - r.eta 0 - (read2 x).1) = ch
  by_cases o : EarlyRule.specified.opens K.t ch.2.2 ch.1 (((K.at r k).v ch.2.2 0).2 + ((K.at r k).v ch.2.2 2).2) (read2 x).2.2
  · simp only [o, if_true, pure_bind, sem_bind, sem_dropNonce, sem_send, sem_inSession, sem_pure]
    simp only [Notes.linkAt, upd_party, upd_link, flag_party, flag_link, Note.drop, mark_id]
    simp only [Notes.upd, Notes.seal, update_idem, update_self]; rfl
  · simp only [o, if_false, pure_bind, sem_bind, sem_mark, sem_tagOf, sem_pure]
    simp only [Notes.linkAt, upd_party, upd_link, flag_party, flag_link, mark_id]
    rfl
theorem finishItem_eq {ch hi} (A : Answers h c' K p N st t r k 0) (h₁ : r.message 0 = some msg) (h₂ : r.challenge 0 = some ch)
    (h₃ : r.topHeard = some hi) (h₄ : k.live 0 = some (N.names.attempt ((N.party p).id t))) (h₅ : k.spent 0 = true)
    (reject : x.length = 33 → x.head? = some 0 → (N.linkAt mac p t).Sealed "4" log x →
      received (c'.At k.roles 2) none r.sent4 = some none)
    (release : ∀ m, x.length = 7004 → x.head? = some 1 → (N.linkAt mac p t).Sealed "4" log x → read4 hi x = some m →
      received (c'.At k.roles 2) (some m) r.sent4 = some (some m)) :
    sem h (finishItem mac c p t log hi x) N st = pure (finishOut mac c K p r k N st t log msg ch hi x) := by
  unfold finishItem finishOut step5 Shaped4
  by_cases a : x.length = 33 ∧ x.head? = some 0
  · rw [if_pos a, sem_bind, sem_receive']
    by_cases s : (N.linkAt mac p t).Sealed "4" log x
    swap; · simp [a.1, a.2, s]
    simp only [a.1, a.2, s, ne_eq, not_true, if_false, pure_bind, and_self, or_true, if_true]
    exact sem_index_ask (N := N) (fun j => .step5 j none) ⟨by simp, by simp⟩
      ((A.model _ rfl).trans (model_reject c' K none A.find A.honest h₁ h₂ h₃ h₄ h₅ (reject a.1 a.2 s))) _
  rw [if_neg a]
  by_cases b : x.head? = some 1
  swap; · simp [a, b]
  rw [if_neg (not_not.2 b), sem_bind, sem_receive']
  by_cases l : x.length = 7004
  swap; · simp [a, l]
  by_cases s : (N.linkAt mac p t).Sealed "4" log x
  swap; · simp [l, b, s]
  simp only [l, b, s, ne_eq, not_true, if_false, pure_bind, and_self, true_or, if_true, Nat.reduceEqDiff, Nat.reduceSub]
  cases o : read4 hi x with
  | none => simp
  | some m =>
    refine (sem_index_ask (N := N) (fun j => .step5 j (some m)) ⟨by simp, by simp⟩ ((A.model _ rfl).trans
      (model_release c' K _ m A.find A.honest h₁ h₂ h₃ h₄ h₅ (release m l b s o) (read4_range o))) _).trans ?_
    obtain ⟨lo, psi, τ, u, mask⟩ := m
    by_cases e : τ = expectedTag r ch.2.2 1 (psi, joinBits hi lo)
    swap; · simp only [e, if_false, pure_bind, sem_fail, not_false_eq_true, if_true, abort_eq A.honest A.own, true_or]
    simp only [e, if_true, not_true, if_false]
    generalize (K.at r k).v ch.2.2 0 + (psi, joinBits hi lo) + (K.at r k).v ch.2.2 2 = sum
    generalize assemble K.a.2 K.t k.g ch sum (fun J => dither (k.X J)) r.P u mask = σ
    by_cases w : Passes K.t ch.2.2 (ch.1, sum.2, sum.1) ∧ Exact8 k.g sum.1 (ditherSum (update (fun J => dither (k.X J)) 1 u)) ∧
      Whole ch.2.2 ∧ LeadsBack K.a.2 K.t ch σ ∧ Accepts K.a K.t msg σ
    · rw [if_pos w, if_pos ⟨w.1, w.2.1, w.2.2.1, fun j => congrFun w.2.2.2.1 j, w.2.2.2.2⟩]; rfl
    · rw [if_neg w, if_neg fun y => w ⟨y.1, y.2.1, y.2.2.1, funext y.2.2.2.1, y.2.2.2.2⟩]
      simp only [sem_fail, abort_eq A.honest A.own, or_true, if_true]
theorem skipped_eq {ch hi} (A : Answers h c' K p N st t r k 0) (h₁ : r.message 0 = some msg) (h₂ : r.challenge 0 = some ch)
    (h₃ : r.topHeard = some hi) (h₄ : k.live 0 = some (N.names.attempt ((N.party p).id t))) (h₅ : k.spent 0 = true)
    (got : x = (N.linkAt mac p t).tag "skip" log → received (c'.At k.roles 2) none r.sent4 = some none) :
    sem h (do receive mac c p t "skip" 32 log x; let _ ← ask (.step5 (← index p t) none)) N st =
      pure (skippedOut mac c p r k N st t log x) := by
  unfold skippedOut notice
  rw [sem_bind, sem_receive]
  by_cases l : x.length = 32
  swap; · simp [l]
  by_cases s : x = (N.linkAt mac p t).tag "skip" log
  swap; · simp [l, s]
  simp only [l, ne_eq, not_true, if_false, Nat.sub_self, List.drop_zero, List.take_zero, List.append_nil, ← s, pure_bind]
  exact sem_index_ask (N := N) (fun j => .step5 j none) ⟨by simp, by simp⟩
    ((A.model _ rfl).trans (model_reject c' K none A.find A.honest h₁ h₂ h₃ h₄ h₅ (got s))) _

/-! ## An item of E₂'s reply, by the step that it takes -/

variable {i : Item}
theorem signingItem_none (e : (N.party p).steps[i.pos]? = none) :
    sem h (signingItem mac c p i) N st = pure ((.error .Order, N), st) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e]; rfl
theorem signingItem_open {o} (e : (N.party p).steps[i.pos]? = some (.started t log)) (kind : i.kind = 3)
    (E : sem h (openItem mac c p i.pos t log i.body) (N.taken p i.pos) st = pure o) :
    sem h (signingItem mac c p i) N st = pure (Outcome.after (fun y => .ok ([y.1], y.2, none)) o) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e, kind]
  exact sem_after E fun _ _ _ => rfl
theorem signingItem_release {hi o} (e : (N.party p).steps[i.pos]? = some (.opened t log hi)) (kind : i.kind = 4)
    (E : sem h (finishItem mac c p t log hi i.body) (N.taken p i.pos) st = pure o) :
    sem h (signingItem mac c p i) N st =
      pure (Outcome.after (fun y => y.elim (.error .Malformed) fun σ => .ok ([], false, some σ)) o) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e, kind]
  exact sem_after E fun a _ _ => by cases a <;> rfl
theorem signingItem_reject {hi o} (e : (N.party p).steps[i.pos]? = some (.opened t log hi)) (kind : i.kind = 5)
    (E : sem h (finishItem mac c p t log hi i.body) (N.taken p i.pos) st = pure o) :
    sem h (signingItem mac c p i) N st =
      pure (Outcome.after (fun y => y.elim (.ok ([], false, none)) fun _ => .error .Malformed) o) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e, kind]
  exact sem_after E fun a _ _ => by cases a <;> rfl
theorem signingItem_skip {hi o} (e : (N.party p).steps[i.pos]? = some (.opened t log hi)) (kind : i.kind = 6)
    (E : sem h (do receive mac c p t "skip" 32 log i.body; let _ ← ask (.step5 (← index p t) none)) (N.taken p i.pos) st =
      pure o) : sem h (signingItem mac c p i) N st = pure (Outcome.after (fun _ => .ok ([], false, none)) o) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e, kind]
  refine Eq.trans ?_ (sem_after E (g := fun _ => pure ([], false, none)) fun _ _ _ => rfl)
  simp only [bind_assoc, pure_bind]
/-- The kind of the item fits the step. -/
def Fitting (kind : ℕ) : Stage → Prop
  | .started .. => kind = 3
  | .opened .. => kind = 4 ∨ kind = 5 ∨ kind = 6
  | _ => False
theorem signingItem_wrong {u} (e : (N.party p).steps[i.pos]? = some u) (kind : ¬ Fitting i.kind u) :
    sem h (signingItem mac c p i) N st = pure ((.error .Order, (N.taken p i.pos).upd p (·.dropStage u)), st) := by
  unfold signingItem; rw [sem_bind, sem_takeStep, e]
  simp only [pure_bind]
  split
  · rename_i a; exact (kind a).elim
  · rename_i a; exact (kind (.inl a)).elim
  · rename_i a; exact (kind (.inr (.inl a))).elim
  · rename_i a; exact (kind (.inr (.inr a))).elim
  · rw [sem_bind, sem_dropStage]; rfl

/-! ## The outcomes keep the notes sound -/

variable {z : Session} {m : NonceNote}
theorem startOut_fine (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (l : t < (N.party p).attempts.length) (unused : (N.party p).attempts[t]!.used = false)
    (roles : (N.party p).roles t = some z.roles) (P : Placed p (N.party p) N.names st t m r k 0) (h₂ : k.spent 0 = false)
    (h₃ : k.live 0 = none) : Fine p (startOut mac c' K p r k N st z.msg t) := by
  simp only [Fine, startOut, upd_party, upd_names, seal_party, seal_names]
  generalize header _ _ _ ++ step1 _ _ _ = log
  apply S.push hz l unused roles P (rest := z.steps) (u' := .started t log) (z' := { z with steps := z.steps ++ [.started t log] })
    (sub := .refl _) (kept := fun w hw t' ht' => ⟨hw, S.idle hz P h₃ hw ht'⟩)
    (old := fun w hw _ _ _ => hw) (same := ⟨rfl, rfl, rfl⟩)
  case free => exact h₂
  case hz' => simp only [Note.onSteps, Note.inSession, use_session, hz, Option.map_some]
  case new => exact ⟨rfl, ⟨P.roles.2.2.2, by simp, by simp [NonceRec.serve], h₂⟩, by simp [NonceRec.serve]⟩
  all_goals rfl
theorem taken_ends {u : Stage} (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some u) {N' : Notes} (a : N'.party p = (N.taken p pos).party p) (b : N'.names = N.names) :
    Ends p ((N'.upd p (·.dropStage u)).party p) (N'.upd p (·.dropStage u)).names st ∧
      Ranged ((N'.upd p (·.dropStage u)).party p) := by
  have s : (((N.party p).onSteps (·.set pos .done)).dropStage u).steps = z.steps.set pos .done := by
    cases u <;> simp [Note.dropStage, Stage.attempt, Note.steps, Note.onSteps, Note.inSession, Note.drop, Note.mark, hz]
  simp only [upd_party, upd_names, a, b]
  exact ⟨S.taken hz hu (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl) s,
    S.ranged.taken hz (by cases u <;> rfl) s⟩
/-- The refusal of a spent nonce, from the notes in which the step is taken. -/
theorem spent_fine {α : Type} {u : Stage} (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some u) (ht : u.attempt = some t) (e : Abort) :
    Fine p (((.error e, (N.taken p pos).upd p (·.drop t)), st) : Outcome α) := by
  have := taken_ends S hz hu (N' := N.taken p pos) rfl rfl
  simp only [Note.dropStage, ht, Option.elim] at this
  exact this
theorem openOut_fine (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some (.started t log)) (P : Placed p (N.party p) N.names st t m r k 0) :
    Fine p (openOut mac c c' K p r k (N.taken p pos) st pos t log z.msg x) := by
  obtain ⟨F, live⟩ := S.flight hz (List.mem_of_getElem? hu) rfl P
  unfold openOut
  split
  · have := taken_ends S hz hu (N' := if x.length = 3904 ∧ ((N.taken p pos).linkAt mac p t).Sealed "2" log x then
      (N.taken p pos).flag c p t "2" (log ++ x.take 3872) else N.taken p pos) (by split <;> simp) (by split <;> simp)
    refine ⟨?_, this.2⟩
    show Ends _ _ _ (if _ then _ else _)
    by_cases e' : ‹Abort› = .Tag
    · rw [if_pos e']; exact this.1.endSession
    · rw [if_neg e']; exact this.1
  · simp only [Fine, upd_party, upd_names, seal_party, seal_names, flag_party, flag_names]
    apply S.replace hz hu rfl P (f := ({ · with busy := false })) (u' := .done) (z' := { z with steps := z.steps.set pos .done })
      (hf := ⟨rfl, rfl⟩) (same := ⟨rfl, rfl, rfl⟩)
    case marks => exact fun _ => ⟨F.2.2.2, fun _ => by simp [NonceRec.serve]⟩
    case hz' => simp only [Note.free, mark_session, Note.onSteps, Note.inSession, hz, Option.map_some]
    case new => exact .inl ⟨rfl, by simp [NonceRec.serve]⟩
    all_goals rfl
  · rename_i ch hi y _
    simp only [Fine, upd_party, upd_names, seal_party, seal_names, flag_party, flag_names]
    apply S.replace hz hu rfl P (f := NonceNote.dropped) (u' := .opened t (log ++ x ++ y) hi)
      (z' := { z with steps := z.steps.set pos (.opened t (log ++ x ++ y) hi) }) (hf := ⟨rfl, rfl⟩) (same := ⟨rfl, rfl, rfl⟩)
    case marks => exact fun e => by cases e
    case hz' => simp only [Note.drop, mark_session, Note.onSteps, Note.inSession, hz, Option.map_some, List.set_set]
    case new => exact .inr ⟨rfl, ⟨F.1, F.2.1, by simp, rfl, live, by simp [NonceRec.spend]⟩, live⟩
    all_goals rfl
theorem done_sound {hi} (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some (.opened t log hi)) (P : Placed p (N.party p) N.names st t m r k 0) :
    Sound p ((N.party p).onSteps (·.set pos .done)) N.names
      (st.put (N.names.attempt ((N.party p).id t)) r (k.serve 0 none) []) := by
  obtain ⟨F, -⟩ := S.flight hz (List.mem_of_getElem? hu) rfl P
  apply S.replace hz hu rfl P (f := id) (u' := .done) (z' := { z with steps := z.steps.set pos .done }) (hf := ⟨rfl, rfl⟩)
    (same := ⟨rfl, rfl, rfl⟩)
  case nonces => exact (List.modify_id _ _).symm
  case marks => exact fun e => by have := (P.spent e).1; rw [F.2.2.2.2.2] at this; cases this
  case hz' => simp only [Note.onSteps, Note.inSession, hz, Option.map_some]
  case new => exact .inl ⟨rfl, by simp [NonceRec.serve]⟩
  all_goals rfl
theorem finishOut_fine {ch hi} (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some (.opened t log hi)) (P : Placed p (N.party p) N.names st t m r k 0) :
    Fine p (finishOut mac c K p r k (N.taken p pos) st t log msg ch hi x) := by
  unfold finishOut
  split
  · have := taken_ends S hz hu (N' := if Shaped4 x ∧ ((N.taken p pos).linkAt mac p t).Sealed "4" log x then
      (N.taken p pos).flag c p t "4" (log ++ x.take (x.length - 32)) else N.taken p pos) (by split <;> simp) (by split <;> simp)
    refine ⟨?_, this.2⟩
    show Ends _ _ _ (if _ then _ else _)
    by_cases e' : ‹Abort› = .Tag ∨ ‹Abort› = .Verify
    · rw [if_pos e']; exact this.1.endSession
    · rw [if_neg e']; exact this.1
  · simp only [Fine, flag_party, flag_names, upd_party, upd_names]
    exact done_sound S hz hu P
theorem skippedOut_fine {hi} (S : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (hu : z.steps[pos]? = some (.opened t log hi)) (P : Placed p (N.party p) N.names st t m r k 0) :
    Fine p (skippedOut mac c p r k (N.taken p pos) st t log x) := by
  unfold skippedOut
  split
  · exact taken_ends S hz hu rfl rfl
  · simp only [Fine, flag_party, flag_names, upd_party, upd_names]
    exact done_sound S hz hu P

end Refine.Nunatak
