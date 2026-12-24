import Refine.Nunatak.Proof.Moves
import Refine.Nunatak.Proof.Bits
/-! # The items of E₂, run against a host -/
noncomputable section
namespace Refine.Nunatak.Second
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-! ## Small programs as functions -/

/-- The notes after the test of a MAC: a MAC that passes may be flagged. -/
def heard (N : Notes) (mac : Mac) (c : Corruption) (p : Party) (t : ℕ) (s : String) (len : ℕ) (log x : Bytes) : Notes :=
  if x.length = len ∧ (N.linkAt mac p t).Sealed s log x then N.flag c p t s (log ++ x.take (len - 32)) else N
/-- The session or approval k has released. -/
def isReleased (N : Notes) (p : Party) (k : ℕ) : Bool :=
  (N.party p).session.elim false (·.released) || ((N.approvals p)[k]?).elim false (·.2)
def releasing (N : Notes) (p : Party) (k : ℕ) : Notes :=
  { N.upd p (·.inSession ({ · with released := true })) with
    approvals := update N.approvals p ((N.approvals p).modify k fun a => (a.1, true)) }
def found (n : Note) (p : Party) (id : Name) : Option ℕ :=
  ((List.range n.attempts.length).filter fun t => n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p).getLast?
/-- The tests of a start, which give the attempt. -/
def gate (N : Notes) (p : Party) (k : ℕ) (i : Item) (z : Session) : Except Abort ℕ :=
  if isReleased N p k then .error .Order else
  match i.id with
  | none => .error .Malformed
  | some id => match found (N.party p) p id with
    | none => .error .Order
    | some t => if (N.party p).roles t ≠ some z.roles then .error .Order else
      if (N.party p).attempts[t]!.used ∨ (N.party p).spent t ∨ (N.party p).busy t ∨ (N.party p).Named t then .error .Used
      else .ok t

section Facts
variable (N : Notes) (mac : Mac) (c : Corruption) (p : Party) (t k : ℕ) (s : String) (len : ℕ) (log x : Bytes) (n : Note)
@[simp] theorem heard_party : (heard N mac c p t s len log x).party = N.party := by unfold heard; split <;> simp
@[simp] theorem heard_names : (heard N mac c p t s len log x).names = N.names := by unfold heard; split <;> simp
@[simp] theorem heard_link : (heard N mac c p t s len log x).link = N.link := by unfold heard; split <;> simp
@[simp] theorem heard_approvals : (heard N mac c p t s len log x).approvals = N.approvals := by unfold heard; split <;> simp
@[simp] theorem heard_kept : (heard N mac c p t s len log x).kept = N.kept := by unfold heard; split <;> simp
@[simp] theorem releasing_kept : (releasing N p k).kept = N.kept := rfl
@[simp] theorem heard_sealed : (heard N mac c p t s len log x).sealed = N.sealed := by unfold heard; split <;> simp
@[simp] theorem releasing_party : (releasing N p k).party p = (N.party p).inSession ({ · with released := true }) :=
  upd_party N p (·.inSession ({ · with released := true }))
theorem releasing_party_ne {p' : Party} (h : p' ≠ p) : (releasing N p k).party p' = N.party p' :=
  upd_party_ne N p (·.inSession ({ · with released := true })) h
@[simp] theorem releasing_names : (releasing N p k).names = N.names := rfl
@[simp] theorem releasing_link : (releasing N p k).link = N.link := rfl
@[simp] theorem releasing_sealed : (releasing N p k).sealed = N.sealed := rfl
@[simp] theorem releasing_forged : (releasing N p k).forged = N.forged := rfl
theorem drop_drop : (n.drop t).drop t = n.drop t := by
  simp only [Note.drop, Note.mark, List.modify_modify_eq]; rfl
@[simp] theorem drop_id (u : ℕ) : (n.drop t).id u = n.id u := rfl
@[simp] theorem drop_roles (u : ℕ) : (n.drop t).roles u = n.roles u := rfl
@[simp] theorem onSteps_id (g : List Stage → List Stage) (u : ℕ) : (n.onSteps g).id u = n.id u := rfl
@[simp] theorem onSteps_roles (g : List Stage → List Stage) (u : ℕ) : (n.onSteps g).roles u = n.roles u := rfl
theorem linkAt_upd (f : Note → Note) (h : (f (N.party p)).id t = (N.party p).id t) :
    (N.upd p f).linkAt mac p t = N.linkAt mac p t := by simp [Notes.linkAt, h]
theorem found_some {id : Name} (h : found n p id = some t) :
    t < n.attempts.length ∧ n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p := by
  have := List.mem_filter.1 (List.mem_of_getLast? h)
  exact ⟨by simpa using this.1, by simpa using this.2⟩
theorem gate_ok {i : Item} {z : Session} (h : gate N p k i z = .ok t) : isReleased N p k = false ∧
    i.id = some ((N.party p).id t) ∧ found (N.party p) p ((N.party p).id t) = some t ∧ t < (N.party p).attempts.length ∧
    (N.party p).roles t = some z.roles ∧ z.roles.second.val = p ∧ (N.party p).attempts[t]!.used = false ∧
    (N.party p).spent t = false ∧ (N.party p).busy t = false ∧ ¬ (N.party p).Named t := by
  unfold gate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  rename_i a _ id e _ f b d
  obtain ⟨x, rfl, r, y, w⟩ := found_some p _ _ f
  rw [ne_eq, not_not] at b
  obtain rfl : z.roles = r := Option.some.inj (b.symm.trans y)
  simp only [not_or, Bool.not_eq_true] at d
  exact ⟨by simpa using a, e, f, x, b, w, d⟩
end Facts

variable {α : Type} (h : Host) (N : Notes) (st : MState) (mac : Mac) (c : Corruption) (p : Party) (t k : ℕ)
theorem sem_receive' (s : String) (len : ℕ) (log x : Bytes) : sem h (receive mac c p t s len log x) N st =
    pure (if x.length ≠ len then (.error .Malformed, N.upd p (·.drop t))
      else if ¬ (N.linkAt mac p t).Sealed s log x then (.error .Mac, N.upd p (·.drop t))
      else (.ok (), N.flag c p t s (log ++ x.take (len - 32))), st) := by
  rw [sem_receive]
  by_cases e : x.length = len
  · subst e; simp only [sealed_iff, ne_eq]
  · simp only [ne_eq, e, not_false_eq_true, if_true]
theorem sem_check' (s : String) (len : ℕ) (log x : Bytes) : sem h (check mac c p throw t s len log x) N st =
    pure (if x.length ≠ len then (.error .Malformed, N) else if ¬ (N.linkAt mac p t).Sealed s log x then (.error .Mac, N)
      else (.ok (), N.flag c p t s (log ++ x.take (len - 32))), st) := by
  rw [sem_check]
  by_cases e : x.length = len
  · subst e; simp only [sealed_iff, ne_eq, not_true_eq_false, if_false]; split <;> rfl
  · simp only [ne_eq, e, not_false_eq_true, if_true]; rfl
theorem sem_released : sem h (released p k) N st = pure ((.ok (isReleased N p k), N), st) := rfl
theorem sem_release : sem h (release p k) N st = pure ((.ok (), releasing N p k), st) := rfl
theorem sem_findAttempt (id : Name) : sem h (findAttempt p id) N st =
    pure ((match found (N.party p) p id with | none => .error .Order | some t => .ok t, N), st) := by
  unfold findAttempt found
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  split <;> rename_i e <;> simp only [e] <;> rfl

/-! ## A start -/

section Out
variable (K : Keys) (c' : Corruption) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) (j : ℕ)
/-- Message 2 at a challenge. -/
def message2 (ch : Challenge) : Msg2 etaMac := (r.eta 1, (r.tag 1).2.2, topBits ((K.at r n).v ch.2.2 1).2)
/-- The outcome of a start for attempt t, which is the model's attempt j with the record r on the nonce n. -/
def answerOut (z : Session) (x : Bytes) : (Except Abort Bytes × Notes) × MState :=
  let id := (N.party p).id t
  let log := header id.1 id.2 z.msg
  let N₁ := heard N mac c p t "1" 832 log x
  let used := { r with message := update r.message 1 (some z.msg) }
  match step2 (K.at r n) (N.linkAt mac p t) log z.msg x with
  | .error e => ((.error e, if e = .Tag then N₁.upd p fun y => (y.use t).drop t else N₁),
      if e = .Tag then (st.put j used (n.spend 1) [(z.msg, none)]).endSession p else st)
  | .ok (ch, y) => ((.ok (item 3 z.steps.length y),
      ((N₁.upd p fun y => y.use t).seal id.1 "2" (log ++ x ++ body2 (message2 K r n ch))).upd p
        (·.onSteps (· ++ [.answered t (log ++ x ++ y)]))),
      st.put j { used with challenge := update r.challenge 1 (some ch), sent2 := some (message2 K r n ch) }
        (n.serve 1 (some j)) [(z.msg, none)])
/-- The outcome of a close, from the notes N in which the step is taken. -/
def closeOut (log x : Bytes) : (Except Abort (List Bytes) × Notes) × MState :=
  match notice (N.linkAt mac p t) "close" log x with
  | .error e => ((.error e, N.upd p (·.drop t)), st)
  | .ok _ => ((.ok [], (N.flag c p t "close" log).upd p (·.free t)), st.put j r (n.serve 1 none) [])
/-- The outcome of an open after a release. -/
def skipOut (pos : ℕ) (log x : Bytes) : (Except Abort (List Bytes) × Notes) × MState :=
  match skipOf (N.linkAt mac p t) log x with
  | .error e => ((.error e, N.upd p (·.drop t)), st)
  | .ok y => ((.ok [item 6 pos y],
      ((N.upd p (·.drop t)).flag c p t "3" (log ++ x.take 8123)).seal ((N.party p).id t).1 "skip" (log ++ x)),
      st.put j { r with sent4 := some none } ((n.spend 1).serve 1 none) [])
/-- Message 4 for the message 3 m. -/
def message4 (ch : Challenge) (m : Msg3) : Option Msg4 :=
  let v := (K.at r n).v ch.2.2
  let sum := m.1 + v 1 + v 2
  if Passes K.t ch.2.2 (ch.1, sum.2, sum.1) then
    some (lowBits7 (v 1).2, (v 1).1, proverTag r ch.2.2 1, dither (n.X 1), maskOf (r.P 1)) else none
/-- The outcome of an open that is tested. -/
def testOut (pos : ℕ) (log msg : Bytes) (ch : Challenge) (x : Bytes) : (Except Abort (List Bytes) × Notes) × MState :=
  let N₁ := heard (N.upd p (·.drop t)) mac c p t "3" 8155 log x
  let out := message4 K r n ch ((read3 x).getD 0)
  match step4 (K.at r n) (N.linkAt mac p t) log ch x with
  | .error e => ((.error e, N₁.upd p (·.drop t)), if e = .Tag then st.endSession p else st)
  | .ok (pass, y) => ((.ok [item (if pass then 4 else 5) pos y],
      (if pass then releasing N₁ p k else N₁).seal ((N.party p).id t).1 "4" (log ++ x ++ body4 out)),
      st.put j { r with sent4 := some out } ((n.spend 1).serve 1 none) (entry c' K n r msg))
/-- The outcome of an item other than a start on an answered attempt, from the notes N in which the step is taken. -/
def answeredOut (i : Item) (log msg : Bytes) (ch : Challenge) : (Except Abort (List Bytes) × Notes) × MState :=
  if i.kind = 2 then closeOut N st mac c p t r n j log i.body
  else if i.kind ≠ 1 then ((.error .Malformed, N.upd p (·.drop t)), st)
  else if (N.party p).spent t then ((.error .Used, N.upd p (·.drop t)), st)
  else if isReleased N p k then skipOut N st mac c p t r n j i.pos log i.body
  else testOut N st mac c p t k K c' r n j i.pos log msg ch i.body
end Out

variable {N st p t k} {K : Keys} {c' : Corruption} {r : Protocol.AttemptRec etaMac} {n : Protocol.NonceRec} {z : Session}
  {i : Item}
theorem answerItem_refused {e : Abort} (hz : (N.party p).session = some z) (g : gate N p k i z = .error e) :
    sem h (answerItem mac c p k i) N st = pure ((.error e, N), st) := by
  unfold answerItem
  unfold gate at g
  rw [sem_bind_ok _ _ _ (sem_released ..)]
  by_cases a : isReleased N p k = true
  · rw [if_pos a] at g; cases g
    simp only [a, if_true, sem_bind, sem_throw, pure_bind]
  rw [if_neg a] at g
  simp only [a, Bool.false_eq_true, if_false, sem_bind, sem_pure, sem_me, pure_bind, hz]
  cases o : i.id with
  | none => rw [o] at g; cases g; rfl
  | some id =>
    simp only [o] at g
    simp only [sem_bind, sem_findAttempt, pure_bind]
    cases f : found (N.party p) p id with
    | none => rw [f] at g; cases g; rfl
    | some t =>
      simp only [f] at g
      simp only [sem_bind, sem_me, pure_bind, sem_ite]
      split at g
      · rename_i b; cases g; simp only [if_pos b, sem_throw, sem_bind, pure_bind]
      · rename_i b
        split at g
        · rename_i d; cases g; simp only [if_neg b, if_pos d, sem_throw, sem_bind, sem_pure, pure_bind, sem_ite]
        · cases g
theorem answerItem_eq {j : ℕ} (hz : (N.party p).session = some z) (g : gate N p k i z = .ok t)
    (hj : j = N.names.attempt ((N.party p).id t)) (f : st.find j = some (r, n)) (role : n.roles 2 = p)
    (fresh : r.message 1 = none) (free : n.spent 1 = false) (honest : ¬ c'.At n.roles 2)
    (H : ∀ x, stepOf x = some (j, 1) → h (.inr x) st = model c' K (.inr x) st)
    (got : i.body.length = 832 →
      (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body →
      received (c'.At n.roles 1) (read1 i.body) r.sent1 = some (read1 i.body) ∧ (c'.At n.roles 1 ∨ r.message 0 = some z.msg)) :
    sem h (answerItem mac c p k i) N st = pure (answerOut N st mac c p t K r n j z i.body) := by
  obtain ⟨a, o, fd, -, b, -, d₁, d₂, d₃, d₄⟩ := gate_ok N p t k g
  have ask := (H (.step2 j z.msg (read1 i.body)) rfl)
  unfold answerItem answerOut step2 heard
  rw [sem_bind_ok _ _ _ (sem_released ..)]
  simp only [a, Bool.false_eq_true, if_false, sem_bind, sem_me, pure_bind, hz, o, sem_findAttempt, fd, b, d₁, d₂, d₃, d₄,
    ne_eq, not_true_eq_false, or_self, sem_check']
  by_cases e₁ : i.body.length = 832
  swap
  · simp [e₁]
  by_cases e₂ : (N.linkAt mac p t).Sealed "1" (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg) i.body
  swap
  · simp [e₁, e₂]
  rw [model_step2 c' K z.msg _ _ f honest fresh free (got e₁ e₂).1 (got e₁ e₂).2] at ask
  simp only [abort_eq (i := 1) honest role] at ask
  simp only [e₁, e₂, not_true_eq_false, if_false, and_self, if_true, pure_bind, sem_ite]
  generalize hN : N.flag c p t "1" _ = N₁
  have pa : N₁.party = N.party := by rw [← hN, flag_party]
  have li : N₁.link = N.link := by rw [← hN, flag_link]
  have na : N₁.names = N.names := by rw [← hN, flag_names]
  rw [sem_use]
  have ej : N₁.names.attempt (((N₁.upd p fun y => y.use t).party p).id t) = j := by rw [upd_party, use_id, na, pa, ← hj]
  simp only [pure_bind, sem_bind, sem_index, upd_names]
  rw [ej]
  erw [sem_ask, ask]
  simp only [pure_bind]
  by_cases e₃ : (read1 i.body).2 = etaMac.tag (r.key 0).2.2 (read1 i.body).1
  · simp only [e₃, if_true, not_true_eq_false, if_false, sem_bind, sem_send, pure_bind, sem_inSession, sem_pure,
      Notes.linkAt, upd_link, li, pa, upd_party, use_id]
    rfl
  · simp only [e₃, if_false, not_false_eq_true, if_true, sem_fail, upd_upd]; rfl

/-! ## An item on an answered attempt -/

theorem cosignItem_start (e : i.kind = 0) :
    sem h (cosignItem mac c p k i) N st = sem h (answerItem mac c p k i >>= fun y => pure [y]) N st := by
  unfold cosignItem; rw [if_pos e]
theorem cosignItem_absent (e : i.kind ≠ 0) (o : (N.party p).steps[i.pos]? = none) :
    sem h (cosignItem mac c p k i) N st = pure ((.error .Order, N), st) := by
  unfold cosignItem; rw [if_neg e, sem_bind, sem_takeStep, o]; rfl
theorem cosignItem_other {u : Stage} (e : i.kind ≠ 0) (o : (N.party p).steps[i.pos]? = some u)
    (d : ∀ t log, u ≠ .answered t log) : sem h (cosignItem mac c p k i) N st =
      pure ((.error .Order, N.upd p fun y => (y.onSteps (·.set i.pos .done)).dropStage u), st) := by
  unfold cosignItem; rw [if_neg e, sem_bind, sem_takeStep, o, pure_bind]
  cases u with
  | answered t log => exact (d t log rfl).elim
  | _ => simp only [sem_bind, sem_dropStage, pure_bind, sem_throw, upd_upd]; rfl
theorem cosignItem_eq {j : ℕ} {log msg : Bytes} {ch : Challenge} (e : i.kind ≠ 0)
    (o : (N.party p).steps[i.pos]? = some (.answered t log)) (hj : j = N.names.attempt ((N.party p).id t))
    (f : st.find j = some (r, n)) (role : n.roles 2 = p) (took : r.message 1 = some msg) (hc : r.challenge 1 = some ch)
    (live : n.live 1 = some j) (free : n.spent 1 = false) (honest : ¬ c'.At n.roles 2)
    (H : ∀ x, stepOf x = some (j, 1) → h (.inr x) st = model c' K (.inr x) st)
    (closed : i.kind = 2 → i.body = (N.linkAt mac p t).tag "close" log → c'.At n.roles 1 ∨ r.closed = true)
    (got : i.kind = 1 → i.body.length = 8155 → (N.linkAt mac p t).Sealed "3" log i.body →
      received (c'.At n.roles 1) ((read3 i.body).getD 0) r.sent3 = some ((read3 i.body).getD 0)) :
    sem h (cosignItem mac c p k i) N st =
      pure (answeredOut (N.upd p (·.onSteps (·.set i.pos .done))) st mac c p t k K c' r n j i log msg ch) := by
  unfold cosignItem answeredOut
  rw [if_neg e, sem_bind, sem_takeStep, o, pure_bind]
  have lk : (N.upd p (·.onSteps (·.set i.pos .done))).linkAt mac p t = N.linkAt mac p t := linkAt_upd _ _ _ _ _ rfl
  rw [← lk] at closed got
  replace hj : j = (N.upd p (·.onSteps (·.set i.pos .done))).names.attempt
    (((N.upd p (·.onSteps (·.set i.pos .done))).party p).id t) := by simpa using hj
  generalize N.upd p (·.onSteps (·.set i.pos .done)) = N at *
  have ld : (N.upd p (·.drop t)).linkAt mac p t = N.linkAt mac p t := linkAt_upd _ _ _ _ _ rfl
  have dd : (N.upd p (·.drop t)).upd p (·.drop t) = N.upd p (·.drop t) := by
    simp only [Notes.upd, update_self, update_idem, drop_drop]
  have ix (N' : Notes) (a : N'.names = N.names ∧ (N'.party p).id t = (N.party p).id t) :
      sem h (Wire.index p t) N' st = pure ((.ok j, N'), st) := by rw [sem_index, a.1, a.2, hj]
  dsimp only
  by_cases e₂ : i.kind = 2
  · rw [if_pos e₂, if_pos e₂, closeOut, notice, sem_bind, sem_receive, pure_bind]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.append_nil, ne_eq]
    by_cases x₁ : i.body.length = 32
    swap
    · simp [x₁]
    by_cases x₂ : i.body = (N.linkAt mac p t).tag "close" log
    swap
    · simp [x₁, x₂]
    have ask := H (.close j) rfl
    rw [model_close c' K f honest (closed e₂ x₂) live free] at ask
    rw [if_neg (not_not.2 x₁), if_neg (not_not.2 x₂), if_neg (not_not.2 x₁), if_neg (not_not.2 x₂)]
    simp only [sem_bind, sem_mark, pure_bind]
    rw [ix _ ?_, pure_bind]
    swap
    · simp
    dsimp only
    erw [sem_ask, ask]
    rfl
  rw [if_neg e₂, if_neg e₂]
  by_cases e₁ : i.kind = 1
  swap
  · rw [if_pos e₁, if_pos e₁]; rfl
  rw [if_neg (not_not.2 e₁), if_neg (not_not.2 e₁), sem_bind_ok _ _ _ (sem_me ..)]
  by_cases sp : (N.party p).spent t = true
  · rw [if_pos sp, if_pos sp]; rfl
  rw [if_neg sp, if_neg sp, sem_bind, sem_dropNonce, pure_bind]
  dsimp only
  rw [sem_bind, sem_receive', pure_bind, ld, dd]
  unfold skipOut testOut skipOf step4 heard
  simp only [ld, ne_eq]
  by_cases x₁ : i.body.length = 8155
  swap
  · simp only [x₁, not_false_eq_true, if_true, false_and, if_false, dd, reduceCtorEq, ite_self]
  by_cases x₂ : (N.linkAt mac p t).Sealed "3" log i.body
  swap
  · simp only [x₁, x₂, not_false_eq_true, not_true_eq_false, if_true, and_false, if_false, dd, reduceCtorEq, ite_self]
  have rel : isReleased ((N.upd p (·.drop t)).flag c p t "3" (log ++ i.body.take (8155 - 32))) p k = isReleased N p k := by
    simp [isReleased, Note.drop]
  simp only [x₁, x₂, not_true_eq_false, if_false, and_self, if_true, sem_bind, sem_released, pure_bind, rel]
  have g := got e₁ x₁ x₂
  by_cases x₃ : isReleased N p k = true
  · have ask := H (.skip j ((read3 i.body).getD 0)) rfl
    rw [model_skip c' K _ _ f honest live free g] at ask
    simp only [x₃, if_true, sem_bind]
    rw [ix _ ?_, pure_bind]
    swap
    · simp
    dsimp only
    erw [sem_ask, ask]
    simp only [pure_bind, sem_tagOf, sem_pure, Notes.linkAt, flag_link, upd_link, flag_party, upd_party, drop_id]
  · simp only [x₃, Bool.false_eq_true, if_false]
    cases y : read3 i.body with
    | none => simp only [sem_fail, reduceCtorEq, if_false]
    | some m =>
      rw [y, Option.getD_some] at g
      have ask := H (.step4 j m) rfl
      rw [model_step4 c' K msg ch _ _ f honest took hc live free g, abort_eq (i := 1) honest role] at ask
      simp only [sem_bind]
      rw [ix _ ?_, pure_bind]
      swap
      · simp
      dsimp only
      erw [sem_ask, ask]
      simp only [pure_bind, Option.getD_some, message4]
      by_cases x₄ : m.2 = expectedTag r ch.2.2 0 m.1
      swap
      · simp only [x₄, if_false, not_false_eq_true, if_true, sem_fail]
      simp only [x₄, if_true, not_true_eq_false, if_false]
      split
      · simp only [Option.isSome_some, if_true, sem_bind, sem_release, pure_bind, sem_send, sem_pure, Notes.linkAt,
          releasing_link, flag_link, upd_link, releasing_party, flag_party, upd_party, inSession_id, drop_id]
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, sem_bind, pure_bind, sem_send, sem_pure, Notes.linkAt,
          flag_link, upd_link, flag_party, upd_party, drop_id]

/-! ## The outcomes keep the notes sound -/

/-- After an item: the relation on success, and what the end of the session needs on an abort. -/
def Settled {β : Type} (p : Party) (M : Names) (o : (Except Abort β × Notes) × MState) : Prop :=
  match o.1.1 with
  | .ok _ => Sound p (o.1.2.party p) M o.2
  | .error _ => Ends p (o.1.2.party p) M o.2

section Keeps
variable {m : NonceNote} {y : Note} {M : Names}
theorem spent_eq (P : Placed p y M st t m r n 1) : y.spent t = m.spent := by rw [Note.spent, P.note]; rfl
theorem busy_eq (P : Placed p y M st t m r n 1) : y.busy t = m.busy := by rw [Note.busy, P.note]; rfl
/-- The attempt of a start that passes its tests is fresh in the model, and the party is its E₂. -/
theorem gate_placed (s : Sound p (N.party p) N.names st) (g : gate N p k i z = .ok t) :
    ∃ m r n, Placed p (N.party p) N.names st t m r n 1 ∧ n.roles 2 = p ∧ r.message 1 = none ∧ n.spent 1 = false := by
  obtain ⟨-, -, -, l, b, w, d₁, d₂, -⟩ := gate_ok N p t k g
  obtain ⟨m, r, n, i, P⟩ := s.placed l
  have e : m.roles = z.roles := Option.some.inj (P.roles.1.symm.trans b)
  have role : n.roles 2 = p := Fin.ext (P.roles.2.1.2.2.symm.trans (e ▸ w))
  obtain rfl : i = 1 := signer_unique P.roles.2.2.2 role
  exact ⟨m, r, n, P, role, P.used d₁, (P.spent (spent_eq P ▸ d₂)).1⟩
/-- An answered attempt is live in the model, and the party is its E₂. -/
theorem answered_placed {log : Bytes} {pos : ℕ} (s : Sound p y M st) (hz : y.session = some z)
    (o : z.steps[pos]? = some (.answered t log)) : ∃ m r n ch, Placed p y M st t m r n 1 ∧ n.roles 2 = p ∧
      r.message 1 = some z.msg ∧ r.challenge 1 = some ch ∧ n.live 1 = some (M.attempt (y.id t)) ∧ n.spent 1 = false := by
  have hu := List.mem_of_getElem? o
  obtain ⟨m, r, n, i, P⟩ := s.placed ((s.session z hz).2.2.2.2 _ hu t rfl).1
  obtain ⟨a, b, c, d, e⟩ := (s.flight hz hu rfl P).1
  obtain rfl : i = 1 := signer_unique P.roles.2.2.2 a
  obtain ⟨ch, c⟩ := Option.ne_none_iff_exists'.1 c
  exact ⟨m, r, n, ch, P, a, b, c, d, e⟩
theorem use_drop_nonces : ((y.use t).drop t).nonces = y.nonces.modify y.attempts[t]!.nonce NonceNote.dropped := by
  have := use_nonce y t t
  simp only [Note.drop, Note.mark, this]
  simp only [Note.use, Note.mark] at this ⊢
  rw [this, List.modify_modify_eq]; rfl
/-- A start with a false tag uses its attempt and drops its nonce. -/
theorem started_ends (s : Sound p y M st) : Ends p ((y.use t).drop t) M st := by
  have ea : ((y.use t).drop t).attempts = y.attempts.modify t ({ · with used := true }) := by simp [Note.drop, Note.use]
  refine s.ends.weaken (by simp [Note.drop]) (ea ▸ forall₂_modify (fun _ => ⟨rfl, rfl, rfl, id⟩) _ _ fun _ =>
    ⟨rfl, rfl, rfl, fun x => by cases x⟩) (use_drop_nonces ▸ forall₂_modify (fun _ => ⟨rfl, rfl, id⟩) _ _ fun _ =>
    ⟨rfl, rfl, fun x => by cases x⟩) fun a m' _ _ ⟨u, hu, v, hv, e⟩ => ?_
  exact ⟨u, by simpa only [Note.steps, Note.drop, mark_session, use_session] using hu, v, hv,
    by simpa only [Note.drop, mark_attempts, use_nonce] using e⟩
theorem answerOut_settled (x : Bytes) (s : Sound p (N.party p) N.names st) (hz : (N.party p).session = some z)
    (g : gate N p k i z = .ok t) (P : Placed p (N.party p) N.names st t m r n 1) :
    Settled p N.names (answerOut N st mac c p t K r n (N.names.attempt ((N.party p).id t)) z x) := by
  obtain ⟨-, -, -, l, b, -, d₁, d₂, d₃, -⟩ := gate_ok N p t k g
  have free : m.spent = false := spent_eq P ▸ d₂
  unfold answerOut
  dsimp only
  split
  · simp only [Settled]
    split
    · simp only [upd_party, heard_party]
      refine Ends.endSession ?_
      have := (started_ends (t := t) s).put (t := t) (m := m.dropped) (r := r) (k := n)
        (r' := { r with message := update r.message 1 (some z.msg) })
        (k' := n.spend 1) [(z.msg, none)] (by simpa using P.find) ?_ P.nonce (by simpa [Note.drop] using l)
        (by simp only [Note.drop, mark_attempts, use_get, l, and_self, if_true]) rfl rfl rfl rfl
      · simpa using this
      · rw [use_drop_nonces, show ((((N.party p).use t).drop t).attempts[t]!).nonce = (N.party p).attempts[t]!.nonce by
          simp only [Note.drop, mark_attempts, use_nonce], List.getElem?_modify, P.note]; simp
    · simpa only [heard_party] using s.ends
  · simp only [Settled, upd_party, seal_party, heard_party]
    rename_i ch w _
    refine s.push hz l d₁ b P _ ?_ ?_ ?_ (rest := z.steps)
      (u' := .answered t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ x ++ w))
      (z' := { z with steps := z.steps ++
        [.answered t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++ x ++ w)] }) ?_ ?_ ?_ ?_ ?_
      ⟨rfl, rfl, rfl⟩ rfl rfl (.refl _) (fun w hw v hv => ⟨hw, s.idle hz P ((P.spent free).2 (busy_eq P ▸ d₃)) hw hv⟩)
      (fun w hw _ _ _ => hw) ⟨rfl, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · simp [Note.onSteps]
    · simp [Note.onSteps, Note.use]
    · simp only [Note.onSteps, inSession_nonces, Note.use, Note.mark]
    · exact (P.spent free).1
    · simp only [Note.onSteps, Note.inSession, use_session, hz]; rfl
    · exact ⟨P.roles.2.2.2, by simp, by simp, by simp [NonceRec.serve], (P.spent free).1⟩
    · simp [NonceRec.serve]
theorem other_ends {u : Stage} {pos : ℕ} (s : Sound p y M st) (hz : y.session = some z) (o : z.steps[pos]? = some u) :
    Ends p ((y.onSteps (·.set pos .done)).dropStage u) M st :=
  s.taken hz o (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)
    (by cases u <;> simp [Note.dropStage, Stage.attempt, Note.drop, Note.steps, Note.onSteps, Note.inSession, hz])
theorem answeredOut_settled {log : Bytes} (ch : Challenge) (s : Sound p (N.party p) N.names st)
    (hz : (N.party p).session = some z) (o : z.steps[i.pos]? = some (.answered t log))
    (P : Placed p (N.party p) N.names st t m r n 1) : Settled p N.names (answeredOut (N.upd p (·.onSteps (·.set i.pos .done)))
      st mac c p t k K c' r n (N.names.attempt ((N.party p).id t)) i log z.msg ch) := by
  have E : Ends p (((N.party p).onSteps (·.set i.pos .done)).drop t) N.names st := other_ends s hz o
  have free := (s.flight hz (List.mem_of_getElem? o) rfl P).1.2.2.2.2
  have spent (r' : Protocol.AttemptRec etaMac) (more : Log) (b : Bool) (eb : r'.batch = r.batch) (en : r'.nonce = r.nonce)
      {y : Note} (e : y = (((N.party p).onSteps (·.set i.pos .done)).drop t).inSession fun z =>
        { z with released := b || z.released }) : Sound p y N.names
        (st.put (N.names.attempt ((N.party p).id t)) r' ((n.spend 1).serve 1 none) more) := by
    subst e
    exact s.replace hz o rfl P more eb en (by rfl) (f := NonceNote.dropped) (u' := .done)
      (z' := { z with steps := z.steps.set i.pos .done, released := b || z.released }) (by rfl) (by rfl) (by rfl)
      ⟨rfl, rfl⟩
      (fun x => by cases x) (by simp [Note.inSession, Note.drop, Note.onSteps, hz]) ⟨rfl, rfl, rfl⟩ rfl
      (.inl ⟨rfl, by simp [NonceRec.serve]⟩)
  have same (y : Note) : y = y.inSession fun z => { z with released := false || z.released } := by
    cases y with | mk _ _ _ z _ _ => cases z <;> rfl
  unfold answeredOut
  split
  · unfold closeOut
    split
    · simpa [Settled] using E
    · simp only [Settled, upd_party, flag_party]
      exact s.replace hz o rfl P [] rfl rfl (by rfl) (f := ({ · with busy := false })) (u' := .done)
        (z' := { z with steps := z.steps.set i.pos .done }) (by rfl) (by rfl) (by rfl) ⟨rfl, rfl⟩
        (fun _ => ⟨free, fun _ => by simp [NonceRec.serve]⟩) (by simp [Note.inSession, Note.free, Note.onSteps, hz])
        ⟨rfl, rfl, rfl⟩ rfl (.inl ⟨rfl, by simp [NonceRec.serve]⟩)
  split
  · simpa [Settled] using E
  split
  · simpa [Settled] using E
  split
  · unfold skipOut
    split
    · simpa [Settled] using E
    · simp only [Settled, upd_party, flag_party, seal_party]
      exact spent _ _ false (by rfl) (by rfl) (same _)
  · unfold testOut
    dsimp only
    split
    · simp only [Settled, upd_party, heard_party, drop_drop]
      split
      exacts [E.endSession, E]
    · simp only [Settled, seal_party]
      split
      · simp only [releasing_party, heard_party, upd_party]
        exact spent _ _ true (by rfl) (by rfl) (by rfl)
      · simp only [heard_party, upd_party]
        exact spent _ _ false (by rfl) (by rfl) (same _)
end Keeps

end Refine.Nunatak.Second
