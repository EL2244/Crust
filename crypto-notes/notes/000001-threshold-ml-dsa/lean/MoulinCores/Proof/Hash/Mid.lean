import MoulinCores.Proof.Hash.Refill
import MoulinCores.Proof.Hash.Ruled

/-! # The late signer under a fixed function in place of the hash -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {α β τ : Type} (N : Counts) (g : Bytes → Out)

/-- The challenge of a message and a value of `w₁`. -/
def chalOf (pk : PK) (msg : Bytes) (w : High) : Chal := sampleInBall (g (take 48 (g (muOf g pk msg ++ w1Encode w))))
/-- A vault beside the function `g`. -/
def withHash (h : (x : Ask p) → τ → PMF (x.Reply × τ)) : (x : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply x × τ)
  | .inl x, s => .pure (g x, s)
  | .inr x, s => h x s
/-- The code with `g` in place of the hash. -/
def shut (c : Code p α) : Prog (Ask p) Ask.Reply α := c.via fun | .inl x => pure (g x) | .inr x => call x
theorem lawWith_shut (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (c : Code p α) (s : τ) :
    lawWith h (shut g c) s = lawWith (withHash g h) c s := by
  rw [shut, lawWith_via]
  refine congrArg (lawWith · c s) (funext₂ ?_)
  rintro (x | x) s
  · rfl
  · exact lawWith_call (h := h) x s
theorem fixed_served {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → P (R x × σ)) (c : Prog Q R α) (s : σ) :
    fixed (V := fun _ => Out) g (c.serve H s) = lawWith (fun x s => fixed (V := fun _ => Out) g (H x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => rw [Prog.serve, ← bind_eq, fixed_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

variable (p) in
/-- The state of the late signer with the log of messages. -/
abbrev Logged := Late p × List Bytes
/-- The late signer in the game. -/
def lateHost (key : Key) (x : Ask p) (s : Logged p) : PMF (x.Reply × Logged p) :=
  fixed (V := fun _ => Out) g (hostAll (late p N) (lateCaps N) key (.inr x) s)
/-- The state after an attempt is settled with the value `w`. -/
def settledAt (pk : PK) (a : Name) (msg : Bytes) (s : Logged p) (w : High) : Logged p :=
  ({ s.1 with seen := s.1.seen.note (.settle a msg) w, arc := update s.1.arc a w, chal := update s.1.chal a (some (chalOf g pk msg w)) },
    msg :: s.2)
/-- A step of the blind vault on the larger state. -/
def plainStep (k : Public) (x : Ask p) (s : Logged p) : PMF (x.Reply × Logged p) :=
  (blind N k x (s.1.seen, s.1.arc)).map fun r => (r.1, { s.1 with seen := r.2.1, arc := r.2.2 }, s.2)
/-- The late signer with no test on the challenge of a verdict and no cap on settled attempts. -/
def mid (k : Public) : (x : Ask p) → Logged p → PMF (x.Reply × Logged p)
  | .key, s => .pure (some k, { s.1 with valid := True }, s.2)
  | .settle a msg, s => if s.1.seen.Allows N (.settle a msg) then
      (unif High).map fun w => let w := refill (s.1.seen.tops a) (s.1.arc a) w; (w, settledAt g k.pk a msg s w)
    else .pure (0, s)
  | x, s => plainStep N k x s
/-- The late signer refuses a verdict under another challenge. -/
def Stops : Ask p → Late p → Prop | .verdict a v, s => s.chal a ≠ some v.chal | _, _ => False

theorem plainStep_no (k : Public) {x : Ask p} {s : Logged p} (h : ¬ s.1.seen.Allows N x) : plainStep N k x s = .pure (x.refuse, s) := by
  rw [plainStep, blind_no N k _ h, PMF.pure_map]
theorem ofFn_seed (y : Out) : (List.ofFn fun i : Fin 48 => y (i.castLE (by norm_num))) = take 48 y := by
  rw [take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]; rfl

theorem lateHost_eq {key : Key} (good : GoodKey key) (x : Ask p) (s : Logged p) (go : ¬ Stops x s.1)
    (room : ∀ a msg, s.1.seen.Allows N (.settle a msg) → s.2.length < N.tries) : lateHost N g key x s = mid N g key.pub x s := by
  have plain (x : Ask p) : fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.serve (answerAll (S := High) (lateCaps N) key.pub.pk)
        ((fun r => (r.1, ({ s.1 with seen := r.2.1, arc := r.2.2 } : Late p))) <$> sample (blind N key.pub x (s.1.seen, s.1.arc))) s.2) =
      plainStep N key.pub x s := by
    simp only [serve_map, serve_sample, Functor.map_map, fixed_map, fixed_sample, plainStep]
  by_cases h : s.1.seen.Allows N x
  · have e : lateHost N g key x s = fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.serve (answerAll (lateCaps N) key.pub.pk) (lateStep N key x s.1) s.2) := rfl
    rw [e, lateStep, if_pos ⟨good, h⟩]
    cases x with
    | key => rfl
    | settle a msg =>
      rw [mid, if_pos h]
      simp only [serve_seq, serve_call, answerAll, lateCaps, if_pos (room a msg h), _root_.map_bind, fixed_bind,
        fixed_digest (g := g) (h := call) (f := g) (fun _ => rfl), fixed_sample, PMF.pure_bind, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_bind]
      refine congrArg _ (funext fun w => ?_)
      simp only [comp_def, List.take_succ_cons, List.take_zero, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, fixed_call,
        fixed_pure, PMF.pure_bind, PMF.pure_map, serve_seq, serve_call, answerAll, serve_pure, _root_.map_bind, map_pure, ofFn_seed,
        List.head?_cons, Option.map_some, Option.getD_some]
      rfl
    | verdict a v => dsimp only; rw [if_pos (not_not.1 go)]; exact plain _
    | _ => exact plain _
  · have e : lateHost N g key x s = .pure (x.refuse, s) := by
      show fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (lateStep N key x s.1) s.2) = _
      rw [lateStep, if_neg fun e => h e.2]; rfl
    rw [e]
    cases x with
    | key => exact (h trivial).elim
    | settle a msg => rw [mid, if_neg h]; rfl
    | _ => exact (plainStep_no N _ h).symm

theorem mid_abs (k : Public) (x : Ask p) (s : Logged p) :
    (mid N g k x s).map (fun r => (r.1, r.2.1.seen, r.2.1.arc)) = refilled N k x (s.1.seen, s.1.arc) := by
  have plain (x : Ask p) : (plainStep N k x s).map (fun r => (r.1, r.2.1.seen, r.2.1.arc)) = blind N k x (s.1.seen, s.1.arc) := by
    rw [plainStep, PMF.map_comp]; exact PMF.map_id _
  cases x with
  | key =>
    rw [mid, PMF.pure_map]
    exact ((blind_plain N k (x := .key) (s := s.1.seen) s.1.arc trivial id).trans (PMF.pure_map _ _)).symm
  | settle a msg =>
    rw [mid, refilled]
    split_ifs with h
    · rw [PMF.map_comp]
      rw [PMF.map]
      refine congrArg (PMF.bind (unif High)) (funext fun w => ?_)
      rw [blind_plain N k _ h id]
      simp only [replyOf, Seen.reply, update_self]
      refine Eq.trans ?_ (PMF.pure_map _ _).symm; rfl
    · rw [PMF.pure_map, blind_no N k _ h]; rfl
  | _ => exact plain _

/-- What an allowed call does to the record. -/
theorem mid_seen (k : Public) {x : Ask p} {s : Logged p} (h : s.1.seen.Allows N x) :
    ∀ r ∈ (mid N g k x s).support, r.2.1.seen = s.1.seen.note x r.1 := by
  have plain {x : Ask p} (h : s.1.seen.Allows N x) (hx : ¬ x.IsRounding) : ∀ r ∈ (plainStep N k x s).support, r.2.1.seen = s.1.seen.note x r.1 := by
    intro r hr
    rw [plainStep, blind_plain N k _ h hx, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; rfl
  cases x with
  | key => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; rfl
  | settle a msg => intro r hr; rw [mid, if_pos h, PMF.mem_support_map_iff] at hr; obtain ⟨y, -, rfl⟩ := hr; rfl
  | round a J υ v =>
    intro r hr
    change r ∈ (plainStep N k _ s).support at hr
    rw [plainStep, blind_round N k _ h, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; rfl
  | _ => exact plain h id

/-- The parts of the state that the challenges read stay as they are. -/
structure Quiet (s s' : Logged p) : Prop where
  (valid : s'.1.valid = s.1.valid) (settled : s'.1.seen.settled = s.1.seen.settled) (turn : s'.1.seen.turn = s.1.seen.turn)
  (arc : s'.1.arc = s.1.arc) (chal : s'.1.chal = s.1.chal) (log : s'.2 = s.2)
theorem Quiet.refl (s : Logged p) : Quiet s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {s s' s'' : Logged p} (a : Quiet s s') (b : Quiet s' s'') : Quiet s s'' :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, b.6.trans a.6⟩
def _root_.MoulinCores.Ask.SetsArc : Ask p → Prop | .key | .round .. | .settle .. => True | _ => False
theorem mid_quiet (k : Public) {x : Ask p} (hx : ¬ x.SetsArc) (s : Logged p) : ∀ r ∈ (mid N g k x s).support, Quiet s r.2 := by
  have plain : ∀ r ∈ (plainStep N k x s).support, Quiet s r.2 := by
    intro r hr
    by_cases h : s.1.seen.Allows N x
    · rw [plainStep, blind_plain N k _ h (by cases x <;> first | exact id | exact fun _ => hx trivial), PMF.map_comp,
        PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      cases x with
      | key | round | settle => exact (hx trivial).elim
      | truth => simp only [comp_def, Seen.note]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [plainStep_no N k h, PMF.mem_support_pure_iff] at hr; rw [hr]; exact .refl s
  cases x with
  | key | round | settle => exact (hx trivial).elim
  | _ => exact plain
theorem mid_truth (k : Public) (a : Name) (v : View) (s : Logged p) :
    ∀ r ∈ (mid N g k (.truth a v) s).support, r.1 → a ∈ s.1.seen.settled ∧ v.top = s.1.arc a := by
  intro r hr t
  by_cases h : s.1.seen.Allows N (.truth a v)
  · change r ∈ (plainStep N k _ s).support at hr
    rw [plainStep, blind_plain N k _ h id, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    rw [(PMF.mem_support_pure_iff ..).1 hy] at t
    exact ⟨h.1.1, t.1⟩
  · change r ∈ (plainStep N k _ s).support at hr
    rw [plainStep_no N k h, PMF.mem_support_pure_iff] at hr; rw [hr] at t; exact t.elim
theorem mid_round (k : Public) (a J υ v) (s : Logged p) : ∀ r ∈ (mid N g k (.round a J υ v) s).support, r.2 = s ∨
    s.1.seen.turn a = none ∧ s.1.seen.plans a ≠ none ∧ ∃ w, r.2 = ({ s.1 with seen := s.1.seen.note (.round a J υ v) (), arc := update s.1.arc a w }, s.2) := by
  intro r hr
  by_cases h : s.1.seen.Allows N (.round a J υ v)
  · change r ∈ (plainStep N k _ s).support at hr
    rw [plainStep, blind_round N k _ h, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨w, -, rfl⟩ := hr; exact .inr ⟨h.2.2.1, h.1, w, rfl⟩
  · change r ∈ (plainStep N k _ s).support at hr
    rw [plainStep_no N k h, PMF.mem_support_pure_iff] at hr; exact .inl (by rw [hr])
theorem mid_settle (k : Public) (a msg) (s : Logged p) : ∀ r ∈ (mid N g k (.settle a msg) s).support, r.2 = s ∨
    s.1.seen.Allows N (.settle a msg) ∧ ∃ w, r.2 = settledAt g k.pk a msg s w := by
  intro r hr
  rw [mid] at hr
  split_ifs at hr with h
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨h, _, rfl⟩
  · exact .inl (by rw [(PMF.mem_support_pure_iff ..).1 hr])

/-! ## The cap on settled attempts is never met -/
structure Counted (s : Logged p) : Prop where
  plans : {a | s.1.seen.plans a ≠ none}.encard ≤ s.1.seen.tries
  tries : s.1.seen.tries ≤ N.tries
  log : s.2.length ≤ s.1.seen.settled.encard
  settled : ∀ a ∈ s.1.seen.settled, s.1.seen.turn a ≠ none
  turn : ∀ a, s.1.seen.turn a ≠ none → s.1.seen.plans a ≠ none
theorem Counted.room {s : Logged p} (c : Counted N s) (a msg) (h : s.1.seen.Allows N (.settle a msg)) : s.2.length < N.tries := by
  have : ((s.2.length + 1 : ℕ) : ℕ∞) ≤ N.tries := calc
    ((s.2.length + 1 : ℕ) : ℕ∞) ≤ (insert a s.1.seen.settled).encard := by
      rw [Set.encard_insert_of_notMem h.2.1, Nat.cast_succ]; exact add_le_add c.log le_rfl
    _ ≤ {a | s.1.seen.plans a ≠ none}.encard := Set.encard_le_encard fun b hb => c.turn b (hb.elim (· ▸ h.1.1) (c.settled b))
    _ ≤ _ := c.plans.trans (Nat.cast_le.2 c.tries)
  exact Nat.cast_le.1 this
theorem Counted.step (k : Public) (x : Ask p) {s : Logged p} (c : Counted N s) : ∀ r ∈ (mid N g k x s).support, Counted N r.2 := by
  intro r hr
  by_cases h : s.1.seen.Allows N x
  swap
  · cases x with
    | key => exact (h trivial).elim
    | settle a msg => rcases mid_settle N g k a msg s r hr with e | e; exacts [e ▸ c, (h e.1).elim]
    | _ =>
      change r ∈ (plainStep N k _ s).support at hr
      rw [plainStep_no N k h, PMF.mem_support_pure_iff] at hr; rw [hr]; exact c
  have e := mid_seen N g k h r hr
  cases x with
  | key => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨c.1, c.2, c.3, c.4, c.5⟩
  | settle a msg =>
    rcases mid_settle N g k a msg s r hr with e | ⟨-, w, e⟩ <;> rw [e]
    · exact c
    · refine ⟨c.1, c.2, ?_, fun b hb => hb.elim (· ▸ h.1.1) (c.settled b), c.5⟩
      show ((s.2.length + 1 : ℕ) : ℕ∞) ≤ (insert a s.1.seen.settled).encard
      rw [Set.encard_insert_of_notMem h.2.1, Nat.cast_succ]; exact add_le_add c.log le_rfl
  | round a J υ v =>
    rcases mid_round N g k a J υ v s r hr with e | ⟨-, e', w, e⟩ <;> rw [e]
    · exact c
    · refine ⟨c.1, c.2, c.3, fun b hb => ?_, fun b hb => ?_⟩ <;> by_cases b' : b = a
      · simp [Seen.note, b']
      · simpa [Seen.note, b'] using c.settled b hb
      · exact b' ▸ e'
      · exact c.turn b (by simpa [Seen.note, b'] using hb)
  | start a π =>
    have q := mid_quiet N g k (x := .start a π) id s r hr
    refine ⟨?_, ?_, by rw [q.log, q.settled]; exact c.3, by rw [q.settled, q.turn]; exact c.4, fun b hb => ?_⟩
    · rw [e]
      refine (Set.encard_le_encard (t := insert a {a | s.1.seen.plans a ≠ none}) fun b hb => ?_).trans
        ((Set.encard_insert_le ..).trans ?_)
      · by_cases b' : b = a
        · exact .inl b'
        · exact .inr (by simpa [Seen.note, b'] using hb)
      · show _ ≤ ((s.1.seen.tries + 1 : ℕ) : ℕ∞)
        rw [Nat.cast_succ]; exact add_le_add c.plans le_rfl
    · rw [e]; exact h.2.1
    · rw [q.turn] at hb; rw [e]
      by_cases b' : b = a
      · simp [Seen.note, b']
      · simpa [Seen.note, b'] using c.turn b hb
  | truth a v =>
    have q := mid_quiet N g k (x := .truth a v) id s r hr
    have e' : r.2.1.seen.plans = s.1.seen.plans ∧ r.2.1.seen.tries = s.1.seen.tries := by
      rw [e]; simp only [Seen.note]; split_ifs <;> exact ⟨rfl, rfl⟩
    exact ⟨by rw [e'.1, e'.2]; exact c.1, e'.2 ▸ c.2, by rw [q.log, q.settled]; exact c.3, by rw [q.settled, q.turn]; exact c.4,
      by rw [q.turn, e'.1]; exact c.5⟩
  | _ =>
    have q := (mid_quiet N g k (by exact id) s r hr).log
    exact ⟨by rw [e]; exact c.1, by rw [e]; exact c.2, by rw [e, q]; exact c.3, by rw [e]; exact c.4, by rw [e]; exact c.5⟩

end MoulinCores.Hash
