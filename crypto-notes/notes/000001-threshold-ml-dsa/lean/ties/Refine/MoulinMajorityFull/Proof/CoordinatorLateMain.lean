import Refine.MoulinMajorityFull.Proof.CoordinatorLateLand
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Counts lively late_fly late_done late_fail flown fitted_words wordsOf pointsAt gather_congr)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {O α β γ δ : Type}

inductive Pair (t : MoulinMajority.Task G) (w : Prop) (E : Option γ → δ → Prop) : ℕ → PostCommit G γ → PostCommit G δ → Prop
  | ask {e x k k'} : (∀ y, Pair t w E e (k y) (k' y)) → Pair t w E e (.ask x k) (.ask x k')
  | send {e s k k'} : e ≤ 4 ∨ e = 17 ∨ e = 18 → s.echo ≠ ∅ → (s.spread ↔ e = 1 ∨ e = 17) → (e = 0 → ¬ s.lists) → (e = 3 → ∃ y, s.step = .testValue y) →
      (∀ r l, (s.lists → (fit G.point t.parties t.f l).isSome) → Pair t w E (e + 1) (k r l) (k' r l)) → Pair t w E e (.send s k) (.send s k')
  | last {s k k'} : w → s.echo = ∅ → Pair t w E 5 (.send s k) (.send s k')
  | done {e b b'} : e ≠ 2 → e ≠ 18 → E (some b) b' → Pair t w E e (.done b) (.done b')
  | fail {e b'} : e ≠ 2 → e ≠ 18 → E none b' → Pair t w E e .fail (.done b')
structure At (t : MoulinMajority.Task G) (i : Party G) (e : ℕ) (D : RunState G) : Prop where
  (t : D.l.task = t) (party : D.l.party = i) (counts : ∃ n, Counts D.l e n) (n : 17 ≤ D.l.n) (due : D.due ≠ none → e = 2 ∨ e = 18)
  (start : D.l.attempts = 0 → D.l.start = 0) (plain : D.l.task.slots = 0)
  (small : D.l.attempts ≤ 32 ∧ (4 ≤ e → e ≤ 5 → D.l.live ≤ 32) ∧ (e = 5 → D.l.taken ≤ 32))
def stagedBy (l : Link G) (kept : Bool) : ℕ := l.n - l.start + if kept ∧ l.attempts = 0 then 1 else 0
structure Frame (k : Kit G) (T U t : MoulinMajority.Task G) (i : Party G) (past₀ : List Bytes) : Prop where
  (whole : Sited k U i) (signers : t = U.afterCommit) (stage : ∀ n, past₀.length ≤ n → stage T n = t)
theorem Frame.indexed {k : Kit G} {T U t : MoulinMajority.Task G} {i past₀} (h : Frame k T U t i past₀) : Indexed k t i := h.signers ▸ h.whole.after
def Fuel (e n : ℕ) : Prop := (e ≤ 5 → 6 ≤ n + e) ∧ (17 ≤ e → 19 ≤ n + e)

variable (X : Tables) (K : Kem) (out : Turn → Session G → Option O) (T U t : MoulinMajority.Task G) (i : Party G) (w : Prop) (E : Option γ → δ → Prop)
  (fin : Last δ × RunState G → Prg (Ended G)) (f : RoundsEnd G O → Host G α) (g : Finding G ⊕ Option γ × Link G × (Party G → ℕ) → ByteBlame.Coordinator G β)
  (Q : List Point → α → β → Prop) (log₀ : List Point) (past₀ : List Bytes)
structure Exits : Prop where
  found : ∀ log y z c past, log₀ <:+ log → past₀ <+: past → y.As U.f (partiesFor U z) z → Trk X log (f (.inl y, c, past)) (g (.inl z)) Q
  done : ∀ log o b e D s F v c past n, log₀ <:+ log → past₀ <+: past → E o b → At t i e D → D.due = none → Calm t U s → Sends t s F v past →
    Rest X s.job.run (tapeOf s F) (fin (.done b, D)) → Trk X log (landed K out T i n s F c past f)
      (Road.lastReply U.partyList o D.l v (fun j => .reply (c j) v.common (v.own j)) c >>= g) Q
  last : ∀ log z D s F l c past n, w → log₀ <:+ log → past₀ <+: past → Calm t U s → s.last = true → s.opened ≠ 0 →
    Rest X s.job.run (tapeOf s F) (fin (.last z, D)) → Trk X log (landed K out T i n s F c past f) (g (.inr (none, l, c))) Q
def Lands (e : ℕ) (p : PostCommit G γ) (p' : PostCommit G δ) : Prop := ∀ log D s F v c past n, log₀ <:+ log → past₀ <+: past → At t i e D → Fuel e n →
  Calm t U s → Sends t s F v past → s.opened = stagedBy D.l D.kept → Rest X s.job.run (tapeOf s F) ((lateP role 0 serve p').run D >>= fin) →
  Trk X log (landed K out T i n s F c past f)
    (ByteBlame.coordAfterCommit U.partyList p D.l v (fun j => .reply (c j) v.common (v.own j)) false false c D.due >>= g) Q
def onRound (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G δ) : Last (Broadcast G × (Party G → Vals)) → AtRunState G (Last δ)
  | .last m => pure (.last m)
  | .done (r, l) => do RunState.after s.lists s.spread; lateP role 0 serve (k r l)
theorem lateP_send (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G δ) :
    lateP role 0 serve (.send s k) = RunState.oneRound s.spread s.step >>= onRound s k := by
  rw [lateP, runState_send]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨r, l⟩ | m <;> rfl
theorem rest_ask {X : Tables} {ε : Type} {p : Prg ε} {τ x} {k : x.Ans → PostCommit G δ} {D D' y} {w : Last δ × RunState G → Prg ε}
    (h : Rest X p τ ((lateP role 0 serve (.ask x k)).run D >>= w)) (u : Computes X ((serve x).run D) (y, D')) :
    Rest X p τ ((lateP role 0 serve (k y)).run D' >>= w) := Rest.step (f := fun y => lateP role 0 serve (k y)) h u
def boardOf (l : Link G) (kept : Bool) : Board G := ⟨l.fields, stagedBy l kept, [], l.attempts ≠ 0 ∧ l.n - l.start = 5, false, [], [], kept⟩
variable {X K out T U t i w E fin f g Q log₀ past₀} {e : ℕ} {D : RunState G}
theorem At.boarding (h : At t i e D) : Computes X D.boarding (boardOf D.l D.kept) := by
  have n := h.n
  have w : Computes X D.word [] := by
    unfold RunState.word
    dsimp only
    have := h.plain
    split_ifs <;> first | omega | exact computes_pure _
  have := w.map fun w => (⟨D.l.fields, stagedBy D.l D.kept, w, D.l.attempts ≠ 0 ∧ D.l.n - D.l.start = 5, false, [], [], D.kept⟩ : Board G)
  unfold RunState.boarding
  simp only [h.plain, if_true, true_or,
    show decide (D.l.attempts = 0 ∧ D.l.n < 16) = false from decide_eq_false (by omega)]
  exact this
theorem lively_gv (D : RunState G) (y) : (D.lively (.testValue y)).l.live ≤ 32 := List.countP_le_length.trans (by simp)
theorem At.lively (h : At t i e D) (step) : At t i e (D.lively step) := ⟨h.t, h.party, h.counts, h.n, h.due, h.start, h.plain, h.small.1,
  fun a b => by cases step <;> first | exact lively_gv .. | exact h.small.2.1 a b, h.small.2.2⟩
theorem At.number (h : At t i e D) : D.l.n - D.l.start = e := by
  obtain ⟨n, ⟨a, b, -⟩ | ⟨-, b, -⟩⟩ := h.counts
  · rw [h.start a, b]; rfl
  · omega
theorem At.last (h : At t i e D) : (boardOf D.l D.kept).last = decide (e = 5) := by
  have := h.number
  obtain ⟨n, ⟨a, b, c, -⟩ | ⟨a, -⟩⟩ := h.counts <;> simp only [boardOf, this, a, ne_eq, not_true, false_and, not_false_iff, true_and]
  exact (decide_eq_false (by omega)).symm
theorem At.on (h : At t i e D) (hb : Batch t) (k0 : t.slots = 0) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) :
    (boardOf D.l D.kept).On D.l ∧ (∃ j ∈ D.l.task.parties, (boardOf D.l D.kept).Awaits D.l.task j) ∧ Road.WordFits D.l [] := by
  obtain ⟨n, c⟩ := h.counts
  obtain ⟨j, hj⟩ : D.l.task.parties.Nonempty := h.t ▸ hb.1.2.1
  rcases kinds (h.t ▸ hb) (h.t ▸ k0) c he with ⟨-, w, y, F⟩ | ⟨-, -, w, y, F, -⟩ | ⟨-, y, F⟩
  all_goals
    refine ⟨⟨rfl, fun j f m => ?_⟩, ⟨j, hj, by rw [Board.Awaits, boardOf, F]; exact ⟨_, List.mem_singleton_self _, mem_olds.2 hj⟩⟩, by simp [F], by simp [F], by simp [F]⟩
    rw [F, List.mem_singleton] at m; subst m; rfl
theorem At.sound (h : At t i e D) (hb : Batch t) (k0 : t.slots = 0) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) (live : e = 3 → D.l.live ≤ 32) : (boardOf D.l D.kept).Sound t := by
  obtain ⟨⟨-, form⟩, aw, wf⟩ := h.on hb k0 he
  have num := h.number
  obtain ⟨a, b, c⟩ := h.small
  let l : Link G := { D.l with live := if 3 ≤ e ∧ e ≤ 5 then D.l.live else 0, taken := if e = 5 then D.l.taken else 0 }
  have F : l.fields = D.l.fields := by
    show (if D.l.attempts = 0 then _ else (onlineRounds D.l.task D.l.attempts l.live l.taken).getD (D.l.n - D.l.start) []) = if D.l.attempts = 0 then _ else _
    split_ifs with z
    · rfl
    · rw [num]
      obtain ⟨n, ⟨u, -⟩ | ⟨-, -, u, -⟩⟩ := h.counts
      · exact (z u).elim
      · obtain rfl | rfl | rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
        all_goals rfl
  refine ⟨by show stagedBy _ _ < 32; unfold stagedBy; split_ifs <;> omega, h.t ▸ aw, l, h.t, ⟨F.symm, fun j f m => form j f (F ▸ m)⟩, ?_, a, ?_, ?_, fun m _ u => nomatch unpacked h.plain _ u⟩
  · unfold Road.WordFits; rw [F]; exact wf
  · show (if _ then _ else _) ≤ _; split_ifs <;> omega
  · show (if _ then _ else _) ≤ _; split_ifs <;> omega
theorem after_late (h : ¬ (D.l.attempts = 0 ∧ D.l.n ≤ if D.l.task.slots = 0 then 17 else 18)) (lists spread : Bool) {ε ζ : Type} (u : Unit → AtRunState G ε) (w' : ε × RunState G → Prg ζ) :
    ((RunState.after lists spread >>= u).run D >>= w') =
      let t := D.l.task; let names := t.partyList.filter fun j => ∃ d ∈ D.due, D.shares j ≠ codeword t.f d (G.point j)
      if names ≠ [] then found { blamed := names.map G.point } else
      (if lists then fit G.point t.parties t.f D.shares else some 0).elim (found (columns t D.form D.shares)) fun f =>
        (u ()).run { D with l := { D.l with taken := (List.range D.l.live).countP fun n => (f 0 n).1 = 1 }, opened := f 0
                            due := if spread then f 0 else none } >>= w' := by
  simp only [RunState.after, LawfulMonad.bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, if_neg h]
  generalize (if lists then fit G.point D.l.task.parties D.l.task.f D.shares else some 0) = o
  generalize List.filter _ _ = names
  by_cases a : names ≠ []
  · rw [if_pos a, if_pos a]; rfl
  · rw [if_neg a, if_neg a]; cases o <;> rfl
end Refine.MoulinMajorityFull.Coordinator.Committed
