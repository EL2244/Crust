import Refine.ChainRelay.Proof.CalmEvents
/-! The counts and facts that a run keeps, and the steps that touch no credit. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} {E E' : List Event} {an an' ak ak' : ℕ → ℕ} {out : List Action} {B : List Bill} {s t : State} {now : ℕ}

def isFill (a : Action) : Bool := match a with | .send _ m => Tagged 0x82 [] m | _ => false
/-- One if p may still ask for the digest d. -/
def spare (l : List Kept) (p : ℕ) (d : Bytes) : ℕ := if l.any fun k => k.digest = d ∧ p ∉ k.taken then 1 else 0
def replies (l : List Action) (w : List Waiting) (p : ℕ) : ℕ :=
  l.countP (Action.sendsTo p 0x82 []) + l.countP (Action.sendsTo p 0x83 []) + w.countP (·.peer = p)
def paid (B : List Bill) (p : ℕ) : ℕ := ((B.filter fun b => b.peer = p ∧ b.paid).map (·.amount)).sum
def Fair (C : Conf) (E : List Event) (b : Bill) : Prop :=
  (∃ t m k, Sent C E t m k ∧ k.digest = b.digest ∧ after t C.hold ≤ b.now) ∧ (b.paid ∨ C.share = none ∨ b.repeated) ∧
    b.price ≤ ((List.range C.n).countP fun q => q ≠ b.peer ∧ E.any (·.names C q b.slot)) - C.faults
def Known (C : Conf) (E : List Event) (k : Kept) : Prop :=
  (∃ m j, Sent C E k.first m j ∧ j.digest = k.digest ∧ j.length = k.length) ∧ Tagged 0x80 k.digest k.announce ∧
    ∀ q ∈ k.heard, E.any (·.names C q k.slot)
def Named (C : Conf) (E : List Event) (c : Card) : Prop :=
  (∃ f, C.layout.shape f = some c.2.2.2) ∧ c.2.2.1.length = C.size ∧ E.any (·.names C c.2.1 c.1)

/-- After the events E, with an p announcements and ak p asks from p, the earlier actions out and the bills B. -/
structure Good (C : Conf) (E : List Event) (an ak : ℕ → ℕ) (out : List Action) (B : List Bill) (s : State) : Prop where
  fills : ∀ p d, d.length = C.size → (out ++ s.actions).countP (Action.sendsTo p 0x82 d) +
    s.waiting.countP (fun w => w.peer = p ∧ w.digest = d) + spare s.kept p d ≤ (out ++ s.actions).countP (Action.announces d)
  asks : ∀ p, asks p out + pot s p ≤ an p
  replies : ∀ p, replies (out ++ s.actions) s.waiting p ≤ ak p
  named : ∀ c ∈ cards s.wants, Named C E c
  short : ∀ m, (∀ f, ∀ sh ∈ C.layout.shape f, sh.signers.length ≤ m) → ∀ p a, .send p a ∈ out ++ s.actions →
    Tagged 0x81 [] a → a.length ≤ 17 + C.size + (m + 7) / 8 + 8 * m
  kept : ∀ k ∈ s.kept, Known C E k
  waits : ∀ w ∈ s.waiting, ∃ t m j, Sent C E t m j ∧ j.digest = w.digest ∧ after t C.hold ≤ w.ready
  sent : (out ++ s.actions).filter isFill = B.map fun b => .send b.peer b.message
  fair : ∀ b ∈ B, Fair C E b
  cycles : B.Pairwise (fun a b => a.peer = b.peer → a.cycle < b.cycle ∨ top ≤ b.cycle) ∧
    ∀ b ∈ B, plus b.cycle 1 ≤ (s.peer b.peer).cycle
  credit : ∀ share len, C.share = some share → (∀ t m k, Sent C E t m k → k.length ≤ len) →
    (∀ p, paid B p + min (s.peer p).credit ((C.n - 1 - C.faults) * len) ≤ (C.n - 1 - C.faults) * len + (s.peer p).mark) ∧
      s.earned ≤ share * len * (out ++ s.actions).countP (Action.announces [])

theorem Sent.mono (h : E ⊆ E') {t m k} (a : Sent C E t m k) : Sent C E' t m k := ⟨h a.1, a.2⟩
theorem any_mono (h : E ⊆ E') {f : Event → Bool} (a : E.any f) : E'.any f :=
  let ⟨e, he, c⟩ := List.any_eq_true.1 a; List.any_eq_true.2 ⟨e, h he, c⟩
theorem Good.mono (g : Good C E an ak out B s) (h : E ⊆ E') (h1 : ∀ p, an p ≤ an' p) (h2 : ∀ p, ak p ≤ ak' p) :
    Good C E' an' ak' out B s := by
  refine ⟨g.fills, fun p => (g.asks p).trans (h1 p), fun p => (g.replies p).trans (h2 p), ?_, g.short, ?_, ?_, g.sent, ?_,
    g.cycles, fun share len a b => g.credit share len a fun t m k c => b t m k (Sent.mono h c)⟩
  · exact fun c hc => let ⟨a, b, d⟩ := g.named c hc; ⟨a, b, any_mono h d⟩
  · exact fun k hk => let ⟨⟨m, j, a, b⟩, c, d⟩ := g.kept k hk; ⟨⟨m, j, Sent.mono h a, b⟩, c, fun q hq => any_mono h (d q hq)⟩
  · exact fun w hw => let ⟨t, m, j, a, b⟩ := g.waits w hw; ⟨t, m, j, Sent.mono h a, b⟩
  · intro b hb
    obtain ⟨⟨t, m, j, a, a'⟩, c, d⟩ := g.fair b hb
    refine ⟨⟨t, m, j, Sent.mono h a, a'⟩, c, d.trans (Nat.sub_le_sub_right (List.countP_mono_left fun q _ hq => ?_) _)⟩
    simp only [decide_eq_true_eq] at hq ⊢
    exact ⟨hq.1, any_mono h hq.2⟩
theorem Good.take (g : Good C E an ak out B s) : Good C E an ak (out ++ s.actions) B { s with actions := [] } :=
  { g with
    fills := by simpa using g.fills
    asks := fun p => by have := g.asks p; simp only [Tally.asks, pot, List.countP_append, List.countP_nil] at *; omega
    replies := by simpa using g.replies
    short := by simpa using g.short
    sent := by simpa using g.sent
    credit := by simpa [State.peer] using g.credit }
theorem Good.tight (g : Good C E an ak out B s) : Good C E an (Tally.replies (out ++ s.actions) s.waiting) out B s :=
  { g with replies := fun _ => le_rfl }

theorem tagged_nil {a : ℕ} {d m : Bytes} (h : Tagged a d m) : Tagged a [] m := by
  cases m with
  | nil => simp [Tagged] at h
  | cons x m => simp only [Tagged, List.isPrefixOf, Bool.and_eq_true] at h ⊢; exact ⟨h.1, by simp⟩
theorem plain_not {a : Action} (h : plain a) (p : ℕ) (d : Bytes) :
    ¬a.sendsTo p 0x82 d ∧ ¬a.sendsTo p 0x83 d ∧ ¬a.announces d ∧ ¬isFill a := by
  cases a with
  | send q m =>
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Action.sendsTo, Action.announces, isFill, decide_eq_true_eq, h.1]
    exact ⟨fun c => by simp [tagged_nil c.2] at h, fun c => by simp [tagged_nil c.2] at h, by simp, by simp⟩
  | broadcast m => simp [plain] at h
  | _ => simp [Action.sendsTo, Action.announces, isFill]
theorem spare_le {l m : List Kept} {p : ℕ} {d : Bytes}
    (h : ∀ k ∈ l, k.digest = d → p ∉ k.taken → ∃ j ∈ m, j.digest = d ∧ p ∉ j.taken) : spare l p d ≤ spare m p d := by
  unfold spare; split_ifs with a b
  · rfl
  · obtain ⟨k, hk, c⟩ := List.any_eq_true.1 a
    obtain ⟨j, hj, e⟩ := h k hk (of_decide_eq_true c).1 (of_decide_eq_true c).2
    exact absurd (List.any_eq_true.2 ⟨j, hj, decide_eq_true e⟩) b
  all_goals simp

theorem Good.quiet (g : Good C E an ak out B s) (q : Quiet s t) : Good C E an ak out B t := by
  obtain ⟨a, e, h⟩ := q.actions
  have z : ∀ {f : Action → Bool}, (∀ x ∈ a, ¬f x) → (out ++ t.actions).countP f = (out ++ s.actions).countP f := fun c => by
    rw [e, ← List.append_assoc, List.countP_append, List.countP_eq_zero.2 c, Nat.add_zero]
  have m : ∀ p, (t.peer p).credit = (s.peer p).credit ∧ (t.peer p).mark = (s.peer p).mark ∧
      (t.peer p).cycle = (s.peer p).cycle := fun p => by simpa [purse] using q.money p
  refine ⟨fun p d hd => ?_, fun p => (Nat.add_le_add_left (q.down p) _).trans (g.asks p), fun p => ?_,
    fun c hc => g.named c (q.cards hc), fun n hn p x hx ht => ?_, fun k hk => g.kept k (q.kept hk),
    fun w hw => g.waits w (q.waiting.subset hw), ?_, g.fair, ⟨g.cycles.1, fun b hb => (m _).2.2 ▸ g.cycles.2 b hb⟩,
    fun share len a1 a2 => ?_⟩
  · rw [z fun x hx => (plain_not (h x hx) p d).1, z fun x hx => (plain_not (h x hx) p d).2.2.1]
    have := g.fills p d hd
    have := q.waiting.countP_le (p := fun w => w.peer = p ∧ w.digest = d)
    have : spare t.kept p d ≤ spare s.kept p d := spare_le fun k hk a b => ⟨k, q.kept hk, a, b⟩
    omega
  · have := g.replies p
    have := q.waiting.countP_le (p := fun w => w.peer = p)
    unfold Tally.replies at *
    rw [z fun x hx => (plain_not (h x hx) p []).1, z fun x hx => (plain_not (h x hx) p []).2.1]; omega
  · rcases List.mem_append.1 hx with c | c
    · exact g.short n hn p x (List.mem_append_left _ c) ht
    · rcases q.short p x c ht with c | ⟨y, hy, c⟩
      · exact g.short n hn p x (List.mem_append_right _ c) ht
      · obtain ⟨⟨f, hf⟩, b, -⟩ := g.named y hy
        have := hn f _ hf
        omega
  · rw [e, ← List.append_assoc, List.filter_append, g.sent, List.filter_eq_nil_iff.2 fun x hx => (plain_not (h x hx) 0 []).2.2.2,
      List.append_nil]
  · rw [z fun x hx => (plain_not (h x hx) 0 []).2.2.1, q.earned]
    exact ⟨fun p => by rw [(m p).1, (m p).2.1]; exact (g.credit share len a1 a2).1 p, (g.credit share len a1 a2).2⟩

end Refine.ChainRelay.Spec.Tally
