import Nilas.Proof.UFrame
import Nilas.Proof.Eval
/-! # What a move of the box's game keeps: each run's count, key and opened values, and the log -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {a : Rho × Mat}

/-- A run's step that keeps its count. -/
def KeepsC (P : Params) {IK α : Type} (r : Run IK P.b) (x : Result IK P.b α) : Prop := Keeps P r x ∧ x.2.count = r.count
theorem keepsC_open (S ds salt sum terms) (r : Run I.PK P.b) : Leaves (KeepsC P r) («open» P S ds salt sum terms r) := by
  refine Leaves.and (keeps_open S ds salt sum terms r) ?_
  unfold «open»
  refine leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ =>
    leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
theorem keepsC_commit (y op) (r : Run I.PK P.b) : Leaves (KeepsC P r) (commit P a y op r) := by
  refine Leaves.and (keeps_commit y op r) ?_
  unfold commit; split
  · split_ifs
    · exact leaves_seq _ fun _ => rfl
    · rfl
  · rfl
theorem keepsC_finish (ops) (r : Run I.PK P.b) : Leaves (KeepsC P r) (finish P a ops r) := by
  refine Leaves.and ((keeps_finish (a := a) ops r).mono fun _ h => h.1) ?_
  unfold finish; split
  · split_ifs
    · rfl
    · exact leaves_seq _ fun _ => by split_ifs <;> rfl
  · rfl
theorem keepsC_answer (n ops) (r : Run I.PK P.b) : Leaves (KeepsC P r) (answer P a n ops r) := by
  refine Leaves.and (keeps_answer n ops r) ?_
  unfold answer; split
  · exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => rfl) fun _ => rfl
  · rfl
/-- A Reveal keeps the count, or raises it by one for a run with a key. -/
theorem keeps_reveal' (n salt ds sum ctx M) (r : Run I.PK P.b) : Leaves (fun x => Keeps P r x ∧
    (x.2.count = r.count ∨ (x.2.count = r.count + 1 ∧ r.key ≠ none))) (reveal P a n salt ds sum ctx M r) := by
  refine Leaves.and (keeps_reveal n salt ds sum ctx M r) ?_
  unfold reveal; split
  next k t e hk ht he =>
    exact leaves_ite (fun _ => .inl rfl) fun _ => leaves_ite (fun _ => .inl rfl) fun _ => leaves_ite (fun _ => .inl rfl) fun _ =>
      leaves_ite (fun _ => .inl rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => .inr ⟨rfl, by simp [ht]⟩
  · exact .inl rfl

/-- What a move does to the game's state: keys stay, corrupt parties stay, no run is lost, a run's count rises only at its
Reveal, new runs come at an Offer, and the log grows only at a Reveal. -/
structure Moved (U : ℕ) (x : Move P I) (g g' : State P I) : Prop where
  keys : g'.keys = g.keys
  corrupt : ∀ p ∈ g.corrupt, p ∈ g'.corrupt
  next : g.next ≤ g'.next
  old : ∀ ℓ r, g.runs ℓ = some r → ∃ r', g'.runs ℓ = some r' ∧ r.Later r' ∧ (r.Good P → r'.Good P) ∧
    (r'.count = r.count ∨ (∃ n salt ds sum ctx M, x = .reveal ℓ n salt ds sum ctx M) ∧ r'.count = r.count + 1 ∧ r.key ≠ none)
  new : ∀ ℓ r', g'.runs ℓ = some r' → g.runs ℓ = none → ℓ = g.next ∧ ℓ < U ∧ ℓ < g'.next ∧ r'.count = 0 ∧ r'.key = none ∧
    r'.Good P
  log : g'.log = g.log ∨ (∃ ℓ n salt ds sum ctx M, x = .reveal ℓ n salt ds sum ctx M) ∧ ∃ e, g'.log = e :: g.log
  hit : ∀ p, x = .corrupt p → (g.keys[p]?).isSome → p ∈ g'.corrupt
theorem Moved.refl (x : Move P I) (hx : ∀ p, x ≠ .corrupt p) (g : State P I) : Moved U x g g :=
  ⟨rfl, fun _ h => h, le_rfl, fun _ r h => ⟨r, h, .refl r, id, .inl rfl⟩, fun _ _ h h' => (by cases h.symm.trans h'),
    .inl rfl, fun p e => (hx p e).elim⟩
theorem moved_put {β : Type} (x : Move P I) (hx : ∀ p, x ≠ .corrupt p) {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) {r'' : Except Abort β} (k : KeepsC P r (r'', r'))
    (log) (hl : log = g.log) : Moved U x g { g with runs := update g.runs ℓ (some r'), log := log } := by
  subst hl
  refine ⟨rfl, fun _ h => h, le_rfl, fun m q hq => ?_, fun m q hq hn => ?_, .inl rfl, fun p e => (hx p e).elim⟩
  · by_cases c : m = ℓ
    · subst c; cases e.symm.trans hq; exact ⟨r', update_self .., k.1.1, k.1.2, .inl k.2⟩
    · exact ⟨q, (update_of_ne c ..).trans hq, .refl q, id, .inl rfl⟩
  · by_cases c : m = ℓ
    · subst c; cases e.symm.trans hn
    · cases ((update_of_ne c ..).symm.trans hq).symm.trans hn
theorem moved_onRun {α : Type} (x : Move P I) (hx : ∀ p, x ≠ .corrupt p) (ℓ : ℕ) (g : State P I)
    {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} (h : ∀ r, Leaves (KeepsC P r) (f r)) :
    Leaves (fun y => Moved U x g y.2) (onRun P I ℓ g f) := by
  unfold onRun
  split
  next r e =>
    split_ifs
    · exact Moved.refl x hx g
    · exact Leaves.bind (leaves_via (h r) _) fun y k => moved_put x hx e k _ rfl
  · exact Moved.refl x hx g


/-- Only shown values changed: each run stays with its count, key and opened values. -/
structure Shown (g g' : State P I) : Prop where
  same : g' = { g with runs := g'.runs }
  none : ∀ ℓ, g.runs ℓ = none → g'.runs ℓ = none
  old : ∀ ℓ r, g.runs ℓ = some r → ∃ r', g'.runs ℓ = some r' ∧ r.Later r' ∧ (r.Good P → r'.Good P) ∧ r'.count = r.count ∧
    r'.key = r.key
theorem Shown.refl (g : State P I) : Shown g g := ⟨rfl, fun _ h => h, fun _ r h => ⟨r, h, .refl r, id, rfl, rfl⟩⟩
theorem Shown.trans {g g' g'' : State P I} (h : Shown g g') (h' : Shown g' g'') : Shown g g'' := by
  refine ⟨?_, fun ℓ e => h'.none ℓ (h.none ℓ e), fun ℓ r e => ?_⟩
  · rw [h'.same, h.same]
  · obtain ⟨q, hq, l, gd, c⟩ := h.old ℓ r e
    obtain ⟨q', hq', l', gd', c'⟩ := h'.old ℓ q hq
    exact ⟨q', hq', ⟨l'.p.trans l.p, l'.L.trans l.L, l'.h.trans l.h, l'.i.trans l.i, fun o ho => l'.opened o (l.opened o ho),
      fun t ht => l'.key t (l.key t ht)⟩, gd' ∘ gd, c'.1.trans c.1, c'.2.trans c.2⟩
theorem shown_put {g : State P I} {ℓ r} (e : g.runs ℓ = some r) (r' : Run I.PK P.b) (l : r.Later r') (gd : r.Good P → r'.Good P)
    (c : r'.count = r.count) (ck : r'.key = r.key) : Shown g { g with runs := update g.runs ℓ (some r') } := by
  refine ⟨rfl, fun m hm => ?_, fun m q hq => ?_⟩
  · by_cases c' : m = ℓ
    · subst c'; cases e.symm.trans hm
    · exact (update_of_ne c' ..).trans hm
  · by_cases c' : m = ℓ
    · subst c'; cases e.symm.trans hq; exact ⟨r', update_self .., l, gd, c, ck⟩
    · exact ⟨q, (update_of_ne c' ..).trans hq, .refl q, id, rfl, rfl⟩
theorem Moved.of_shown {x : Move P I} {g g' g'' : State P I} (sh : Shown g g') (h : Moved U x g' g'') : Moved U x g g'' := by
  have k : g'.keys = g.keys := by rw [sh.same]
  have c : g'.corrupt = g.corrupt := by rw [sh.same]
  have n : g'.next = g.next := by rw [sh.same]
  have lg : g'.log = g.log := by rw [sh.same]
  refine ⟨h.keys.trans k, fun p m => h.corrupt p (c ▸ m), n ▸ h.next, fun ℓ r e => ?_, fun ℓ r' e e' => n ▸ h.new ℓ r' e (sh.none ℓ e'),
    lg ▸ h.log, fun p e hk => h.hit p e (k ▸ hk)⟩
  obtain ⟨q, hq, l, gd, cq, ck⟩ := sh.old ℓ r e
  obtain ⟨q', hq', l', gd', cq'⟩ := h.old ℓ q hq
  refine ⟨q', hq', ⟨l'.p.trans l.p, l'.L.trans l.L, l'.h.trans l.h, l'.i.trans l.i, fun o ho => l'.opened o (l.opened o ho),
    fun t ht => l'.key t (l.key t ht)⟩, gd' ∘ gd, ?_⟩
  rcases cq' with cq' | ⟨x', cq', kn⟩
  · exact .inl (cq'.trans cq)
  · exact .inr ⟨x', cq'.trans (congrArg (· + 1) cq), ck ▸ kn⟩

/-- The game's own moves that `boxHost` passes to `plain`. -/
def Plainly : Move P I → Prop | .finish .. => True | .answer .. => True | .other .. => True | .corrupt _ => True | _ => False
theorem moved_host (a : Rho × Mat) (x : Move P I) (hx : Plainly x) (g : State P I) :
    Leaves (fun y => Moved U x g y.2) (Nilas.host P I a x g) := by
  cases x with
  | finish ℓ ops =>
    refine Leaves.bind (moved_onRun (U := U) (.finish ℓ ops) (fun _ h => by cases h) ℓ g (keepsC_finish ops)) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | answer ℓ n ops => exact moved_onRun (.answer ℓ n ops) (fun _ h => by cases h) ℓ g (keepsC_answer n ops)
  | other p ctx M =>
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => Moved.refl (.other p ctx M) (fun _ h => by cases h) g) _)) fun _ => Moved.refl (.other p ctx M) (fun _ h => by cases h) g
    · exact Moved.refl (.other p ctx M) (fun _ h => by cases h) g
  | corrupt p =>
    simp only [Nilas.host]
    split
    · exact ⟨rfl, fun _ h => List.mem_cons_of_mem _ h, le_rfl, fun _ r h => ⟨r, h, .refl r, id, .inl rfl⟩,
        fun _ _ h h' => (by cases h.symm.trans h'), .inl rfl, fun q e _ => by cases e; exact List.mem_cons_self⟩
    next e => exact ⟨rfl, fun _ h => h, le_rfl, fun _ r h => ⟨r, h, .refl r, id, .inl rfl⟩,
        fun _ _ h h' => (by cases h.symm.trans h'), .inl rfl, fun q c k => by cases c; rw [e] at k; cases k⟩
  | _ => exact hx.elim
theorem moved_plain (x : Move P I) (hx : Plainly x) (s : Held P I) :
    Leaves (fun y => y.2.1 = s.1 ∧ Moved U x s.2 y.2.2) (Steps.plain P I U x s) :=
  leaves_via (Leaves.map _ (leaves_via ((moved_host s.1.1 x hx s.2).mono fun _ h => ⟨rfl, h⟩) _)) _

theorem leaves_commitAt (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b) :
    Leaves (fun c : Option (Dig × x.Pd P.b) => c.isSome → ℓ < U) (commitAt P I U ℓ k x p f) := by
  unfold commitAt
  split
  next h e => exact fun _ _ => (by unfold handle at e; split_ifs at e with c; exact c.1)
  · exact fun c => by cases c
theorem shown_showShare (ℓ : ℕ) {s : Held P I} {r q : Run I.PK P.b} (e : s.2.runs ℓ = some r) (l : r.Later q) (gd : r.Good P → q.Good P)
    (c : q.count = r.count) (ck : q.key = r.key) :
    Leaves (fun y => y.2.1 = s.1 ∧ Shown s.2 y.2.2) (showShareBox P I U ℓ q s) :=
  leaves_seq _ fun _ => ⟨rfl, shown_put e _ ⟨l.p, l.L, l.h, l.i, l.opened, l.key⟩ (fun G => gd G) c ck⟩
theorem shown_showRun (s : Held P I) (ℓ : ℕ) : Leaves (fun y => y.1 = s.1 ∧ Shown s.2 y.2) (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · exact ⟨rfl, .refl _⟩
  next r e =>
  split
  · exact Leaves.map _ (leaves_seq _ fun _ => ⟨rfl, shown_put e _ ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩
      (fun G => ⟨G.1, G.2.1, G.2.2⟩) rfl rfl⟩)
  · have fold : ∀ (l : List ℕ) (t : Held P I), t.1 = s.1 → Shown s.2 t.2 → Leaves (fun y => y.1 = s.1 ∧ Shown s.2 y.2)
        (l.foldlM (fun s k => match s.2.runs ℓ with
          | some r => match r.nonces k with
            | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
            | none => pure s
          | none => pure s) t) := by
      intro l
      induction l with
      | nil => exact fun t h1 h2 => ⟨h1, h2⟩
      | cons k l ih =>
        intro t h1 h2
        refine Leaves.bind (P := fun y => y.1 = s.1 ∧ Shown s.2 y.2) ?_ fun y hy => ih y hy.1 hy.2
        dsimp only
        split
        next q eq =>
          split
          · split_ifs
            · exact ⟨h1, h2⟩
            · exact Leaves.map _ (leaves_seq _ fun _ => ⟨h1, h2.trans (shown_put eq _ ⟨rfl, rfl, rfl, rfl, fun _ h => h,
                fun _ h => h⟩ (fun G => ⟨G.1, G.2.1, G.2.2⟩) rfl rfl)⟩)
          · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
    exact fold _ s rfl (.refl _)

/-- **What each move of the box's game does.** -/
theorem moved_boxHost (x : Move P I) (s : Held P I) (hg : ∀ ℓ r, s.2.runs ℓ = some r → ℓ < s.2.next) :
    Leaves (fun y => y.2.1 = s.1 ∧ Moved U x s.2 y.2.2) (boxHost P I U x s) := by
  have put {ℓ r} (e : s.2.runs ℓ = some r) (q : Run I.PK P.b) (l : r.Later q) (gd : r.Good P → q.Good P) (c : q.count = r.count)
      (hx : ∀ p, x ≠ .corrupt p) : (s.put ℓ q).1 = s.1 ∧ Moved U x s.2 (s.put ℓ q).2 :=
    ⟨rfl, moved_put (r'' := Except.ok ()) x hx e ⟨⟨l, gd⟩, c⟩ _ rfl⟩
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩) _)
  | offer p L i =>
    simp only [boxHost]
    split
    next k ek =>
      refine leaves_ite (fun c => leaves_seq _ fun h => Leaves.bind (leaves_commitAt (U := U) _ _ _ _ _) fun v hv => ?_)
        fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
      split
      next v =>
        refine ⟨rfl, rfl, fun _ h => h, Nat.le_succ _, fun m q hq => ?_, fun m q hq hn => ?_, .inl rfl, fun _ h => by cases h⟩
        · have := hg m q hq
          exact ⟨q, (update_of_ne this.ne ..).trans hq, .refl q, id, .inl rfl⟩
        · by_cases e : m = s.2.next
          · subst e
            simp only [update_self, Option.some.injEq] at hq
            subst hq
            exact ⟨rfl, hv rfl, Nat.lt_succ_self _, rfl, rfl, c.2.1, c.2.2.1, fun o ho => by cases ho⟩
          · cases ((update_of_ne e ..).symm.trans hq).symm.trans hn
      · exact ⟨rfl, rfl, fun _ h => h, Nat.le_succ _, fun _ r h => ⟨r, h, .refl r, id, .inl rfl⟩,
          fun _ _ h h' => (by cases h.symm.trans h'), .inl rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩) fun _ =>
        Leaves.bind (leaves_via (keepsC_open S ds salt sum terms r) _) fun y k => ?_
      split
      · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ =>
          put e _ ⟨k.1.1.p, k.1.1.L, k.1.1.h, k.1.1.i, k.1.1.opened, k.1.1.key⟩ (fun G => ⟨(k.1.2 G).1, (k.1.2 G).2.1, (k.1.2 G).2.2⟩)
            k.2 (fun _ h => by cases h))
      · exact put e _ k.1.1 k.1.2 k.2 (fun _ h => by cases h)
    · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
  | commit ℓ =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩) fun _ => ?_
      split
      · refine leaves_ite (fun _ => leaves_seq _ fun c => ?_) fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
        split
        · exact put e _ ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩ (fun G => ⟨G.1, G.2.1, G.2.2⟩) rfl (fun _ h => by cases h)
        · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
      · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
    · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩) fun _ =>
        Leaves.bind (leaves_via (keeps_reveal' (a := s.1.1) n salt ds sum ctx M r) _) fun y k => ?_
      have mv (log : List (ℕ × Vouch × Bytes)) (hl : log = s.2.log ∨ ∃ en, log = en :: s.2.log) (q : Run I.PK P.b)
          (l : y.2.Later q) (gd : y.2.Good P → q.Good P) (c : q.count = y.2.count) :
          Moved U (.reveal ℓ n salt ds sum ctx M) s.2 { s.2 with runs := update s.2.runs ℓ (some q), log := log } := by
        refine ⟨rfl, fun _ h => h, le_rfl, fun m q' hq => ?_, fun m q' hq hn => ?_, ?_, fun _ h => by cases h⟩
        · by_cases c' : m = ℓ
          · subst c'; cases e.symm.trans hq
            refine ⟨q, update_self .., ⟨l.p.trans k.1.1.p, l.L.trans k.1.1.L, l.h.trans k.1.1.h, l.i.trans k.1.1.i,
              fun o ho => l.opened o (k.1.1.opened o ho), fun t ht => l.key t (k.1.1.key t ht)⟩, gd ∘ k.1.2, ?_⟩
            rcases k.2 with k2 | k2
            · exact .inl (c.trans k2)
            · exact .inr ⟨⟨n, salt, ds, sum, ctx, M, rfl⟩, c.trans k2.1, k2.2⟩
          · exact ⟨q', (update_of_ne c' ..).trans hq, .refl q', id, .inl rfl⟩
        · by_cases c' : m = ℓ
          · subst c'; cases e.symm.trans hn
          · cases ((update_of_ne c' ..).symm.trans hq).symm.trans hn
        · rcases hl with hl | ⟨en, hl⟩
          · exact .inl hl
          · exact .inr ⟨⟨ℓ, n, salt, ds, sum, ctx, M, rfl⟩, en, hl⟩
      split
      · refine leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => ⟨rfl, mv _ ?_ _ ⟨rfl, rfl, rfl, rfl, fun _ h => h,
          fun _ h => h⟩ (fun G => ⟨G.1, G.2.1, G.2.2⟩) rfl⟩)
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      · exact ⟨rfl, mv _ (.inl rfl) _ (.refl _) id rfl⟩
    · exact ⟨rfl, Moved.refl _ (fun _ h => by cases h) _⟩
  | corrupt p =>
    simp only [boxHost]
    have fold : ∀ (l : List ℕ) (t : Held P I), t.1 = s.1 → Shown s.2 t.2 →
        Leaves (fun y => y.1 = s.1 ∧ Shown s.2 y.2) (l.foldlM (showRunBox P I U) t) := by
      intro l
      induction l with
      | nil => exact fun t h1 h2 => ⟨h1, h2⟩
      | cons k l ih => exact fun t h1 h2 => Leaves.bind (shown_showRun t k) fun y hy => ih y (hy.1.trans h1) (h2.trans hy.2)
    exact Leaves.bind (fold _ s rfl (.refl _)) fun t ht => (moved_plain (U := U) (.corrupt p) trivial t).mono fun y hy =>
      ⟨hy.1.trans ht.1, Moved.of_shown ht.2 hy.2⟩
  | finish ℓ ops => exact moved_plain (.finish ℓ ops) trivial s
  | answer ℓ n ops => exact moved_plain (.answer ℓ n ops) trivial s
  | other p ctx M => exact moved_plain (.other p ctx M) trivial s
end Nilas.U
