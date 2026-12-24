import Sylvanite.Proof.Math.Tokens.System
/-! The bound on failed sessions. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type}

def At.time : At L N A → Option ℕ
  | .idle | .forgetRead | .forgetSwap | .takeSwap _ => none
  | .dueRead p | .list p .. | .dueSwap p | .takeRead p | .keyRead p _ | .keyCheck p .. | .keyOld p .. | .keyGet p .. | .keyNew p ..
  | .keySeal p .. | .keySwap p _ | .beginRead p .. | .beginSwap p .. | .nonces p _ | .blind p .. | .post p ..
  | .finalize p .. | .addRead p .. | .addSwap p .. => some p.now
  | .refundRead t .. | .refundSwap t .. => some t

/-- The session has raised the count and has not been refunded. -/
def At.isOpen : At L N A → Bool
  | .nonces .. | .blind .. | .post .. | .finalize .. | .addRead .. | .addSwap .. | .refundRead .. | .refundSwap .. => true
  | _ => false

/-- Before the session. -/
def At.pre (a : At L N A) : Bool := a.time.isSome && !a.isOpen
def At.isBegin : At L N A → Bool | .beginSwap .. => true | _ => false
def At.isRefund : At L N A → Bool | .refundSwap .. => true | _ => false
def At.tries : At L N A → Action N A W → Prop
  | .blind .., a => a.isFinalize = false
  | .finalize .., a => a.isBlind = false
  | _, a => a.isBlind = false ∧ a.isFinalize = false

def Write (c : Config L) (now : ℕ) : At L N A → Action N A W → Prop
  | .beginSwap .., a => ∃ old l, L.readTimes old = some l ∧ (recent l now).length < c.failures ∧
      a = .swap 3 old (L.writeTimes (recent l now ++ [now]))
  | .refundSwap .., a => ∃ old l, L.readTimes old = some l ∧ a = .swap 3 old (L.writeTimes (l.erase now))
  | _, a => ∀ o n, a ≠ .swap 3 o n

def Tied (c : Config L) (now : ℕ) (a : At L N A) (act : Action N A W) : Prop :=
  (∀ t ∈ a.time, t = now) ∧ Write c now a act ∧ a.tries act ∧ (a.pre → act.isRandom = false)

/-- A step that leaves no session open. -/
def Cool (c : Config L) (now : ℕ) (x : Next L N A W) : Prop := Tied c now x.2.1 x.2.2 ∧ x.2.1.isOpen = false

variable {c : Config L} {now : ℕ}

theorem cool_mk {m} {a : At L N A} {b : Action N A W} : Cool c now (m, a, b) ↔
    ((∀ t ∈ a.time, t = now) ∧ Write c now a b ∧ a.tries b ∧ (a.pre → b.isRandom = false)) ∧ a.isOpen = false :=
  Iff.rfl

attribute [local simp] cool_mk At.time At.isOpen At.pre At.tries Write Action.isBlind Action.isFinalize
  Action.isRandom At.isBegin At.isRefund

@[simp] theorem cool_stop (m e) : Cool c now (stop m e : Next L N A W) := by simp [stop]
@[simp] theorem cool_ite (p : Prop) [Decidable p] (a b : Next L N A W) :
    Cool c now (if p then a else b) ↔ (p → Cool c now a) ∧ (¬ p → Cool c now b) := by split <;> simp [*, -cool_mk]
@[simp] theorem cool_haveKey (m) (p : Plan) (e) : Cool c p.now (haveKey m p e : Next L N A W) := by simp [haveKey]
@[simp] theorem cool_needKey (m) (p : Plan) : Cool c p.now (needKey c m p : Next L N A W) := by
  unfold needKey; split <;> simp
@[simp] theorem cool_listed (m) (q : Plan) (a b t) : Cool c q.now (listed c m q a b t : Next L N A W) := by
  unfold listed; (repeat' split) <;> simp
@[simp] theorem cool_keyGet (m) (p : Plan) (e o) : Cool c p.now (keyGet c m p e o : Next L N A W) := by simp [keyGet]

theorem cool_start (m op field origin) : Cool c now (start c m op field origin now : Next L N A W) := by
  unfold start; (repeat' split) <;> simp [plan]

def Fine (c : Config L) (now : ℕ) (a : At L N A) (ev : Event N A W) (x : Next L N A W) : Prop :=
  Tied c now x.2.1 x.2.2 ∧ (x.2.1.pre → a.pre) ∧
    (x.2.1.isOpen → a.isOpen ∧ (a.isRefund → ev = .flag false) ∨ a.isBegin ∧ ev = .flag true)

theorem Cool.fine {a : At L N A} {ev} {x : Next L N A W} (h : Cool c now x) (ha : a.pre) : Fine c now a ev x :=
  ⟨h.1, fun _ => ha, fun e => by rw [h.2] at e; cases e⟩

theorem fine_mk {a ev m} {a' : At L N A} {b : Action N A W} : Fine c now a ev (m, a', b) ↔
    ((∀ t ∈ a'.time, t = now) ∧ Write c now a' b ∧ a'.tries b ∧ (a'.pre → b.isRandom = false)) ∧ (a'.pre → a.pre) ∧
    (a'.isOpen → a.isOpen ∧ (a.isRefund → ev = .flag false) ∨ a.isBegin ∧ ev = .flag true) := Iff.rfl
theorem fine_ite {a ev} (p : Prop) [Decidable p] (x y : Next L N A W) :
    Fine c now a ev (if p then x else y) ↔ (p → Fine c now a ev x) ∧ (¬ p → Fine c now a ev y) := by
  split <;> simp [*]
theorem fine_finish {a ev m} (e : End N A) : Fine c now a ev (finish m e : Next L N A W) := by
  cases e <;> simp [finish, stop, fine_mk]
theorem fine_stop {a ev m e} : Fine c now a ev (stop m e : Next L N A W) := fine_finish (.fail e)
theorem fine_orStop {α a ev m} (x : Except Err α) (k : α → Next L N A W) (h : ∀ y, x = .ok y → Fine c now a ev (k y)) :
    Fine c now a ev (orStop m x k) := by
  cases x
  · exact fine_stop
  · exact h _ rfl
theorem fine_refund {a : At L N A} {ev m e} (h : a.isOpen) (h' : a.isRefund = false) :
    Fine c now a ev (refund m now e : Next L N A W) := 
  ⟨⟨by simp [refund], by simp [refund], by simp [refund], by simp [refund]⟩, by simp [refund],
    fun _ => .inl ⟨h, by rw [h']; simp⟩⟩
theorem fine_orRefund {α} {a : At L N A} {ev m} (x : Except Err α) (k : α → Next L N A W) (h1 : a.isOpen)
    (h2 : a.isRefund = false) (h : ∀ y, Fine c now a ev (k y)) : Fine c now a ev (orRefund m now x k) := by
  cases x
  · exact fine_refund h1 h2
  · exact h _

theorem times_of_ok {ev : Event N A W} {x} (h : ev.toTimes L = .ok x) : L.readTimes x.1 = some x.2 := by
  unfold Event.toTimes at h; split at h
  · cases h
  · rename_i old _
    cases e : L.readTimes old <;> simp [e] at h
    cases h; exact e

theorem flag_of_ok {ev : Event N A W} {b} (h : ev.toFlag = .ok b) : ev = .flag b := by
  cases ev <;> cases h; rfl

theorem step_fine (m) (a : At L N A) (ev : Event N A W) (ht : ∀ t ∈ a.time, t = now) :
    Fine c now a ev (step c m a ev) := by
  cases a
  case idle => exact fine_stop
  case forgetRead => simp only [step]; split <;> simp [fine_mk, fine_stop]
  case forgetSwap => exact fine_orStop _ _ fun _ _ => by simp [retry, fine_ite, fine_mk, fine_stop]
  case takeSwap => exact fine_orStop _ _ fun _ _ => by simp [fine_ite, fine_finish, fine_stop]
  all_goals obtain rfl := ht _ rfl
  case keyOld => refine Cool.fine ?_ rfl; simp only [step]; split <;> simp
  case takeRead p =>
    refine fine_orStop _ _ fun ⟨_, w⟩ _ => ?_
    dsimp only
    cases (pick c.kind.value p w.held).1; exacts [fine_stop, by simp [fine_mk]]
  case beginRead =>
    refine fine_orStop _ _ fun y hy => Cool.fine ?_ rfl
    have := times_of_ok hy
    simp only [cool_ite, cool_stop, cool_mk, Write]
    exact ⟨by simp, fun h => ⟨⟨by simp, ⟨_, _, this, by omega, rfl⟩, by simp, by simp⟩, rfl⟩⟩
  case beginSwap =>
    refine fine_orStop _ _ fun y hy => ?_
    obtain rfl := flag_of_ok hy
    cases y <;> simp [retry, fine_ite, fine_stop, fine_mk]
  case nonces =>
    simp only [step]; split
    · split
      · simp [fine_mk]
      · exact fine_refund rfl rfl
    · exact fine_refund rfl rfl
  case blind => exact fine_orStop _ _ fun _ _ => by simp [blinded, fine_ite, fine_mk]
  case post => exact fine_orRefund _ _ rfl rfl fun _ => by simp [fine_mk]
  case finalize => simp only [step]; split <;> simp [fine_ite, fine_mk, fine_stop]
  case addRead => exact fine_orRefund _ _ rfl rfl fun _ => by simp [fine_mk]
  case addSwap => exact fine_orRefund _ _ rfl rfl fun _ => fine_refund rfl rfl
  case refundRead =>
    simp only [step]; split
    · exact fine_finish _
    · rename_i h
      exact ⟨⟨by simp, ⟨_, _, times_of_ok h, rfl⟩, by simp, by simp⟩, by simp, by simp⟩
  case refundSwap => simp only [step]; split <;> simp [retry, fine_ite, fine_mk, fine_finish]
  all_goals exact fine_orStop _ _ fun _ _ => Cool.fine (by simp) rfl

theorem step_failure (m) {a : At L N A} {act} {ev : Event N A W} (h : a.tries act) (hf : Failure c (act, ev))
    (ha : act.isBlind ∨ act.isFinalize) : a.isOpen ∧ a.isRefund = false ∧ (step c m a ev).2.1.isOpen = false := by
  cases a <;> cases act <;> simp at h ha
  · simp only [Failure] at hf
    simp only [step]
    cases e : ev.toBytes c.kind.maxRequest
    · simp [orStop, stop]
    · exact (hf _ e).elim
  · simp only [Failure] at hf
    simp only [step]; split
    · simp [hf _ rfl, stop]
    · simp [stop]

variable {dec : W → Option (Wallet N A)}

theorem Answers.failures {k s a ev s'} (h : Answers dec k s a ev s') :
    s'.failures = s.failures ∧ ((∃ o n, a = .swap 3 o n) → ev ≠ .flag true) ∨
    ∃ new, a = .swap 3 s.failures new ∧ s'.failures = new ∧ ev ≠ .flag false := by
  cases h with
  | swap r new ev h =>
    by_cases e : r = 3
    · subst e; exact .inr ⟨new, rfl, rfl, by rcases h with rfl | ⟨_, rfl⟩ <;> simp⟩
    · exact .inl ⟨by simp [Store.put, e], by simp [e]⟩
  | other _ _ _ h => exact .inl ⟨rfl, fun ⟨o, n, e⟩ => (h _ _ e).elim⟩
  | _ => exact .inl ⟨rfl, by simp⟩

theorem count_recent (l : List ℕ) {u t} (h1 : t - u ≤ 3600) (h2 : u - t < 86400) : l.count t ≤ (recent l u).count t := by
  rw [recent, List.count_filter (by simpa using h2)]
  simpa only [h1, if_true] using List.count_le_count_map (l := l) (f := fun t => if t - u ≤ 3600 then t else u) (x := t)

theorem mem_recent {l : List ℕ} {u t} (h : t ∈ recent l u) : t ∈ l ∨ t = u := by
  simp only [recent, List.mem_filter, List.mem_map] at h
  obtain ⟨⟨x, hx, rfl⟩, _⟩ := h
  split <;> simp [hx]

/-- The time of the object's open session. -/
def Obj.due (o : Obj L N A W) : Multiset ℕ := if o.pos.isOpen then {o.now} else 0

/-- The sessions that count: failed ones and the open ones of the objects `I`. -/
noncomputable def World.due (c : ℕ → Config L) (w : World L N A W) (I : Finset ℕ) : Multiset ℕ :=
  (w.failed c : Multiset ℕ) + ∑ i ∈ I, (w.obj i).due

def Win (δ t u : ℕ) : Prop := t ≤ u ∧ u + δ < t + 86400
instance (δ t) : DecidablePred (Win δ t) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

structure BInv (c : ℕ → Config L) (n δ : ℕ) (w : World L N A W) : Prop where
  tied : ∀ i, Tied (c i) (w.obj i).now (w.obj i).pos (w.obj i).act
  pre : ∀ i, (w.obj i).pos.pre → ∀ x ∈ (w.obj i).cur, x.1.isRandom = false
  mem : ∀ I, ∀ t ∈ w.due c I, t ∈ w.begun
  kept : ∀ I, ∀ l ∈ L.readTimes w.store.failures, ∀ t, (∀ u ∈ w.begun, u - t < 86400) → (w.due c I).count t ≤ l.count t
  bound : ∀ I t, ((w.due c I).filter (Win δ t)).card ≤ n

theorem due_play (c : ℕ → Config L) (w : World L N A W) (i mv s) (I : Finset ℕ) (f d : Multiset ℕ)
    (e : ((w.play c i mv s).failed c : Multiset ℕ) = f + w.failed c)
    (h : f + ((w.obj i).move (c i) mv).due ≤ d + (w.obj i).due) :
    (w.play c i mv s).due c I ≤ d + w.due c (insert i I) := by
  have a : ∑ j ∈ I, ((w.play c i mv s).obj j).due ≤
      ((w.obj i).move (c i) mv).due + ∑ j ∈ I.erase i, (w.obj j).due := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_insert i I)).trans (le_of_eq ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self i I), Finset.erase_insert_eq_erase]
    congr 1
    · simp [World.play]
    · exact Finset.sum_congr rfl fun j hj => by simp [World.play, Finset.ne_of_mem_erase hj]
  rw [World.due, World.due, e, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self i I), Finset.erase_insert_eq_erase]
  rw [Multiset.le_iff_count] at *
  intro t; have := a t; have := h t
  simp only [Multiset.count_add] at *; omega

/-- When a move adds no failure and leaves the object with no open session, the counted sessions of `I` after the move,
together with the object's earlier open session, are at most those of `insert i I` before it. -/
theorem due_close (c : ℕ → Config L) (w : World L N A W) (i mv s) (I : Finset ℕ)
    (e : (w.play c i mv s).failed c = w.failed c) (h : ((w.obj i).move (c i) mv).due = 0) :
    (w.play c i mv s).due c I + (w.obj i).due ≤ w.due c (insert i I) := by
  have a : ∑ j ∈ I, ((w.play c i mv s).obj j).due ≤ ∑ j ∈ I.erase i, (w.obj j).due := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_insert i I)).trans (le_of_eq ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self i I), Finset.erase_insert_eq_erase]
    rw [show ((w.play c i mv s).obj i).due = 0 by simpa [World.play] using h, zero_add]
    exact Finset.sum_congr rfl fun j hj => by simp [World.play, Finset.ne_of_mem_erase hj]
  rw [World.due, World.due, e, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self i I), Finset.erase_insert_eq_erase]
  rw [Multiset.le_iff_count] at *
  intro t; have := a t
  simp only [Multiset.count_add] at *; omega

theorem begun_sub (c : ℕ → Config L) (w : World L N A W) (i mv s) : w.begun <:+ (w.play c i mv s).begun := by
  simp only [World.begun, World.play, List.filterMap_cons]; split
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

theorem play_obj {P : ℕ → Obj L N A W → Prop} {c : ℕ → Config L} {w : World L N A W} {i mv s}
    (h : ∀ j, P j (w.obj j)) (hi : P i ((w.obj i).move (c i) mv)) (j) : P j ((w.play c i mv s).obj j) := by
  by_cases e : j = i
  · subst e; simpa [World.play] using hi
  · simpa [World.play, e] using h j

/-- A move that does not write the record and adds no session. -/
theorem BInv.quiet {c : ℕ → Config L} {n δ} {w : World L N A W} (h : BInv c n δ w) {i mv s}
    (h1 : Tied (c i) ((w.obj i).move (c i) mv).now ((w.obj i).move (c i) mv).pos ((w.obj i).move (c i) mv).act)
    (h2 : ((w.obj i).move (c i) mv).pos.pre → ∀ x ∈ ((w.obj i).move (c i) mv).cur, x.1.isRandom = false)
    (h3 : ∀ I, (w.play c i mv s).due c I ≤ w.due c (insert i I))
    (h4 : ∀ I, ∀ l ∈ L.readTimes s.failures, ∀ t, (∀ u ∈ (w.play c i mv s).begun, u - t < 86400) →
      ((w.play c i mv s).due c I).count t ≤ l.count t) : BInv c n δ (w.play c i mv s) :=
  ⟨play_obj (P := fun j o => Tied (c j) o.now o.pos o.act) h.tied h1,
    play_obj (P := fun _ o => o.pos.pre → ∀ x ∈ o.cur, x.1.isRandom = false) h.pre h2,
    fun I t ht => (begun_sub ..).subset (h.mem _ t (Multiset.mem_of_le (h3 I) ht)), h4,
    fun I t => (Multiset.card_le_card (Multiset.filter_le_filter _ (h3 I))).trans (h.bound _ t)⟩

theorem BInv.same {c : ℕ → Config L} {n δ} {w : World L N A W} (h : BInv c n δ w) {i mv s}
    (e : s.failures = w.store.failures) (h3 : ∀ I, (w.play c i mv s).due c I ≤ w.due c (insert i I)) :
    ∀ I, ∀ l ∈ L.readTimes s.failures, ∀ t, (∀ u ∈ (w.play c i mv s).begun, u - t < 86400) →
      ((w.play c i mv s).due c I).count t ≤ l.count t := fun I l hl t ht =>
  (Multiset.count_le_of_le t (h3 I)).trans (h.kept _ l (e ▸ hl) t fun u hu => ht u ((begun_sub ..).subset hu))

open Classical in
theorem failed_got (c : ℕ → Config L) (w : World L N A W) (i ev s) : (w.play c i (.got ev) s).failed c =
    (if Failure (c i) ((w.obj i).act, ev) ∧ ((w.obj i).act.isBlind ∨ (w.obj i).act.isFinalize)
      then [(w.obj i).now] else []) ++ w.failed c := by
  simp only [World.failed, World.play, List.filterMap_cons, Obj.move]
  split_ifs <;> rfl

theorem budget_inv {c : ℕ → Config L} {w : World L N A W} {n δ : ℕ} (h : w.Reach c dec)
    (hrw : ∀ l, (∀ t ∈ l, t < 2 ^ 64) → ∀ l' ∈ L.readTimes (L.writeTimes l), l' = l)
    (hr : ∀ b, ∀ l ∈ L.readTimes b, ∀ t ∈ l, t < 2 ^ 64) (hb : ∀ t ∈ w.begun, t < 2 ^ 64)
    (hn : ∀ i, (c i).failures ≤ n) (hδ : δ ≤ 3600)
    (hp : w.begun.Pairwise fun later earlier => earlier ≤ later + δ) : BInv c n δ w := by
  induction h with
  | init s =>
    have : ∀ I, World.due c (⟨s, fun _ => {}, []⟩ : World L N A W) I = 0 := fun I => by
      simp [World.due, World.failed, Obj.due]
    exact ⟨fun i => by simp [Tied], by simp, by simp [this], by simp [this], by simp [this]⟩
  | @begin w i op f o now _ ih =>
    have ih := ih hb hp
    have hc := cool_start (N := N) (A := A) (W := W) (c := c i) (now := now) (w.obj i).mem op f o
    have h3 : ∀ I, (w.play c i (.begin op f o now) w.store).due c I ≤ w.due c (insert i I) := fun I =>
      (Multiset.le_add_right _ _).trans (due_close c w i _ _ I rfl (by simp [Obj.due, Obj.move, hc.2, -At.isOpen]))
    exact ih.quiet hc.1 (by simp [Obj.move]) h3 (ih.same rfl h3)
  | @got w _ i ev s _ ha ih =>
    have hs := begun_sub c w i (.got ev) s
    have ih := ih (fun t ht => hb t (hs.subset ht)) (hp.sublist hs.sublist)
    obtain ⟨t1, t2, t3, t4⟩ := ih.tied i
    obtain ⟨f1, f2, f3⟩ := step_fine (c := c i) (w.obj i).mem _ ev t1
    have h2 : ((w.obj i).move (c i) (.got ev)).pos.pre →
        ∀ x ∈ ((w.obj i).move (c i) (.got ev)).cur, x.1.isRandom = false := fun hpre x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact t4 (f2 hpre)
      · exact ih.pre i (f2 hpre) x hx
    have hf := failed_got c w i ev s
    have hnow : ((w.obj i).move (c i) (.got ev)).now = (w.obj i).now := rfl
    have hpos : ((w.obj i).move (c i) (.got ev)).pos = (step (c i) (w.obj i).mem (w.obj i).pos ev).2.1 := rfl
    obtain ⟨e1, e2⟩ | ⟨new, e1, e2, e3⟩ := ha.failures
    · have h3 : ∀ I, (w.play c i (.got ev) s).due c I ≤ w.due c (insert i I) := fun I => by
        split at hf
        · rename_i hx
          obtain ⟨g1, _, g3⟩ := step_failure (w.obj i).mem t3 hx.1 hx.2
          simpa using due_play c w i _ s I {(w.obj i).now} 0 (by rw [hf]; rfl)
            (by simp [Obj.due, hpos, g1, g3, -At.isOpen])
        · refine (zero_add (w.due c (insert i I))) ▸ due_play c w i _ s I 0 0 (by rw [hf]; rfl) ?_
          simp only [Obj.due, hpos, hnow, zero_add]
          split
          · rename_i ho
            obtain g | ⟨g1, g2⟩ := f3 ho
            · simp [g.1, -At.isOpen]
            · refine (e2 ?_ g2).elim
              cases hq : (w.obj i).pos <;> simp [hq] at g1
              rw [hq] at t2; obtain ⟨_, _, _, _, e⟩ := t2; exact ⟨_, _, e⟩
          · exact Multiset.zero_le _
      exact ih.quiet f1 h2 h3 (ih.same e1 h3)
    · have hf' : (w.play c i (.got ev) s).failed c = w.failed c := by rw [hf, e1]; simp
      cases hq : (w.obj i).pos <;> rw [hq] at t2 <;> try exact (t2 _ _ e1).elim
      · -- The count is raised.
        obtain ⟨old, l, g1, g2, g3⟩ := t2
        rw [e1] at g3; cases g3
        set u := (w.obj i).now
        have hbeg : (w.play c i (.got ev) s).begun = u :: w.begun := by
          have := ih.pre i (by simp [hq])
          simp only [World.begun, World.play, List.filterMap_cons, Obj.move, e1]
          rw [if_neg (by simpa using fun a b h => by simpa using this _ h)]
        rw [hbeg] at hb hp
        have hlate := (List.pairwise_cons.1 hp).1
        have h3 : ∀ I, (w.play c i (.got ev) s).due c I ≤ {u} + w.due c (insert i I) := fun I =>
          due_play c w i _ s I 0 {u} (by rw [hf']; simp) (by
            simp only [Obj.due, hnow, zero_add]; split <;> simp)
        have hc : ∀ I t, (∀ v ∈ u :: w.begun, v - t < 86400) → (w.due c I).count t ≤ (recent l u).count t := by
          intro I t ht
          by_cases hm : t ∈ w.due c I
          · have := hlate t (ih.mem I t hm)
            exact (ih.kept I l g1 t fun v hv => ht v (.tail _ hv)).trans (count_recent l (by omega) (ht u (.head _)))
          · simp [Multiset.count_eq_zero_of_notMem hm]
        refine ⟨play_obj (P := fun j o => Tied (c j) o.now o.pos o.act) ih.tied f1,
          play_obj (P := fun _ o => o.pos.pre → ∀ x ∈ o.cur, x.1.isRandom = false) ih.pre h2,
          fun I t ht => ?_, fun I l' hl' t ht => ?_, fun I t => ?_⟩
        · rw [hbeg]
          rcases Multiset.mem_add.1 (Multiset.mem_of_le (h3 I) ht) with g | g
          · exact Multiset.mem_singleton.1 g ▸ .head _
          · exact .tail _ (ih.mem _ t g)
        · rw [show (w.play c i (.got ev) s).store.failures = _ from e2] at hl'
          obtain rfl := hrw _ (fun t ht => by
            rcases List.mem_append.1 ht with g | g
            · exact (mem_recent g).elim (hr _ l g1 t) fun e => e ▸ hb u (.head _)
            · exact List.mem_singleton.1 g ▸ hb u (.head _)) l' hl'
          have := Multiset.count_le_of_le t (h3 I)
          have := hc (insert i I) t (hbeg ▸ ht)
          simp only [Multiset.count_add, Multiset.count_singleton, List.count_append, List.count_singleton,
            beq_iff_eq, eq_comm (a := u)] at *
          omega
        · refine (Multiset.card_le_card (Multiset.filter_le_filter _ (h3 I))).trans ?_
          rw [Multiset.filter_add, Multiset.filter_singleton, Multiset.card_add]
          split
          · rename_i hw
            have : (w.due c (insert i I)).filter (Win δ t) ≤ (recent l u : Multiset ℕ) := by
              rw [Multiset.le_iff_count]; intro v
              rw [Multiset.count_filter, Multiset.coe_count]; split
              · rename_i hv
                refine hc _ v fun x hx => ?_
                have : x ≤ u + δ := by
                  rcases List.mem_cons.1 hx with rfl | hx
                  · omega
                  · exact hlate x hx
                have := hw.2; have := hv.1; omega
              · omega
            have := Multiset.card_le_card this
            have := hn i
            simp only [Multiset.coe_card, Multiset.card_singleton] at *; omega
          · simpa using ih.bound _ t
      · -- The refund.
        obtain ⟨old, l, g1, g3⟩ := t2
        rw [e1] at g3; cases g3
        have hcl : ((w.obj i).move (c i) (.got ev)).due = 0 := by
          simp only [Obj.due, hpos]
          rw [if_neg]
          intro ho
          have := f3 ho
          simp [hq, e3] at this
        have h3 := fun I => due_close c w i _ s I hf' hcl
        refine ih.quiet f1 h2 (fun I => (Multiset.le_add_right _ _).trans (h3 I)) fun I l' hl' t ht => ?_
        rw [e2] at hl'
        obtain rfl := hrw _ (fun t ht => hr _ l g1 t (List.mem_of_mem_erase ht)) l' hl'
        have a1 := Multiset.count_le_of_le t (h3 I)
        have a2 := ih.kept (insert i I) l g1 t fun u hu => ht u (hs.subset hu)
        rw [List.count_erase]
        simp only [Multiset.count_add, Obj.due, hq, At.isOpen, if_true, Multiset.count_singleton, beq_iff_eq,
          eq_comm (a := t)] at *
        omega

end Sylvanite.Tok.Client
