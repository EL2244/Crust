import Refine.ChainRelay.Proof.QueueTrack
/-! How an ask leaves the queue, and how many answers go ahead of it. -/
namespace Refine.ChainRelay.Spec
namespace Order
open Tally
variable {C : Conf} {E : List Event} {s : State} {now e : ℕ} {x : Waiting}

theorem before_step {l : ℕ} {v : Event} (h : E[l]? = some v) :
    before C E (l + 1) = { step C (before C E l) v with actions := [] } := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [before, List.take_succ_eq_append_getElem hl, run_snoc]; rfl

theorem step_tick (s : State) :
    step C s (.tick now) = (serveOne C · now)^[(search C s now).waiting.length] (search C s now) := rfl

theorem served : ∀ (k : ℕ) {s : State}, Ok C s → x ∈ s.waiting →
    x ∈ ((serveOne C · now)^[k] s).waiting ∨ ∃ t ∈ turnsFrom C e now k s, t.ask = x
  | 0, _, _, h => .inl h
  | k + 1, s, ok, h => by
    rw [turnsFrom, Function.iterate_succ_apply, serveOne]
    cases c : next C s now with
    | none => exact served k ok h
    | some i =>
      by_cases same : s.ask i = x
      · exact .inr ⟨⟨e, now, s, i⟩, by simp, same⟩
      refine (served k (ok.answer i) ?_).imp_right fun ⟨t, a, b⟩ => ⟨t, List.mem_append_right _ a, b⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      rw [(answer_fields (C := C) (now := now) s i (asker_lt ok c)).2.1]
      exact List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun d => same (d ▸ ask_mem s hj), rfl⟩

theorem tick_or (v : Event) : (∃ now, v = .tick now) ∨ ∀ now, v ≠ .tick now := by
  cases v <;> simp

theorem turnsAt_none {l : ℕ} {v : Event} (h : E[l]? = some v) (hv : ∀ now, v ≠ .tick now) : turnsAt C E l = [] := by
  unfold turnsAt; split
  · rename_i now c; exact absurd (Option.some.inj (h.symm.trans c)) (hv now)
  · rfl
theorem turnsAt_tick {l : ℕ} (h : E[l]? = some (.tick now)) : turnsAt C E l =
    turnsFrom C l now (search C (before C E l) now).waiting.length (search C (before C E l) now) := by
  simp only [turnsAt, h]

/-- The events between i and j meet Q. -/
def Between (E : List Event) (Q : Event → Prop) (i j : ℕ) : Prop := ∀ l, i < l → l < j → ∀ v ∈ E[l]?, Q v

theorem tracked (f : C.Fits) (h : ∀ v ∈ E, v.Small) {I T Q} (K : Lasts C I T Q) {t : Turn} (due : T ≤ t.now)
    (start : Near C t.state → (∀ p, t.state.waiting.countP (·.peer = p) ≤ C.waiting) → I [] t.state)
    : ∀ n ≤ E.length, ∀ a c, (List.range n).flatMap (turnsAt C E) = a ++ t :: c →
    t.event < n ∧ (Between E Q t.event n → I (t :: c) (before C E n)) ∧
    ∀ b u d, c = b ++ u :: d → Between E Q t.event (u.event + 1) →
      I (t :: b) u.state ∧ next C u.state u.now = some u.place ∧ T ≤ u.now ∧ Near C u.state
  | 0, _, a, _, e => by cases a <;> cases e
  | n + 1, hn, a, c, e => by
    have he := List.getElem?_eq_getElem (show n < E.length by omega)
    generalize E[n] = v at he
    have inv := Floor.inv_before f h n
    have near : Near C (before C E n) := near_run f _ fun w hw => h w (List.mem_of_mem_take hw)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at e
    have here : ∀ a', turnsAt C E n = a' ++ t :: c → t.event < n + 1 ∧
        (Between E Q t.event (n + 1) → I (t :: c) (before C E (n + 1))) ∧
        ∀ b u d, c = b ++ u :: d → Between E Q t.event (u.event + 1) →
          I (t :: b) u.state ∧ next C u.state u.now = some u.place ∧ T ≤ u.now ∧ Near C u.state := by
      intro a' e
      rcases tick_or v with ⟨now, rfl⟩ | hv
      swap
      · rw [turnsAt_none he hv] at e; cases a' <;> cases e
      rw [turnsAt_tick he] at e
      have ok := inv.1.search (now := now) f
      have m := met _ ok near.search e
      obtain ⟨j, g₁, g₂, g₃, g₄⟩ := turns_from _ ok e
      obtain ⟨w₁, w₂⟩ := K.serve (e := n) (m.time ▸ due) j (start m.near fun p =>
        ((g₄.trans (quiet_search _).waiting).countP_le (p := fun w => w.peer = p)).trans (inv.2.waiting p)) m.ok m.near
      rw [← g₁] at w₁ w₂
      refine ⟨by omega, fun _ => ?_, fun b u d e' _ => ?_⟩
      · rw [before_step he, step_tick, g₂]; exact K.taken w₁
      · have m' := met (a := a' ++ t :: b) (t := u) (rest := d) _ ok near.search (by rw [e, e']; simp)
        exact ⟨w₂ (t :: b) u d (by rw [e']; rfl), m'.time ▸ m'.next, m'.time ▸ m.time ▸ due, m'.near⟩
    rcases List.append_eq_append_iff.1 e with ⟨a', -, e₂⟩ | ⟨c', e₁, e₂⟩
    · exact here a' e₂
    cases c' with
    | nil => exact here [] e₂.symm
    | cons t' c' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e₂
      obtain ⟨lt, wait, old⟩ := tracked f h K due start n (by omega) a c' e₁
      rcases tick_or v with ⟨now, rfl⟩ | hv
      · have ok := inv.1.search (now := now) f
        have late := fun q : Between E Q t.event (n + 1) => K.time (q n lt (by omega) _ he)
        have go := fun q : Between E Q t.event (n + 1) => K.serve (e := n) (late q)
          (search C (before C E n) now).waiting.length (K.search (wait fun l a b => q l a (by omega))) ok near.search
        rw [turnsAt_tick he]
        refine ⟨by omega, fun q => ?_, fun b u d e' q => ?_⟩
        · rw [before_step he, step_tick]; exact K.taken (go q).1
        · rcases List.append_eq_append_iff.1 e' with ⟨b', rfl, e₃⟩ | ⟨c'', rfl, e₃⟩
          · obtain ⟨-, -, -, g, -⟩ := turns_from _ ok e₃
            have m := met _ ok near.search e₃
            exact ⟨(go (g ▸ q)).2 b' u d e₃, m.time ▸ m.next, m.time ▸ late (g ▸ q), m.near⟩
          · cases c'' with
            | nil =>
              obtain ⟨-, -, -, g, -⟩ := turns_from (a := []) _ ok e₃.symm
              have m := met (a := []) _ ok near.search e₃.symm
              exact ⟨by simpa using (go (g ▸ q)).2 [] u d e₃.symm, m.time ▸ m.next, m.time ▸ late (g ▸ q), m.near⟩
            | cons u' c'' =>
              obtain ⟨rfl, -⟩ := List.cons.inj e₃
              exact old b u c'' rfl q
      · rw [turnsAt_none he hv, show c'.append [] = c' from List.append_nil _]
        refine ⟨by omega, fun q => ?_, old⟩
        rw [before_step he]
        exact K.taken (K.step (wait fun l a b => q l a (by omega)) hv (q n lt (by omega) v he))
end Order

open Spec.Order Tally
variable {C : Conf} {events : List Event}

theorem leaves (f : C.Fits) (h : ∀ e ∈ events, e.Small) : Leaves C events := by
  intro l e he x hx
  have he : events[l]? = some e := he
  rw [before_step he]
  rcases tick_or e with ⟨now, rfl⟩ | hv
  · rw [turnsAt_tick he, step_tick]
    refine (served _ ((Floor.inv_before f h l).1.search f) ?_).imp_right .inl
    rwa [(Line.search _).1]
  obtain ⟨l', ch, ⟨e₁, -⟩, -⟩ := step_change (C := C) (s := before C events l) hv
  show x ∈ (step C _ e).waiting ∨ _
  rw [e₁]
  cases ch with
  | none => exact .inl hx
  | @block now p c =>
    by_cases d : x.peer = p
    · exact .inr (.inr (.inl ⟨now, d ▸ c⟩))
    · exact .inl (List.mem_filter.2 ⟨hx, by simpa using d⟩)
  | @cover p y c =>
    by_cases d : x.peer = p ∧ y.covers x.slot
    · exact .inr (.inr (.inr (.inl ⟨y, d.1 ▸ c, d.2⟩)))
    · exact .inl (List.mem_filter.2 ⟨hx, decide_eq_true (not_and_or.1 d)⟩)
  | join _ _ => exact .inl (List.mem_append_left _ hx)
  | @swap y salt held i hi c₁ _ c₂ c₃ =>
    by_cases d : x.peer = y.peer
    · exact .inr (.inr (.inr (.inr ⟨by rw [d, c₁]; rfl, d ▸ c₃⟩)))
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem (List.mem_append_left [y] hx)
      exact .inl (List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun c => d (by subst c; rw [← ej, c₂]), ej⟩)

theorem fills_sum (l : List Turn) {B : ℕ} : ∀ n, (∀ p < n, fills C l p ≤ B) →
    l.countP (fun v => v.ask.peer < n ∧ (v.bill C).isSome) ≤ n * B
  | 0, _ => by simp
  | n + 1, h => by
    have a := fills_sum l n fun p hp => h p (by omega)
    have b := h n (by omega)
    have : l.countP (fun v => v.ask.peer < n + 1 ∧ (v.bill C).isSome) ≤
        l.countP (fun v => v.ask.peer < n ∧ (v.bill C).isSome) + fills C l n := by
      clear a b h
      induction l with
      | nil => simp
      | cons v l ih =>
        simp only [fills, List.countP_cons, decide_eq_true_eq] at ih ⊢
        split_ifs <;> first | omega | (exfalso; simp_all; omega)
    rw [Nat.succ_mul]; omega

theorem queued (f : C.Fits) (h : ∀ e ∈ events, e.Small) : Queued C events := by
  intro a t b u d e x hx due hu later
  obtain ⟨-, -, g⟩ := tracked f h (waits_kept (x := x) (r := running C t.state x.peer)) due
    (fun near room _ => .start near (room _)) _ le_rfl a (b ++ u :: d) (by simpa [turns] using e)
  obtain ⟨w, next, due', near⟩ := g b u d rfl fun l a b => later l a (by omega)
  obtain ⟨⟨l₁, l₂, e₁, a₁, a₂⟩, inside, mine, -, others⟩ := w hu
  have first := next_first next (q := x.peer) ⟨x, hu, rfl, due'⟩
  have one : 0 < l₁.countP (·.peer = x.peer) :=
    List.countP_pos_iff.2 ⟨x, (List.mem_append.1 (e₁ ▸ hu)).resolve_right a₁, by simp⟩
  refine ⟨by omega, fun n v hv => ?_, fun low => ?_⟩
  · rcases List.mem_append.1 (show v ∈ (t :: b) ++ [u] from hv) with hv | hv
    · exact inside n v hv
    · rw [List.mem_singleton.1 hv]; exact first.1 n
  have each : ∀ p, (p < C.n ↔ x.peer < C.n) → fills C (t :: b) p ≤ fills C (t :: b) x.peer + 2 ∧
      fills C (t :: b) p ≤ C.waiting + 1 := fun p kind => by
    have c₄ : fills C (t :: b) x.peer ≤ (t :: b).countP (·.ask.peer = x.peer) :=
      List.countP_mono_left fun v _ c => decide_eq_true (of_decide_eq_true c).1
    by_cases ne : p = x.peer
    · rw [ne]; omega
    have c₁ := near p
    have c₂ := others p ne kind
    have c₃ : running C u.state p = running C u.state x.peer := by simp only [running, kind]
    have c₅ := cycleOf_eq (C := C) (s := u.state) x.peer
    simp only [plus] at c₁
    generalize top = T at c₁ c₂ low
    omega
  refine ⟨each, fun n => le_trans (List.countP_mono_left fun v hv c => ?_)
    (fills_sum (t :: b) C.n fun p hp => (each p (iff_of_true hp n)).2)⟩
  exact decide_eq_true ⟨inside n v hv, c⟩

theorem free_before {now : ℕ} : ∀ l ≤ events.length,
    (∀ i < l, ∀ t ∈ turnsAt C events i, ∀ rate ∈ C.rate, ∀ b ∈ t.bill C, after t.now (b.span rate) ≤ now) →
    (before C events l).freeAt ≤ now
  | 0, _, _ => Nat.zero_le _
  | l + 1, hl, h => by
    have he := List.getElem?_eq_getElem (show l < events.length by omega)
    have ih := free_before l (by omega) fun i hi => h i (by omega)
    generalize events[l] = v at he
    rw [before_step he]
    show (step C _ v).freeAt ≤ _
    rcases tick_or v with ⟨t, rfl⟩ | hv
    · rw [step_tick]
      exact free_serve (e := l) _ ((Line.search _).2.2.2.trans_le ih) (turnsAt_tick he ▸ h l (by omega))
    · obtain ⟨_, -, ⟨-, c, -⟩, -⟩ := step_change (C := C) (s := before C events l) hv
      exact c.2.trans_le ih

theorem serve_end {now : ℕ} : ∀ (k : ℕ) (s : State), Ok C s → s.waiting.length ≤ k →
    next C ((serveOne C · now)^[k] s) now = none
  | 0, s, _, h => by
    have : s.waiting.length = 0 := by omega
    simp [next, this, least]
  | k + 1, s, ok, h => by
    rw [Function.iterate_succ_apply]
    cases c : next C s now with
    | none =>
      have e : serveOne C s now = s := by rw [serveOne, c]
      rw [e, Function.iterate_fixed (f := (serveOne C · now)) e]; exact c
    | some i =>
      rw [show serveOne C s now = answer C s now i by rw [serveOne, c]]
      refine serve_end k _ (ok.answer i) ?_
      rw [(answer_fields (C := C) (now := now) s i (asker_lt ok c)).2.1, List.length_eraseIdx_of_lt (next_lt s c).1]
      omega

theorem served_run (f : C.Fits) (h : ∀ e ∈ events, e.Small) : Served C events := by
  refine ⟨?_, fun l now he x hx due => ?_⟩
  swap
  · by_contra no
    have free := free_before (C := C) (now := now) (l + 1) (List.getElem?_eq_some_iff.1 he).1
      fun i hi t ht rate hr b hb => Nat.not_lt.1 fun c => no ⟨i, by omega, t, ht, rate, hr, b, hb, c⟩
    rw [before_step he] at hx free
    have stop := serve_end (now := now) _ _ ((Floor.inv_before f h l).1.search (now := now) f) le_rfl
    rw [← step_tick] at stop
    have := next_some (C := C) (s := step C (before C events l) (.tick now)) (now := now) ⟨x, hx, rfl, due⟩ free
    rw [stop] at this; cases this
  intro l hl x hx now due spent
  have free := free_before l hl spent
  refine ⟨?_, fun he => ?_⟩
  · have mem : max x.ready (before C events l).freeAt ∈ (before C events l).replay.toList ++
        (before C events l).turn.toList ++ (before C events l).wants.filterMap (·.due) ++
        (before C events l).waiting.map fun x => max x.ready (before C events l).freeAt :=
      List.mem_append_right _ (List.mem_map_of_mem hx)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_mem mem)
    exact ⟨w, hw, ((List.le_min?_iff hw).1 le_rfl _ mem).trans (max_le due free)⟩
  · rw [turnsAt_tick he]
    have l := Line.search (C := C) (now := now) (before C events l)
    generalize search C _ now = s at l
    have hx : x ∈ s.waiting := l.1 ▸ hx
    obtain ⟨i, c⟩ := Option.isSome_iff_exists.1 (next_some (C := C) ⟨x, hx, rfl, due⟩ (l.2.2.2.trans_le free))
    obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hx).ne'
    rw [e, turnsFrom, c]; simp

theorem paced (f : C.Fits) (h : ∀ e ∈ events, e.Small) : Paced C events := by
  intro rate hr a t b u d e paid
  obtain ⟨-, -, g⟩ := tracked f h (slowed_kept hr) (Nat.zero_le t.now) (fun _ _ => nofun) _ le_rfl a (b ++ u :: d) (by simpa [turns] using e)
  obtain ⟨w, free, -⟩ := g b u d rfl fun _ _ _ _ _ => trivial
  refine (w t rfl paid).trans (Nat.not_lt.1 fun c => ?_)
  rw [next, if_pos c] at free; cases free

end Refine.ChainRelay.Spec
