import Ml87.Nilas.Proof.UFrame
-- A copy of `Nilas.Proof.UDefersFacts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What each move of the layer keeps

Each secret that is not yet shown lies under a label of its run, the runs stay well formed, each run's place holds its party's
key, and a fair flag means that no two runs are twins. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- The label of commitment `k` of a run: its share's for `k = 0`, and its nonces' once it is opened. -/
def labelOf (r : Run I.PK P.b) (k : ℕ) : Option Label :=
  if k = 0 then some (.share r.h r.i) else r.opened.map fun o => .nonce o.kid r.i
/-- Each used handle belongs to a run, and each secret not yet shown is under a used handle and its run's label. -/
def BoxOk (g : State P I) (b : Box P U) : Prop :=
  (∀ h ∈ b.used, ∃ r, g.runs h.1.val = some r) ∧
    ∀ h m, b.made h = some m → h ∈ b.used ∧ ∃ r, g.runs h.1.val = some r ∧ labelOf r h.2.val = some m.1
theorem labelOf_later {r r' : Run I.PK P.b} (l : r.Later r') {k : ℕ} {x : Label} (e : labelOf r k = some x) :
    labelOf r' k = some x := by
  unfold labelOf at *
  split_ifs at e ⊢ with c
  · rw [l.h, l.i]; exact e
  · cases ho : r.opened with
    | none => rw [ho] at e; cases e
    | some o => rw [ho] at e; rw [l.opened o ho, l.i]; exact e
theorem BoxOk.later {g g' : State P I} {b : Box P U} (h : BoxOk g b) (l : g.Later g') : BoxOk g' b := by
  refine ⟨fun k m => ?_, fun k m e => ?_⟩
  · obtain ⟨r, e⟩ := h.1 k m; obtain ⟨r', e', -⟩ := l.runs _ r e; exact ⟨r', e'⟩
  · obtain ⟨u, r, er, lr⟩ := h.2 k m e
    obtain ⟨r', e', l'⟩ := l.runs _ r er
    exact ⟨u, r', e', labelOf_later l' lr⟩

/-! ## Code that calls the box -/
/-- A call that only asks, looks or notes. -/
def quietCall : BoxCall P U → Prop | .ask .. => True | .look .. => True | .note .. => True | _ => False
/-- The box calls of a program only ask, look or note. -/
def Mute {α : Type} : Steps.Boxed P I U α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask (.inl c) k => quietCall c ∧ ∀ r, Mute (k r)
  | .ask (.inr _) k => ∀ r, Mute (k r)
theorem Mute.bind {α β : Type} {p : Steps.Boxed P I U α} {f : α → Steps.Boxed P I U β} (hp : Mute p) (hf : ∀ a, Mute (f a)) :
    Mute (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | x
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem quiet_map {α β : Type} {p : Steps.Boxed P I U α} (f : α → β) (hp : Mute p) : Mute (f <$> p) :=
  Mute.bind hp fun _ => trivial
theorem quiet_own {α : Type} (q : Code I.PK P.b α) : Mute (q.via (routeOwn P I U)) := by
  induction q with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih =>
    refine Mute.bind (p := routeOwn P I U x) ?_ fun r => ih r
    cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial
theorem quiet_routeOwn (x : Point I.PK P.b) : Mute (routeOwn P I U x) := by
  cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial
theorem quiet_route (x : Point I.PK P.b) : Mute (route P I U x) := by
  cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial
theorem quiet_notes (label : ℕ → Label) (S : List ℕ) (ds : List Dig) : Mute (notes P I U label S ds) := by
  unfold notes
  induction S.zip ds with
  | nil => trivial
  | cons x l ih => exact Mute.bind ⟨trivial, fun _ => trivial⟩ fun _ => ih

/-- A call that only asks, looks, notes or shows. -/
def hideCall : BoxCall P U → Prop | .commit .. => False | _ => True
/-- The box calls of a program make no commitment. -/
def Hides {α : Type} : Steps.Boxed P I U α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Hides (k b)
  | .ask (.inl c) k => hideCall c ∧ ∀ r, Hides (k r)
  | .ask (.inr _) k => ∀ r, Hides (k r)
theorem Hides.bind {α β : Type} {p : Steps.Boxed P I U α} {f : α → Steps.Boxed P I U β} (hp : Hides p) (hf : ∀ a, Hides (f a)) :
    Hides (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | x
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem Mute.hides {α : Type} {p : Steps.Boxed P I U α} (hp : Mute p) : Hides p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | x
    · refine ⟨?_, fun r => ih r (hp.2 r)⟩
      have := hp.1; rcases c <;> trivial
    · exact fun r => ih r (hp r)
theorem hides_showAt (ℓ k : ℕ) : Hides (showAt P I U ℓ k) := by
  unfold showAt; split
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
theorem hides_foldlM {β : Type} (l : List β) {f : Held P I → β → Steps.Boxed P I U (Held P I)} (hf : ∀ s k, Hides (f s k))
    (s : Held P I) : Hides (l.foldlM f s) := by
  induction l generalizing s with
  | nil => trivial
  | cons k l ih => exact Hides.bind (hf s k) fun t => ih t
theorem hides_showRunBox (s : Held P I) (ℓ : ℕ) : Hides (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · trivial
  · split
    · exact Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial) fun _ => trivial
    · refine hides_foldlM _ (fun t k => ?_) s
      split
      · split
        · split_ifs
          · trivial
          · exact Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial) fun _ => trivial
        · trivial
      · trivial
theorem hides_fold (l : List ℕ) (s : Held P I) : Hides (l.foldlM (showRunBox P I U) s) :=
  hides_foldlM l hides_showRunBox s
variable (P I U) in
/-- The box's handles and secrets did not move. -/
def Box.Same (b b' : Box P U) : Prop := b'.used = b.used ∧ b'.made = b.made
theorem boxed_then {α β : Type} (J) (p : Steps.Boxed P I U α) (f : α → Steps.Boxed P I U β) (b : Box P U) :
    boxed P I U J (p >>= f) b = boxed P I U J p b >>= fun y => boxed P I U J (f y.1) y.2 := Prog.serve_bind _ p f b
theorem boxed_hides {α : Type} (J) {p : Steps.Boxed P I U α} (hp : Hides p) (b : Box P U) :
    Leaves (fun y => y.2.used = b.used ∧ ∀ h, y.2.made h = b.made h ∨ y.2.made h = none) (boxed P I U J p b) := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, fun _ => .inl rfl⟩
  | draw q k ih => exact fun x => ih x (hp x) b
  | ask x k ih =>
    have tr {b' b'' : Box P U} (h1 : b'.used = b.used ∧ ∀ h, b'.made h = b.made h ∨ b'.made h = none)
        (h2 : b''.used = b'.used ∧ ∀ h, b''.made h = b'.made h ∨ b''.made h = none) :
        b''.used = b.used ∧ ∀ h, b''.made h = b.made h ∨ b''.made h = none :=
      ⟨h2.1.trans h1.1, fun h => (h2.2 h).elim (fun e => e ▸ h1.2 h) .inr⟩
    rcases x with c | x
    · obtain ⟨hc, hk⟩ := hp
      refine Leaves.bind (P := fun y => y.2.used = b.used ∧ ∀ h, y.2.made h = b.made h ∨ y.2.made h = none) ?_ fun y hy =>
        (ih y.1 (hk y.1) y.2).mono fun z hz => tr hy hz
      refine leaves_via ?_ _
      rcases c with _ | _ | _ | _ | k'
      · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ => .inl rfl⟩) _)
      · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ => .inl rfl⟩) _)
      · exact ⟨rfl, fun _ => .inl rfl⟩
      · exact hc.elim
      · simp only [Veiled.lateHost]
        split
        · refine fun w n => ⟨rfl, fun h => ?_⟩
          by_cases e : h = k'
          · subst e; exact .inr (by convert update_self ..)
          · exact .inl (by convert update_of_ne e _ _)
        · exact ⟨rfl, fun _ => .inl rfl⟩
    · refine Leaves.bind (P := fun y => y.2.used = b.used ∧ ∀ h, y.2.made h = b.made h ∨ y.2.made h = none)
        (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ => .inl rfl⟩) _)) fun y hy =>
        (ih y.1 (hp y.1) y.2).mono fun z hz => tr hy hz
theorem boxed_quiet {α : Type} (J) {p : Steps.Boxed P I U α} (hp : Mute p) (b : Box P U) :
    Leaves (fun y => Box.Same P U b y.2) (boxed P I U J p b) := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact fun x => ih x (hp x) b
  | ask x k ih =>
    rcases x with c | x
    · obtain ⟨hc, hk⟩ := hp
      refine Leaves.bind (P := fun y => Box.Same P U b y.2) ?_ fun y hy =>
        (ih y.1 (hk y.1) y.2).mono fun z hz => ⟨hz.1.trans hy.1, hz.2.trans hy.2⟩
      refine leaves_via ?_ _
      rcases c with _ | _ | _ | _ | _
      · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)
      · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)
      · exact ⟨rfl, rfl⟩
      · exact hc.elim
      · exact hc.elim
    · refine Leaves.bind (P := fun y => Box.Same P U b y.2) (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)) fun y hy =>
        (ih y.1 (hp y.1) y.2).mono fun z hz => ⟨hz.1.trans hy.1, hz.2.trans hy.2⟩
theorem BoxOk.same {g : State P I} {b b' : Box P U} (h : BoxOk g b) (e : Box.Same P U b b') : BoxOk g b' := by
  obtain ⟨e1, e2⟩ := e
  exact ⟨e1 ▸ h.1, fun k m hm => by rw [e2] at hm; rw [e1]; exact h.2 k m hm⟩
variable (P U) in
/-- A handle's secret was made under a label. -/
def Box.Commits (b b' : Box P U) (h : Handle P U) (x : Label) : Prop :=
  b'.used = h :: b.used ∧ ∃ m, b'.made = update b.made h (some m) ∧ m.1 = x
theorem boxed_commitAt (J) (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b) (b : Box P U) :
    Leaves (fun y => (y.1 = none ∧ Box.Same P U b y.2) ∨ ∃ h, handle P U ℓ k = some h ∧ y.1.isSome ∧ Box.Commits P U b y.2 h x)
      (boxed P I U J (commitAt P I U ℓ k x p f) b) := by
  unfold commitAt
  split
  next h e =>
    refine Leaves.bind (leaves_via ?_ _) fun y hy => hy
    simp only [Veiled.lateHost]
    split_ifs with u j
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact fun v => .inr ⟨h, e, rfl, rfl, ⟨x, v.1, v.2, p, f⟩, by convert rfl, rfl⟩
    · exact fun w v => .inr ⟨h, e, rfl, rfl, ⟨x, v.1, f w + v.2, PMF.pure w, f⟩, by convert rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
theorem BoxOk.hide' {g : State P I} {b b' : Box P U} (h : BoxOk g b) (e : b'.used = b.used)
    (m : ∀ k, b'.made k = b.made k ∨ b'.made k = none) : BoxOk g b' := by
  refine ⟨e ▸ h.1, fun k n hn => ?_⟩
  rw [e]
  rcases m k with m | m
  · rw [m] at hn; exact h.2 k n hn
  · rw [m] at hn; cases hn
theorem BoxOk.commit {g g' : State P I} {b b' : Box P U} (ok : BoxOk g b) {k : Handle P U} {x : Label}
    (c : Box.Commits P U b b' k x) (l : g.Later g') (new : ∃ r, g'.runs k.1.val = some r ∧ labelOf r k.2.val = some x) :
    BoxOk g' b' := by
  obtain ⟨cu, m, cm, rfl⟩ := c
  have ok' := ok.later l
  refine ⟨fun h hu => ?_, fun h n hn => ?_⟩
  · rw [cu] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · obtain ⟨r, e, -⟩ := new; exact ⟨r, e⟩
    · exact ok'.1 _ hu
  · rw [cm] at hn
    by_cases hk : h = k
    · subst hk
      simp only [update_self, Option.some.injEq] at hn
      subst hn
      exact ⟨cu ▸ List.mem_cons_self, new⟩
    · rw [update_of_ne hk] at hn
      obtain ⟨hu, r⟩ := ok'.2 h n hn
      exact ⟨cu ▸ List.mem_cons_of_mem _ hu, r⟩
/-! ## The runs stay well formed, and each run keeps what it has -/
theorem Onward.trans' {g g' g'' : State P I} (h : Onward g g') (h' : Onward g' g'') : Onward g g'' := fun G =>
  ⟨(h G).1.trans (h' (h G).2).1, (h' (h G).2).2⟩
theorem keeps_core {r r' : Run I.PK P.b} {α : Type} (e' : Except Abort α) (p : r'.p = r.p) (L : r'.L = r.L) (h : r'.h = r.h)
    (i : r'.i = r.i) (o : r'.opened = r.opened) (k : r'.key = r.key) : Keeps P r (e', r') :=
  ⟨⟨p, L, h, i, fun _ h' => o ▸ h', fun _ h' => k ▸ h'⟩, fun ⟨g1, g2, g3⟩ => ⟨L ▸ g1, L ▸ g2, fun o' ho => by
    rw [o] at ho; rw [L, i]; exact g3 o' ho⟩⟩
theorem keeps_op (q : Run I.PK P.b) {α : Type} (e : Except Abort α) (x : Seed) : Keeps P q (e, { q with op := x }) :=
  keeps_core e rfl rfl rfl rfl rfl rfl
theorem keeps_nonces (q : Run I.PK P.b) {α : Type} (e : Except Abort α) (f : ℕ → Option (Nonce P.b)) :
    Keeps P q (e, { q with nonces := f }) :=
  keeps_core e rfl rfl rfl rfl rfl rfl
theorem keeps_trans {r q q' : Run I.PK P.b} {α β : Type} {e : Except Abort α} {e' : Except Abort β} (k : Keeps P r (e, q))
    (k' : Keeps P q (e', q')) : Keeps P r (e', q') :=
  ⟨⟨k'.1.p.trans k.1.p, k'.1.L.trans k.1.L, k'.1.h.trans k.1.h, k'.1.i.trans k.1.i, fun o h => k'.1.opened o (k.1.opened o h),
    fun t h => k'.1.key t (k.1.key t h)⟩, fun g => k'.2 (k.2 g)⟩
theorem onward_put {s : Held P I} {ℓ r r'} (e : s.2.runs ℓ = some r) {α : Type} {e' : Except Abort α} (k : Keeps P r (e', r')) :
    Onward s.2 (s.put ℓ r').2 := onward_update e ⟨k.1, k.2⟩
theorem onward_log (g : State P I) (log) : Onward g { g with log := log } := fun G =>
  ⟨⟨rfl, fun _ h => h, le_rfl, fun _ r e => ⟨r, e, .refl r⟩⟩, G⟩
theorem onward_next (g : State P I) : Onward g { g with next := g.next + 1 } := fun G =>
  ⟨⟨rfl, fun _ h => h, Nat.le_succ _, fun _ r e => ⟨r, e, .refl r⟩⟩, fun m q hq => ⟨Nat.lt_succ_of_lt (G m q hq).1, (G m q hq).2⟩⟩
theorem onward_new (g : State P I) {r : Run I.PK P.b} (hr : r.Good P) :
    Onward g { g with runs := update g.runs g.next (some r), next := g.next + 1 } := fun G => by
  have none : g.runs g.next = none := by
    cases e : g.runs g.next with
    | none => rfl
    | some q => exact absurd (G _ q e).1 (Nat.lt_irrefl _)
  refine ⟨⟨rfl, fun _ h => h, Nat.le_succ _, fun m q hq => ?_⟩, fun m q hq => ?_⟩
  · have ne : m ≠ g.next := fun c => by rw [c, none] at hq; cases hq
    exact ⟨q, (update_of_ne ne ..).trans hq, .refl q⟩
  · by_cases e : m = g.next
    · subst e
      obtain rfl := Option.some.inj ((update_self _ _ g.runs).symm.trans hq)
      exact ⟨Nat.lt_succ_self _, hr⟩
    · have := G m q ((update_of_ne e ..).symm.trans hq)
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
theorem onward_fold {Q : Type} {R : Q → Type} (l : List ℕ) {f : Held P I → ℕ → Prog Q R (Held P I)}
    (hf : ∀ s k, Leaves (fun y => Onward s.2 y.2) (f s k)) (s : Held P I) :
    Leaves (fun y => Onward s.2 y.2) (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact onward_same _
  | cons k l ih => exact Leaves.bind (hf s k) fun y hy => (ih y).mono fun z hz => Onward.trans' hy hz
theorem onward_showRun (s : Held P I) (ℓ : ℕ) : Leaves (fun y => Onward s.2 y.2) (showRunBox P I U s ℓ) := by
  unfold showRunBox
  split
  · exact onward_same _
  next r e =>
  split
  · exact Leaves.map _ (leaves_seq _ fun _ => onward_put e (keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl))
  · refine onward_fold _ (fun s k => ?_) s
    split
    next r e =>
      split
      · split_ifs
        · exact onward_same _
        · exact Leaves.map _ (leaves_seq _ fun _ => onward_put e (keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl))
      · exact onward_same _
    · exact onward_same _
theorem onward_step (x : Move P I) (s : Held P I) : Leaves (fun y => Onward s.2 y.2.2) (Plan.step P I x s) :=
  Leaves.map _ (leaves_via (onward_host (a := s.1.1) x s.2) _)
theorem onward_boxHost (x : Move P I) (s : Held P I) : Leaves (fun y => Onward s.2 y.2.2) (boxHost P I U x s) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => onward_same _) _)
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs with c
      · refine leaves_seq _ fun _ => leaves_seq _ fun v => ?_
        split
        · exact onward_new s.2 ⟨c.2.1, c.2.2.1, fun o ho => by cases ho⟩
        · exact onward_next s.2
      · exact onward_same _
    · exact onward_same _
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact onward_same _
      · refine Leaves.bind (leaves_via (keeps_open S ds salt sum terms r) _) fun y k => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ =>
            onward_put e (keeps_trans k (keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl)))
        · exact onward_put e k
    · exact onward_same _
  | commit ℓ =>
    simp only [boxHost]
    split
    next r e =>
      refine leaves_ite (fun _ => onward_same _) fun _ => ?_
      split
      · refine leaves_ite (fun _ => leaves_seq _ fun c => ?_) fun _ => onward_same _
        split
        · exact onward_put e (keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl)
        · exact onward_same _
      · exact onward_same _
    · exact onward_same _
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    next r e =>
      split_ifs
      · exact onward_same _
      · refine Leaves.bind (leaves_via (keeps_reveal n salt ds sum ctx M r) _) fun y k => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => Onward.trans' (onward_log s.2 _)
            (onward_put (s := (s.1, { s.2 with log := _ })) e (keeps_trans k (keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl))))
        · exact onward_put e k
    · exact onward_same _
  | finish ℓ ops => exact leaves_via (onward_step _ s) _
  | answer ℓ n ops => exact leaves_via (onward_step _ s) _
  | other p ctx M => exact leaves_via (onward_step _ s) _
  | corrupt p =>
    simp only [boxHost]
    exact Leaves.bind (onward_fold _ (onward_showRun (U := U)) s) fun t ht =>
      leaves_via ((onward_step _ t).mono fun y hy => Onward.trans' ht hy) _
theorem good_boxHost (x : Move P I) (s : Held P I) (G : s.2.Good) : Leaves (fun y => y.2.2.Good) (boxHost P I U x s) :=
  (onward_boxHost x s).mono fun _ h => (h G).2
theorem boxOk_quiet {α : Type} (J) {p : Steps.Boxed P I U α} (hp : Mute p) {X : α → State P I} {g : State P I}
    (hx : Leaves (fun a => g.Later (X a)) p) (b : Box P U) (ok : BoxOk g b) :
    Leaves (fun y => BoxOk (X y.1) y.2) (boxed P I U J p b) :=
  ((boxed_quiet J hp b).and (leaves_boxed hx J b)).mono fun _ ⟨s, l⟩ => (ok.same s).later l
/-- **The box's secrets in a move.** -/
theorem boxOk_boxHost (J) (x : Move P I) (s : Held P I) (G : s.2.Good) (b : Box P U) (ok : BoxOk s.2 b) :
    Leaves (fun y => BoxOk y.1.2.2 y.2) (boxed P I U J (Steps.boxHost P I U x s) b) := by
  have lat (x : Move P I) : Leaves (fun y => s.2.Later y.2.2) (boxHost P I U x s) := (onward_boxHost x s).mono fun _ h => (h G).1
  have calm (x : Move P I) (hq : Mute (Steps.boxHost P I U x s)) :
      Leaves (fun y => BoxOk y.1.2.2 y.2) (boxed P I U J (Steps.boxHost P I U x s) b) :=
    boxOk_quiet J hq (lat x) b ok
  cases x with
  | point x => exact calm _ (quiet_map _ (quiet_route x))
  | offer p L i =>
    simp only [Steps.boxHost]
    split
    · split_ifs with c
      · rw [boxed_then]
        refine Leaves.bind (boxed_quiet J (quiet_routeOwn _) b) fun y hy => ?_
        rw [boxed_then]
        refine Leaves.bind (boxed_commitAt J _ _ _ _ _ y.2) fun z hz => ?_
        have ok' := ok.same hy
        rcases hz with ⟨e, hs⟩ | ⟨h, he, hv, hc⟩
        · rw [e]
          exact (ok'.same hs).later (onward_next s.2 G).1
        · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 hv
          rw [ev]
          have hl : h.1.val = s.2.next ∧ h.2.val = 0 := by
            unfold handle at he; split_ifs at he with c; cases he; exact ⟨rfl, rfl⟩
          refine ok'.commit hc (onward_new s.2 (r := ⟨p, L, y.1, i, 0, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩)
            ⟨c.2.1, c.2.2.1, fun o ho => by cases ho⟩ G).1
            ⟨⟨p, L, y.1, i, 0, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩, ?_, ?_⟩
          · simp only [hl.1, update_self]
          · simp only [hl.2, labelOf, if_true]
      · exact ok
    · exact ok
  | «open» ℓ S ds salt sum terms =>
    refine ((boxed_hides J ?_ b).and (leaves_boxed (lat _) J b)).mono fun y ⟨hb, l⟩ => (ok.hide' hb.1 hb.2).later l
    simp only [Steps.boxHost]
    split
    · split_ifs
      · trivial
      · exact Hides.bind (quiet_own _).hides fun y => by
          split
          · exact Hides.bind (quiet_notes _ _ _).hides fun _ => Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial)
              fun _ => trivial
          · trivial
    · trivial
  | commit ℓ =>
    simp only [Steps.boxHost]
    split
    next r e =>
      split_ifs
      · exact ok
      · split
        next o ho =>
          · rw [boxed_then]
            refine Leaves.bind (boxed_commitAt J _ _ _ _ _ b) fun z hz => ?_
            rcases hz with ⟨ev, hs⟩ | ⟨h, he, hv, hc⟩
            · rw [ev]; exact ok.same hs
            · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 hv
              rw [ev]
              have hl : h.1.val = ℓ ∧ h.2.val = r.made + 1 := by
                unfold handle at he; split_ifs at he with c; cases he; exact ⟨rfl, rfl⟩
              let r' : Run I.PK P.b := { r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 }
              have kc : Keeps P r (Except.ok (), r') := keeps_core (Except.ok ()) rfl rfl rfl rfl rfl rfl
              refine ok.commit hc (onward_put e kc G).1 ⟨r', ?_, ?_⟩
              · simp only [hl.1, Held.put, update_self, r']
              · simp only [hl.2, labelOf, Nat.succ_ne_zero, if_false, ho, Option.map_some, r']
        · exact ok
      · split <;> exact ok
    · exact ok
  | reveal ℓ n salt ds sum ctx M =>
    refine ((boxed_hides J ?_ b).and (leaves_boxed (lat _) J b)).mono fun y ⟨hb, l⟩ => (ok.hide' hb.1 hb.2).later l
    simp only [Steps.boxHost]
    split
    · split_ifs
      · trivial
      · exact Hides.bind (quiet_own _).hides fun y => by
          split
          · exact Hides.bind (quiet_notes _ _ _).hides fun _ => Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial)
              fun _ => trivial
          · trivial
    · trivial
  | finish ℓ ops => exact calm _ (quiet_own _)
  | answer ℓ n ops => exact calm _ (quiet_own _)
  | other p ctx M => exact calm _ (quiet_own _)
  | corrupt p =>
    refine ((boxed_hides J ?_ b).and (leaves_boxed (lat _) J b)).mono fun y ⟨hb, l⟩ => (ok.hide' hb.1 hb.2).later l
    simp only [Steps.boxHost]
    exact Hides.bind (hides_fold _ s) fun t => (quiet_own _).hides

/-! ## The layer's moves -/
theorem raise_box (d : Desk P I U) (c f) : (d.raise c f).b = d.b := by unfold Desk.raise; split_ifs <;> rfl
theorem raise_flag_eq (d : Desk P I U) (c : Prop) (f : Flag) : (d.raise c f).flag = if d.flag = .fair ∧ c then f else d.flag := by
  unfold Desk.raise; split_ifs <;> rfl
theorem record_sb (d : Desk P I U) (c ℓ n k) : (d.record c ℓ n k).s = d.s ∧ (d.record c ℓ n k).b = d.b := by
  unfold Desk.record; exact ⟨raise_s .., raise_box ..⟩
/-- The desk's box keeps its secrets where they belong. -/
def Desk.Ok (d : Desk P I U) : Prop := BoxOk d.s.2 d.b
theorem ok_after (d : Desk P I U) (s b) (h : BoxOk s.2 b) : (d.after s b).Ok := by
  unfold Desk.Ok Desk.after; rw [raise_s, raise_box]; exact h
theorem ok_raise {d : Desk P I U} (h : d.Ok) (c f) : (d.raise c f).Ok := by unfold Desk.Ok; rw [raise_s, raise_box]; exact h
theorem ok_plain (J) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) (h : d.Ok) : Leaves (fun y => y.2.Ok) (plain P I J x d) :=
  Leaves.map _ ((boxOk_boxHost J x d.s G d.b h).mono fun _ hy => ok_after d _ _ hy)
theorem showAs_box (b : Box P U) (ℓ k x d pad) : Leaves (fun y => y.2.used = b.used ∧ ∀ h, y.2.made h = b.made h ∨ y.2.made h = none)
    (showAs P I b ℓ k x d pad) := by
  unfold showAs
  refine leaves_seq _ fun n => ⟨rfl, fun h => ?_⟩
  cases handle P U ℓ k with
  | none => exact .inl rfl
  | some k' =>
    by_cases e : h = k'
    · subst e; exact .inr (update_self ..)
    · exact .inl (update_of_ne e ..)
theorem ok_openTarget {ℓ S ds salt sum terms r} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (G : d.s.2.Good) (h : d.Ok) :
    Leaves (fun y => y.2.Ok) (openTarget P I ℓ S ds salt sum terms r d) := by
  refine Leaves.bind ((boxed_quiet ∅ (quiet_own _) d.b).and (leaves_boxed (leaves_via (keeps_open S ds salt sum terms r) _) ∅ d.b))
    fun y ⟨hy, k⟩ => ?_
  split
  · refine Leaves.bind ((boxed_quiet ∅ (quiet_notes _ _ _) y.2).map _) fun b hb => ?_
    refine leaves_seq _ fun _ => leaves_seq _ fun _ => Leaves.bind (showAs_box _ _ _ _ _ _) fun z hz => ?_
    exact ok_after _ _ _ ((((h.same hy).same hb).hide' hz.1 hz.2).later
      (onward_put e (keeps_trans k (keeps_op y.1.2 (Except.ok ()) z.1)) G).1)
  · exact ok_after _ _ _ ((h.same hy).later (onward_put e k G).1)
theorem ok_revealTarget {ℓ n salt ds sum ctx M r} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (G : d.s.2.Good) (h : d.Ok) :
    Leaves (fun y => y.2.Ok) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  refine Leaves.bind ((boxed_quiet ∅ (quiet_own _) d.b).and
    (leaves_boxed (leaves_via (keeps_reveal n salt ds sum ctx M r) _) ∅ d.b)) fun y ⟨hy, k⟩ => ?_
  split
  · refine Leaves.bind ((boxed_quiet ∅ (quiet_notes _ _ _) y.2).map _) fun b hb => ?_
    refine leaves_seq _ fun _ => leaves_seq _ fun _ => Leaves.bind (showAs_box _ _ _ _ _ _) fun z hz => ?_
    refine ok_raise (ok_after d (Held.put (d.s.1, { d.s.2 with log := _ }) ℓ _) z.2 ?_) _ _
    refine (((h.same hy).same hb).hide' hz.1 hz.2).later ?_
    refine (Onward.trans' (onward_log d.s.2 ?lg)
      (onward_put (s := (d.s.1, { d.s.2 with log := ?lg })) e (keeps_trans k (keeps_nonces y.1.2 (Except.ok ()) ?nf))) G).1
  · exact ok_after _ _ _ ((h.same hy).later (onward_put e k G).1)
/-- **The box's secrets in a move of the layer.** -/
theorem ok_host (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) (h : d.Ok) :
    Leaves (fun y => y.2.Ok) (host P I J pick start x d) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  | offer p L i =>
    refine Leaves.map _ ((ok_plain _ _ d G h).mono fun y hy => ?_)
    dsimp only
    split_ifs <;> exact hy
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    next r e =>
      split_ifs
      · exact ok_openTarget e G h
      · exact ok_plain _ _ d G h
    · exact ok_plain _ _ d G h
  | commit ℓ => exact ok_plain _ _ d G h
  | finish ℓ ops => exact Leaves.map _ ((ok_plain _ _ d G h).mono fun y hy => ok_raise hy _ _)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map (P := fun y : Except Abort Seed × Desk P I U => y.2.Ok) _ ?_
      have k : ∀ (c : Prop) (y : Except Abort Seed × Desk P I U), y.2.Ok →
          (if y.1.isOk then y.2.record c ℓ n r.count else y.2).Ok := fun c y hy => by
        split_ifs
        · unfold Desk.Ok; rw [(record_sb y.2 c ℓ n r.count).1, (record_sb y.2 c ℓ n r.count).2]; exact hy
        · exact hy
      split_ifs
      · refine (ok_revealTarget e G h).mono ?_; intro y hy; exact k _ y hy
      · exact Leaves.mono (P := fun y : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U => y.2.Ok)
          (ok_plain J _ d G h) fun y hy => k _ y hy
    · exact ok_plain _ _ d G h
  | answer ℓ n ops =>
    refine Leaves.bind (ok_plain _ _ d G h) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p => exact Leaves.map _ ((ok_plain _ _ d G h).mono fun y hy => ok_raise hy _ _)
  | other p ctx M => exact ok_plain _ _ d G h
/-- The group is that of run `u`, and is set once run `u` is made. -/
def GrpOk (u : ℕ) (d : Desk P I U) : Prop := who d.s.2 u = d.grp
theorem grpOk_host (J) (u start : ℕ) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) (hg : GrpOk u d) :
    Leaves (fun y => GrpOk u y.2) (host P I J u start x d) := by
  by_cases hx : Move.isOffer' x
  · cases x with
    | offer p L i =>
      refine (made_host J u start p L i d).mono fun y hy => ?_
      obtain ⟨-, h⟩ := hy
      unfold GrpOk
      by_cases c : y.1.isOk
      · simp only [if_pos c] at h
        obtain ⟨m, e⟩ := h
        rw [m.who, e]
        by_cases n : u = d.s.2.next
        · subst n
          have none : d.grp = none := by
            rw [← hg]; unfold who
            cases k : d.s.2.runs d.s.2.next with
            | none => rfl
            | some r => exact absurd (G _ r k).1 (Nat.lt_irrefl _)
          rw [if_pos rfl, if_pos ⟨none, rfl⟩]
        · rw [if_neg n, if_neg (fun c => n c.2.symm)]; exact hg
      · simp only [if_neg c] at h
        obtain ⟨m, -, e⟩ := h
        rw [m.who, e]; exact hg
    | _ => exact hx.elim
  · exact (calm_host J u start x hx d).mono fun y ⟨c, h⟩ => by unfold GrpOk; rw [c.1.who, h.1]; exact hg

theorem good_plain (J) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) : Leaves (fun y => y.2.s.2.Good) (plain P I J x d) :=
  (leaves_plain (X := fun _ g => g.Good) J (good_boxHost x d.s G)).mono fun _ h => h.1
theorem good_openTarget {ℓ S ds salt sum terms r} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (G : d.s.2.Good) :
    Leaves (fun y => y.2.s.2.Good) (openTarget P I ℓ S ds salt sum terms r d) := by
  refine Leaves.bind (leaves_boxed (leaves_via (keeps_open S ds salt sum terms r) _) ∅ d.b) fun y k => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
    show ((Desk.after _ _ _).s.2.Good)
    rw [(holds_after ..).2]; exact (onward_put e (keeps_trans k (keeps_op y.1.2 (Except.ok ()) _)) G).2
  · show ((Desk.after _ _ _).s.2.Good)
    rw [(holds_after ..).2]; exact (onward_put e k G).2
theorem good_revealTarget {ℓ n salt ds sum ctx M r} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (G : d.s.2.Good) :
    Leaves (fun y => y.2.s.2.Good) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  refine Leaves.bind (leaves_boxed (leaves_via (keeps_reveal n salt ds sum ctx M r) _) ∅ d.b) fun y k => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
    show ((Desk.raise (Desk.after _ _ _) _ _).s.2.Good)
    rw [raise_s, (holds_after ..).2]
    exact (Onward.trans' (onward_log d.s.2 _)
      (onward_put (s := (d.s.1, { d.s.2 with log := _ })) e (keeps_trans k (keeps_nonces y.1.2 (Except.ok ()) _))) G).2
  · show ((Desk.after _ _ _).s.2.Good)
    rw [(holds_after ..).2]; exact (onward_put e k G).2
theorem good_host (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) :
    Leaves (fun y => y.2.s.2.Good) (host P I J pick start x d) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => G) _)
  | offer p L i =>
    refine Leaves.map _ ((good_plain _ _ d G).mono fun y hy => ?_)
    dsimp only
    split_ifs <;> exact hy
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    next r e =>
      split_ifs
      · exact good_openTarget e G
      · exact good_plain _ _ d G
    · exact good_plain _ _ d G
  | commit ℓ => exact good_plain _ _ d G
  | finish ℓ ops => exact Leaves.map _ ((good_plain _ _ d G).mono fun y hy => by
      show (Desk.raise _ _ _).s.2.Good; rw [raise_s]; exact hy)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map (P := fun y : Except Abort Seed × Desk P I U => y.2.s.2.Good) _ ?_
      have k : ∀ (c : Prop) (y : Except Abort Seed × Desk P I U), y.2.s.2.Good →
          (if y.1.isOk then y.2.record c ℓ n r.count else y.2).s.2.Good := fun c y hy => by
        split_ifs
        · rw [(record_sb y.2 c ℓ n r.count).1]; exact hy
        · exact hy
      split_ifs
      · refine (good_revealTarget e G).mono ?_; intro y hy; exact k _ y hy
      · exact Leaves.mono (P := fun y : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U => y.2.s.2.Good)
          (good_plain J _ d G) fun y hy => k _ y hy
    · exact good_plain _ _ d G
  | answer ℓ n ops =>
    refine Leaves.bind (good_plain _ _ d G) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p => exact Leaves.map _ ((good_plain _ _ d G).mono fun y hy => by
      show (Desk.raise _ _ _).s.2.Good; rw [raise_s]; exact hy)
  | other p ctx M => exact good_plain _ _ d G

/-! ## Each run's place holds its party's key, and a fair flag means no twins -/
/-- Each run's place holds its party's identity key. -/
def KeyOk (g : State P I) : Prop := ∀ ℓ r, g.runs ℓ = some r → ∃ k, g.keys[r.p]? = some k ∧ r.L.key r.i = some k.1
theorem KeyOk.later {g g' : State P I} (h : KeyOk g) (l : g.Later g') (fresh : ∀ ℓ r', g'.runs ℓ = some r' → ∃ r, g.runs ℓ = some r) :
    KeyOk g' := fun ℓ r' e' => by
  obtain ⟨r, e⟩ := fresh ℓ r' e'
  obtain ⟨r'', e'', l'⟩ := l.runs ℓ r e
  rw [e'] at e''; obtain rfl := Option.some.inj e''
  obtain ⟨k, hk, hL⟩ := h ℓ r e
  exact ⟨k, by rw [l.keys, l'.p]; exact hk, by rw [l'.L, l'.i]; exact hL⟩
/-- A move keeps each run's key at its place. -/
theorem keyOk_boxHost (x : Move P I) (s : Held P I) (G : s.2.Good) (hk : KeyOk s.2) :
    Leaves (fun y => KeyOk y.2.2) (boxHost P I U x s) := by
  by_cases c : Move.isOffer' x
  · cases x with
    | offer p L i =>
      simp only [boxHost]
      split
      next k ek =>
        split_ifs with c
        · refine leaves_seq _ fun h => leaves_seq _ fun v => ?_
          split
          · intro ℓ r e
            by_cases n : ℓ = s.2.next
            · subst n
              obtain rfl := Option.some.inj ((update_self _ _ s.2.runs).symm.trans e)
              exact ⟨k, ek, c.2.2.2⟩
            · exact hk ℓ r ((update_of_ne n ..).symm.trans e)
          · exact hk
        · exact hk
      · exact hk
    | _ => exact c.elim
  · refine ((calm_boxHost x c s).and (onward_boxHost x s)).mono fun y ⟨k, o⟩ => hk.later (o G).1 fun ℓ r' e' => ?_
    have w := k.1.1.who ℓ
    unfold who at w
    rw [e'] at w
    cases e : s.2.runs ℓ with
    | none => rw [e] at w; cases w
    | some r => exact ⟨r, rfl⟩
/-- A fair flag means that no two runs are twins. -/
def Desk.FairOk (d : Desk P I U) : Prop := d.flag = .fair → ¬ Twins d.s.2
theorem fairOk_after (d : Desk P I U) (s : Held P I) (b : Box P U) : (d.after s b).FairOk := by
  intro f t
  have ts : Twins s.2 := by unfold Desk.after at t; rw [raise_s] at t; exact t
  unfold Desk.after at f
  rw [raise_flag_eq] at f
  dsimp only at f
  by_cases c : d.flag = .fair ∧ (b.lost ∨ Twins s.2)
  · rw [if_pos c] at f; exact absurd f (fun e => Flag.noConfusion e)
  · rw [if_neg c] at f; exact c ⟨f, .inr ts⟩
theorem FairOk.raise {d : Desk P I U} (h : d.FairOk) (c : Prop) (f : Flag) : (d.raise c f).FairOk := fun e t => by
  rw [raise_s] at t
  rw [raise_flag_eq] at e
  by_cases c' : d.flag = .fair ∧ c
  · exact h c'.1 t
  · rw [if_neg c'] at e; exact h e t
end Nilas.U
