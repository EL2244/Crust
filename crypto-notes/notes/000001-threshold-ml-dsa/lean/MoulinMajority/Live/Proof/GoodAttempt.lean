import MoulinMajority.Live.Proof.Invariant
/-! # A good attempt of a completed session gives a valid signature -/
open Moulin.Engine MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Live
open Classical Finset Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {E E' : Party G → ℕ → Prop} {s : State G} {z : St (Mid G g)}

theorem onceEnterW (wide : Bool → X Vals) (h : s.Once E) (e : Entry G) (ok : e.transcript.task.Ok) (new : ¬ E e.party e.runNo)
    (le : ∀ j no, E j no → E' j no) (hE : E' e.party e.runNo) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, r.2.Once E' := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  refine ((h.mono le).add (a := e.run s u) hE rfl).ends (add_get ..) rfl (owes_entry e ok) fun _ =>
    ⟨fun y hy e₁ e₂ => new ?_, fun c' a' ha' n e₁ e₂ => absurd ?_ new⟩
  · have := h.recs y hy
    rwa [e₁, e₂] at this
  · have lt : c' < s.runs.length := by
      have := (List.getElem?_eq_some_iff.1 ha').1
      simp only [State.add, List.length_append, List.length_singleton] at this
      omega
    have := h.runs a' (List.mem_of_getElem? ((List.getElem?_append_left lt).symm.trans ha'))
    rwa [e₁, e₂] at this
theorem onceAnswerW (wide : Bool → X Vals) (h : s.Once E) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, r.2.Once E := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.Once E) : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, r.2.Once E :=
    fun r hr => by rw [Up.fixed_pure, PMF.mem_support_pure_iff] at hr; rwa [hr]
  have goes {c a p o} {s' : State G} (h : s'.Once E) (ha : s'.runs[c]? = some a) (hw : a.wait = none) (hp : Owes a.own.1 p o)
      (sole : o = true → s'.Sole c a.party a.own.1) : ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, r.2.Once E :=
    fun r hr => by
      rw [fixed_settle g _ _ _ ha, PMF.mem_support_pure_iff] at hr
      exact hr ▸ h.ends ha hw hp sole
  cases x with
  | ora z => exact same h
  | look => exact same h
  | next c r p =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have put : (s.put c (a.took r)).Once E := h.put rfl rfl (put_get ha _) (fun c' n => List.getElem?_set_ne n.symm)
      (h.runs a (List.mem_of_getElem? ha)) (.inl (OnlineRun.owes_none rfl _))
    split
    · exact same h
    · exact same put
    rename_i P hP
    obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 hP
    rcases h.owes c a ha with h' | h'
    · exact goes put (put_get ha _) rfl (h' k hk _ _) nofun
    · exact goes put (put_get ha _) rfl (h'.1 k hk _ _) fun _ =>
        ⟨h'.2.1, fun c' a' ha' n => h'.2.2 c' a' ((List.getElem?_set_ne n.symm).symm.trans ha') n⟩
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    rename_i a ha
    split
    · split_ifs
      · rename_i pool _ _
        have put : (s.put c (a.left pool ts)).Once E := h.put rfl rfl (put_get ha _) (fun c' n => List.getElem?_set_ne n.symm)
          (h.runs a (List.mem_of_getElem? ha)) (h.owes c a ha)
        have add := put.add (a := a.wave ts msg) (h.runs a (List.mem_of_getElem? ha)) rfl
        exact goes ⟨add.runs, add.recs, add.owes, add.single, add.reports⟩ (waved_get ..) rfl
          ((owes_signing _ _ _ _ _).map _) nofun
      · exact same h
    · exact same h

structure CrossesM (z : St (Mid G g)) (c : ℕ) (r : Broadcast G) (p : Private G) (a b : PrepRun G) (κ : PrepResult G) (I : SessionId G)
    (x : Response G) (z' : St (Mid G g)) : Prop where
  get : z.1.runs[c]? = some a
  hears : z.1.hears c r p = some (.inr (.done κ))
  form : ∃ v, (¬ Draws a → v = a.own.2) ∧ b = { heard a r p v with result := some κ }
  rid : b.transcript.sid = some I
  runs : z'.1.runs = z.1.runs.set c b
  tags : z'.1.tags = z.1.tags
  first : ((z.1.committed.lookup I).isSome ∧ z'.1.committed = z.1.committed ∧ z'.2.2 = z.2.2) ∨ (z.1.committed.lookup I = none ∧
    (∃ v, z'.1.committed = z.1.committed ++ [(I, v)]) ∧ (z'.2.2 = false → z.2.2 = false))
  enter : (x, z'.2.1) ∈ (fixed g (State.enter (plainHooks midWide) (z'.1.entryAt I b κ) z.2.1)).support

theorem drawn_mid {w : World G} {d : Transcript G} {s r} (h : r ∈ (w.drawn (midMode g) d s).support) :
    r.2 = s ∧ r.1.runs = w.runs ∧ r.1.tags = w.tags ∧ r.1.committed = w.committed := by
  unfold World.drawn at h
  rcases e : d.sid with _ | I
  · rw [e] at h; cases name_laws_pure.1 h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [e] at h
    dsimp only at h
    split_ifs at h with hl
    · cases name_laws_pure.1 h; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := name_laws_map.1 h
      exact ⟨(pick_state hy : y.2 = s), rfl, rfl, rfl⟩
theorem first_mid {w : World G} {a κ} {s : (Mid G g).σ} {r} (h : r ∈ ((midMode g).firstCommit w a κ s).support) :
    r.2.1 = s.1 ∧ (r.2.2 = false → s.2 = false) := by
  have := mid_first_state w a κ s r h
  by_cases hs : w.Sound Task.plan a.transcript
  · simp only [hs, if_true] at this; rw [this]; exact ⟨rfl, id⟩
  · simp only [hs, if_false] at this; rw [this]; exact ⟨rfl, nofun⟩

theorem mid_reply {c r p y} (h : y ∈ (step Task.plan (midMode g) (.reply c r p) z).support) :
    (Still (g := g) z y.2 ∧ ∀ κ, z.1.hears c r p ≠ some (.inr (.done κ))) ∨ ∃ a b κ I, CrossesM z c r p a b κ I y.1 y.2 := by
  obtain ⟨x, w', s'⟩ := y
  rw [mem_step] at h
  dsimp only at h ⊢
  rcases e : z.1.hears c r p with _ | x' | q
  · rw [answer_reply_none _ _ _ e] at h
    cases name_laws_pure.1 h; exact .inl ⟨Still.refl (g := g) z, nofun⟩
  · obtain ⟨a, ha⟩ := hears_inl e
    rw [answer_reply_word _ _ _ ha e] at h
    cases name_laws_pure.1 h; exact .inl ⟨still_set (g := g) ha rfl rfl rfl rfl rfl, nofun⟩
  obtain ⟨a, ha, -⟩ := hears_inr.1 e
  rw [answer_reply _ _ _ ha e] at h
  obtain ⟨⟨w₁, s₁⟩, h₁, h⟩ := name_laws_bind.1 h
  obtain ⟨rfl, e1, e2, e3⟩ := drawn_mid h₁
  obtain ⟨⟨v, s₂⟩, h₂, h⟩ := name_laws_bind.1 h
  dsimp only at e1 e2 e3 h₂ h
  have hv : s₂ = z.2 ∧ (¬ Draws a → v = a.own.2) := by
    split_ifs at h₂ with hd
    · exact ⟨pick_state h₂, fun n => absurd hd n⟩
    · cases name_laws_pure.1 h₂; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨rfl, hv⟩ := hv
  cases q with
  | ask x k => exact x.elim
  | fail => cases name_laws_pure.1 h; exact .inl ⟨still_set (g := g) ha (congrArg (List.set · c _) e1) e3 rfl rfl rfl, nofun⟩
  | send s k =>
    rw [settle_fly] at h
    cases name_laws_pure.1 h; exact .inl ⟨still_set (g := g) ha (congrArg (List.set · c _) e1) e3 rfl rfl rfl, nofun⟩
  | done κ =>
    obtain ⟨I, hI⟩ : ∃ I, ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid = some I :=
      Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
    rw [settle_done, pass_eq _ _ hI] at h
    obtain ⟨⟨w₃, s₃⟩, h₃, h⟩ := name_laws_bind.1 h
    obtain ⟨⟨x', s₄⟩, h₄, h⟩ := name_laws_map.1 h
    cases h
    obtain ⟨u, hu, e4'⟩ := (PMF.mem_support_map_iff ..).1 h₄
    cases e4'
    refine .inr ⟨a, { heard a r p v with result := some κ }, κ, I, ?_⟩
    unfold World.firstAt at h₃
    split_ifs at h₃ with hl
    · cases name_laws_pure.1 h₃
      exact ⟨ha, e, ⟨v, hv, rfl⟩, hI, by rw [← e1], e2, .inl ⟨e3 ▸ hl, e3, rfl⟩, hu⟩
    · obtain ⟨y, hy, e5⟩ := name_laws_map.1 h₃
      obtain ⟨y1, y2⟩ := first_mid hy
      cases e5
      refine ⟨ha, e, ⟨v, hv, rfl⟩, hI, by rw [← e1], e2, .inr ⟨e3 ▸ Option.not_isSome_iff_eq_none.1 hl,
        ⟨y.1, by rw [← e3]⟩, y2⟩, ?_⟩
      rw [← y1]; exact hu

theorem mid_step {x : Move G} {y} (h : y ∈ (step Task.plan (midMode g) x z).support) : Still (g := g) z y.2 ∨
    (y.2.1 = z.1 ∧ y.2.2.2 = z.2.2 ∧ ∃ (x' : OnlineMove G) (v : x'.Reply), (v, y.2.2.1) ∈ (fixed g (State.answer (plainHooks midWide) x' z.2.1)).support) ∨
    ∃ c r p a b κ I x', CrossesM z c r p a b κ I x' y.2 := by
  cases x with
  | look => rw [step_look, PMF.mem_support_pure_iff] at h; subst h; exact .inl (.refl z)
  | online x =>
    rw [step_after, PMF.mem_support_map_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact .inr (.inl ⟨rfl, rfl, x, v.1, hv⟩)
  | reply c r p => exact (mid_reply h).imp (·.1) fun ⟨a, b, κ, I, h⟩ => .inr ⟨c, r, p, a, b, κ, I, _, h⟩
  | abort c =>
    obtain ⟨x, w', s'⟩ := y
    rw [mem_step, answer_stop, name_laws_pure] at h
    left
    rcases e : z.1.runs[c]? with _ | a <;> rw [e] at h <;> cases h
    · exact Still.refl (g := g) z
    · exact still_set (g := g) e rfl rfl rfl rfl rfl
  | start j t =>
    obtain ⟨x, w', s'⟩ := y
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := name_laws_bind.1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    left
    rw [name_laws_pure] at h
    split_ifs at h with hs <;> cases h
    · refine ⟨rfl, rfl, fun c b hb => ?_⟩
      by_cases hc : c < z.1.runs.length
      · exact .inl ⟨b, (List.getElem?_append_left hc).symm.trans hb, rfl, rfl, rfl⟩
      · dsimp only [World.begun] at hb
        rw [List.getElem?_append_right (not_lt.1 hc)] at hb
        cases List.mem_singleton.1 (List.mem_of_getElem? hb)
        exact .inr ⟨rfl, hs.2.2.2.1⟩
    · exact Still.refl (g := g) z

def MidCore (z : St (Mid G g)) : Prop := z.1.Sane Task.plan ∧ z.2.1.Once z.1.Came
theorem midCore_steady (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) : Steady (midMode (G := G) g) MidCore := fun x z ⟨hs, ho⟩ r hr => by
  have sane := sane_steady hG hρ x z hs r hr
  have grows := grows_step hG hρ hs hr
  have more := ho.mono (World.Came.grows hs.toTidy grows)
  rcases mid_step hr with h | ⟨e, -, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · exact ⟨sane, by rw [h.above]; exact more⟩
  · exact ⟨sane, onceAnswerW midWide more x' _ h⟩
  · obtain ⟨v, -, hb⟩ := h.form
    have b1 : b.party = a.party := by rw [hb]; rfl
    have b2 : b.transcript.task = a.transcript.task := by rw [hb]; rfl
    have b3 : b.result.isSome := by rw [hb]; rfl
    have ha := List.mem_of_getElem? h.get
    have mem : b ∈ r.2.1.runs := by rw [h.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 h.get).1 _
    obtain ⟨a', ha', tk, -⟩ := hears_inr.1 h.hears
    cases h.get.symm.trans ha'
    obtain ⟨k, s, y, hk, -, -, hq⟩ := take_inr.1 tk
    have ne : a.transcript.past ≠ [] := fun e => by
      obtain ⟨s', k', e'⟩ := early_fly hs.toTidy h.get (by simp [e]) hk r' (if s.spread then p.received false else r'.list)
      rw [e'] at hq; cases hq
    have rid : a.transcript.sid = some I := by rw [← h.rid, Glob.rid_suffix b2 (by rw [hb]; exact List.suffix_cons _ _) ne]
    have hI : I ∈ r.2.1.committed.map (·.1) := (sane.passed.2 I).2 ⟨b, mem, h.rid, b3⟩
    refine ⟨sane, onceEnterW midWide ho _ (by
        show b.transcript.afterCommit.task.Ok
        rw [Transcript.after_t, b2]; exact ((hs.runs c a h.get).task.1).after hG) ?_
      (World.Came.grows hs.toTidy grows) ⟨b, mem, rfl, b3, I, h.rid, List.getElem?_idxOf hI⟩ _ h.enter⟩
    rintro ⟨a₀, h0, h1, h2, I₀, h3, h4⟩
    obtain ⟨l, hl⟩ := grows.passed
    have : I₀ = I := by
      have h5 := List.getElem?_idxOf hI
      rw [← hl, List.map_append, List.getElem?_append_left (by rw [← List.map_append, hl]; exact (List.getElem?_eq_some_iff.1 h4).1),
        ← List.map_append, hl] at h5
      exact Option.some.inj (h4.symm.trans h5)
    cases mate_unique hs.toTidy h0 ha (h1.trans b1) (by rw [h3]; rfl) (by rw [h3, rid, this])
    rw [(Glob.kept_spec hs.toTidy ha h2).1] at hk; cases hk
theorem midCore (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) : MidCore z :=
  (midCore_steady hG (planned G hG)).free h ⟨(keeps G _ hG (planned G hG)).1, nofun, nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, nofun⟩
theorem mid_single (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) :
    ∀ j key y y', (j, key, y) ∈ z.2.1.stored → (j, key, y') ∈ z.2.1.stored → y = y' := (midCore hG h).2.single

def goodShort (v : Phase G) : GameState G → Mat → PrepRun G → (Party G → OutputShares) → Pick → Sig → Prop → Prop := fun z A _ o p σ _ =>
  ¬ ∀ s, z.2.Consistent A v.key s → Correct.Short A s (v.y o) p σ
def goodAt (v : Phase G) (z : GameState G) : X Bool := do
  let b ← Correct.fails v (fun z A pick a o => (∃ n, ({ v with no := n } : Phase G).Completed z A pick a o) ∧
    ∃ s, z.2.Consistent A v.key s) (goodShort v) z
  pure b
def validAt (v : Phase G) : X Bool := do
  let A ← call (Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let (some p, some wt) := (pick v.τ, v.digits A v.τ) | pure false
  KeyOnly.accepts hash 55 pk v.msg (Correct.assemble pk wt p (v.z pick p))

theorem valid_of_good (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g)
    (v : Phase G) (hv : fixed g (goodAt v (z.1, z.2.1)) true ≠ 0) :
    let A := g (.a v.key.rho)
    ∃ p wt, Correct.picksAt g v v.τ = some p ∧ v.digits A v.τ = some wt ∧
      Correct.Accepted g (v.key.pk A) v.msg (Correct.assemble (v.key.pk A) wt p (v.z (Correct.picksAt g v) p)) := by
  intro A
  have hv' : fixed g (Correct.fails v (fun z A pick a o => (∃ n, ({ v with no := n } : Phase G).Completed z A pick a o) ∧
      ∃ s, z.2.Consistent A v.key s) (goodShort v) (z.1, z.2.1)) true ≠ 0 := by
    simpa [goodAt, Up.fixed_bind, Up.fixed_pure] using hv
  obtain ⟨p, wt, ok, hp, hw, tk, -, a, o, ⟨⟨n, H⟩, -⟩, bad⟩ := Correct.fails_spec hv'
  refine ⟨p, wt, hp, hw, ?_⟩
  obtain ⟨s, wh, -, sh⟩ := signs_mid (v := { v with no := n }) hG h kept (mid_single hG h) whole H hp hw tk (ok := Correct.Accepted g _ _ _) id
  exact sh (Classical.not_not.1 fun n => bad fun all => n (all s wh))

theorem validAt_eq (v : Phase G) : let A := g (.a v.key.rho); fixed g (validAt v) = match Correct.picksAt g v v.τ, v.digits A v.τ with
    | some p, some wt => fixed g (KeyOnly.accepts hash 55 (v.key.pk A) v.msg (Correct.assemble (v.key.pk A) wt p (v.z (Correct.picksAt g v) p)))
    | _, _ => PMF.pure false := by
  intro A
  have e : fixed g (each 32 fun τ : Fin 32 => (v.digits A τ).elim (pure none)
      (pickOffset v.d.task.row hash A (Up.Table.mu g (v.key.pk A) v.msg))) =
      PMF.pure fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases v.digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A
      (Up.Table.mu g (v.key.pk A) v.msg))) ⟨τ, h⟩ else none) = Correct.picksAt g v := funext fun τ => by
    simp only [Correct.picksAt, Ask.ans, dite_eq_ite, A]
  rw [validAt, Up.fixed_bind, show fixed g (call (Ora.a v.key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, Up.fixed_bind,
    show fixed g (digest hash (v.key.pk A) v.msg) = PMF.pure (Up.Table.mu g (v.key.pk A) v.msg) from rfl, PMF.pure_bind,
    Up.fixed_bind, e, PMF.pure_bind]
  dsimp only
  rw [pk, congrFun pk v.τ]
  cases Correct.picksAt g v v.τ <;> cases v.digits A v.τ <;> rfl

theorem valid_of_goodAt (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g)
    (v : Phase G) (hv : fixed g (goodAt v (z.1, z.2.1)) true ≠ 0) : fixed g (validAt v) true = 1 := by
  obtain ⟨p, wt, hp, hw, acc⟩ := valid_of_good hG h kept whole v hv
  rw [validAt_eq]
  simp only [hp, hw]
  rw [Correct.Accepted] at acc
  rw [Up.fixed_bind, acc, PMF.pure_bind, Up.fixed_pure, PMF.pure_apply, if_pos (by simp)]

section
open MoulinMajority.Correct
variable {w : World G} {s : State G} {ds : List (Due G)} {v : Phase G} {a : PrepRun G} {E : Party G → OutputShares} {pick : ℕ → Option Pick}
theorem taken_crowd (hG : G.Ok) (W : Well w g s ds) (L : Correct.Logged g s (w.crowds ds)) (H : v.Completed (w, s) (g (.a v.key.rho)) pick a E) :
    ∃ D, (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) ∧ (Up.crowdOf w v.no D).t = v.d.task ∧
      (∀ x, x ≠ .wideMask → x ≠ .part → secretOf v.d.task.parties v.d.task.f E x = (Up.crowdOf w v.no D).tot x) ∧
      picksAt g v = (Up.crowdOf w v.no D).pick g v.d v.key ∧
      v.taken (picksAt g v) = (Up.crowdOf w v.no D).taken g v.d v.key ∧ v.attempts = (Up.crowdOf w v.no D).ts v.d := by
  obtain ⟨D, T⟩ := held_tied hG W L H
  obtain ⟨-, S, K, ht⟩ := H.task
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, T.due]; rfl
  have totx (τ) := T.tot (x := .nonce τ) nofun nofun
  have totc (τ) := T.tot (x := .noise τ) nofun nofun
  have dig := T.digits W H.toReady
  set C := Up.crowdOf w v.no D
  have ct : C.t = v.d.task := T.task
  have ok' : v.d.task.Ok := ct ▸ W.tidy.ok hC
  have F (j) (hj : j ∈ v.d.task.parties \ G.corrupt) := (sent_facts W.tidy L hC ht (H.sent j hj)).2.2.2.2.2
  have ts : v.attempts = C.ts v.d := ts_eq T.under T.three
  have msg : v.msg = C.msg v.d := by rw [Phase.msg, head_eq T.under T.three]; rfl
  have cw : v.cw 0 = C.w g v.d v.key := by
    rw [fit_total hG ok' H.fits.1 ((lin_signW _ (C.ts v.d)).cut _) fun j hj => (F j hj).1, Crowd.w]
    simp only [signW, totx]
  have pk : picksAt g v = C.pick g v.d v.key := by
    unfold picksAt Crowd.pick Crowd.mu; dsimp only; rw [dig _ cw, msg, ct]
  have live : v.attempts.filter (picksAt g v · ≠ none) = C.live g v.d v.key := by
    rw [Crowd.live, ts, pk]; congr 1; funext τ; simp [Crowd.c]
  have cb : v.cb 0 = C.acc g v.d v.key := by
    rw [fit_total hG ok' H.fits.2.1 (lin_accPoints C.t _ _) fun j hj => (F j hj).2.1 (ct ▸ (mem_sdiff.1 hj).1), Crowd.acc]
    simp only [accPoints, totc]
  exact ⟨D, hC, ct, fun x h1 h2 => T.tot h1 h2, pk, by rw [Phase.taken, live, cb, Crowd.taken], ts⟩
end

theorem goodAt_of (v : Phase G) (z : GameState G) {a : PrepRun G} {E : Party G → OutputShares}
    (H : v.Completed z (g (.a v.key.rho)) (Correct.picksAt g v) a E) (wh : ∃ s, z.2.Consistent (g (.a v.key.rho)) v.key s) {p wt}
    (hp : Correct.picksAt g v v.τ = some p) (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (Correct.picksAt g v))
    (sh : ∀ s, z.2.Consistent (g (.a v.key.rho)) v.key s → Correct.Short (g (.a v.key.rho)) s (v.y E) p
      (Correct.assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (Correct.picksAt g v) p))) :
    fixed g (goodAt v z) true ≠ 0 := by
  simp only [goodAt, Up.fixed_bind, Up.fixed_pure, PMF.pure_bind]
  rw [Correct.fails_eq]
  simp only [hp, hw]
  rw [Up.fixed_bind]
  intro h0
  rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at h0
  obtain ⟨ok, hok⟩ := (fixed g (KeyOnly.accepts hash 55 (v.key.pk (g (.a v.key.rho))) v.msg _)).support_nonempty
  have := h0 ok
  rw [mul_eq_zero] at this
  rcases this with z1 | z2
  · exact (PMF.mem_support_iff _ _).1 hok z1
  · rw [Up.fixed_pure, PMF.pure_apply, if_pos] at z2
    · exact one_ne_zero z2
    · exact (decide_eq_true ⟨tk, a, E, ⟨⟨v.no, H⟩, wh⟩, fun n => n sh⟩).symm

open MoulinMajority.Correct in
theorem taken_of_accepts {C : Crowd G} {d : Transcript G} {key : KeyInfo} {τ : ℕ} {gr : Moulin.Fp} (lv : τ ∈ C.live g d key)
    (hot : ∀ j, (C.tot (.noise τ) (1 + j)).1 = hotOf gr j)
    (acc : Accepts C.t.row (testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ C.tot) gr) :
    τ ∈ C.taken g d key := by
  refine List.mem_filter.2 ⟨lv, decide_eq_true ?_⟩
  have e := acc_live (t := C.t) lv (gvOf (C.live g d key) (C.gv g d key)) C.tot
  rw [Crowd.acc, e, Crowd.gv, gvOf_live lv, Option.getD_some]
  simp only [hot]
  set y := testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ C.tot
  have lt : gr.val / 2 ^ 37 < 120 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt gr) (by norm_num [Moulin.P]))
  have hsum : (∑ j ∈ range 120 with Admitted C.t.row y j, hotOf gr j) = 1 := by
    rw [Finset.sum_filter, Finset.sum_eq_single (gr.val / 2 ^ 37)]
    · simp only [hotOf]
      rw [if_pos (show Admitted C.t.row y (gr.val / 2 ^ 37) from acc), if_pos ⟨lt, trivial⟩]
    · intro j _ hj
      simp only [hotOf]
      split_ifs with h1 h2 <;> first | rfl | exact absurd h2.2.symm hj
    · intro hn; exact absurd (Finset.mem_range.2 lt) hn
  exact hsum

theorem pair_of_flat {k k' : Pair} (h : ∀ n < 2816, flat k n = flat k' n) : k = k' := by
  obtain ⟨k1, k2⟩ := k; obtain ⟨k1', k2'⟩ := k'
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := h i.val (by have := i.2; omega)
    simpa [flat, show i.val < 1280 from i.2, nth, i.2] using this
  · have := h (1280 + i.val) (by have := i.2; omega)
    simpa [flat, nth, i.2] using this
theorem int_eq_of_cast {a b : ℤ} (ha : |a| ≤ 15) (hb : |b| ≤ 15) (h : (a : Moulin.Fp) = (b : Moulin.Fp)) : a = b := by
  have h' : ((a - b : ℤ) : Moulin.Fp) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have hab : |a - b| < (Moulin.P : ℤ) := by
    have := abs_sub a b; have : (30 : ℤ) < Moulin.P := by norm_num [Moulin.P]
    linarith
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h' hab)
theorem whole_key_unique (hG : G.Ok) {s : State G} {A : Mat} {key : KeyInfo} {k k' : Pair}
    (single : ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y') (hne : (G.members key.committee).Nonempty)
    (h1 : s.Consistent A key k) (h2 : s.Consistent A key k') : k = k' := by
  obtain ⟨hk, -, -, c, c0, hc⟩ := h1
  obtain ⟨hk', -, -, c', c0', hc'⟩ := h2
  have ok := hG.2 key.committee
  have ok1 := hG.1
  have hf : G.f key.committee + 1 ≤ #(G.members key.committee \ G.corrupt) := by
    rcases ok.2.2 with e | ⟨t3, tN, -⟩
    · rw [e] at hne; exact absurd hne (by simp)
    have := Finset.card_sdiff_add_card_inter (G.members key.committee) G.corrupt
    have := ok.2.1
    unfold Setup.f at *
    omega
  have eq : ∀ j ∈ G.members key.committee \ G.corrupt, curve (G.f key.committee) c (G.point j) = curve (G.f key.committee) c' (G.point j) :=
    fun j hj => single j key _ _ (hc j hj) (hc' j hj)
  have c00 := curve_unique (x := G.point) (s := G.members key.committee \ G.corrupt)
    (ok.1.injOn.mono sdiff_subset) (fun a _ => (ok1 a).2) hf eq 0 (Nat.zero_le _)
  have pe : keyAndGram (G.params key.committee).row k = keyAndGram (G.params key.committee).row k' := c0.symm.trans (c00.trans c0')
  refine pair_of_flat fun n hn => int_eq_of_cast (flat_small hk n) (flat_small hk' n) ?_
  rw [← plain_P (G.params key.committee).row k hn, ← plain_P (G.params key.committee).row k' hn, pe]

structure StepsM (g : Oracles) (Q : State G → List (Crowd G) → Prop) : Prop where
  answer : ∀ w s ds x, Well w g s ds → Q s (w.crowds ds) → ∀ r ∈ (fixed g (State.answer (plainHooks midWide) x s)).support,
    Well w g r.2 ds → Q r.2 (w.crowds ds)
  enter : ∀ s cs e C, Q s cs → cs[e.runNo]? = some C → C.at e.transcript = 0 → ∀ r ∈ (fixed g (State.enter (plainHooks midWide) e s)).support,
    r.2.Tidy g cs → Q r.2 cs
  append : ∀ s cs C, (∀ a ∈ s.runs, a.own.1 < cs.length) → Q s cs → Q s (cs ++ [C])
theorem invM_steps (hG : G.Ok) {Q} (hQ : StepsM g Q) : Steady (midMode (G := G) g) (InvM g Q) := by
  rintro x ⟨w, s, l⟩ h r hr kept
  obtain rfl : l = false := by
    cases l
    · rfl
    · exact absurd (mid_lost_stays x (w, s, true) rfl r hr) (by simp [kept])
  obtain ⟨ds, W, L⟩ := h rfl
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  replace hr := ((parts G).1 (Mid G g) _ x w (s, false) link_mid_plain) ▸ hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨ds, k1 w' F.1 F.2.1, by rw [Up.crowds_congr F.2.1.passed]; exact L⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have W' := k4 y _ v hv
    exact ⟨ds, W', hQ.answer _ _ _ y W L v hv W'⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have R := k2 w' a κ I P
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, u, hu, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    split_ifs at hz R with lk
    · cases (PMF.mem_support_pure_iff ..).1 hz
      have W' := ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ R v hv
      obtain ⟨C, hC, h0⟩ := Correct.entry_at hG R
      exact ⟨ds, W', hQ.enter _ _ _ C (by rw [Up.crowds_congr pw]; exact L) hC h0 v hv W'.tidy⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      by_cases sound : w'.Sound Task.plan a.transcript
      · obtain ⟨e2, aim, π, u', e1⟩ := mid_first_value w' a κ _ sound q hq
        obtain ⟨v₀, z₀⟩ := q
        dsimp only at e1 e2
        subst e1 e2
        have R' := R sound aim π u'
        have W' := ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ R' v hv
        have len : ds.length = w'.committed.length := by rw [pw]; exact W.owes.length_eq
        obtain ⟨C, hC, h0⟩ := Correct.entry_at hG R'
        refine ⟨_, W', hQ.enter _ _ _ C ?_ hC h0 v hv W'.tidy⟩
        rw [Up.crowds_with len, Up.crowds_congr pw]
        exact hQ.append _ _ _ (fun b hb => by rw [Up.crowds_length]; exact W.lt hb) L
      · have := mid_first_state (g := g) w' a κ _ q hq
        rw [if_neg sound] at this
        obtain ⟨v₀, z₀⟩ := q
        dsimp only at this
        subst this
        simp at kept

theorem steps_crowd (no : ℕ) (C₀ : Crowd G) : StepsM (G := G) g fun s cs => Correct.Logged g s cs ∧ cs[no]? = some C₀ :=
  ⟨fun _ _ _ x W L r hr W' => ⟨Correct.logged_answer W.tidy L.1 _ x r hr W'.tidy, L.2⟩,
   fun _ _ e _ L _ _ r hr T => ⟨Correct.logged_enter L.1 _ e r hr T, L.2⟩,
   fun _ cs _ lt L => ⟨fun b hb C hC => L.1 b hb C (by rwa [List.getElem?_append_left (lt b hb)] at hC),
     by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 L.2).1]; exact L.2⟩⟩
end MoulinMajority.Live
