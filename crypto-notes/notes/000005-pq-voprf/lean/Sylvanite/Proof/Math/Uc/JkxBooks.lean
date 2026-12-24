import Sylvanite.Proof.Math.Uc.JkxRelay
/-! The books of the two functionalities agree between calls. -/
namespace Sylvanite.Final.Uc.Jkx
variable {pre : Bytes → Bytes} {tag : Bytes} {len : ℕ}

def Stage.blank : Stage → Stage
  | .waiting _ => .waiting []
  | s => s

structure Rest (pre : Bytes → Bytes) (tag : Bytes) (len : ℕ) (p : Parties) (f : Fn) (p' : Parties)
    (J : State) : Prop where
  inited : J.inited = p.inited
  keys : f.keys = if p.inited then [some p.ref] else []
  ref : p'.ref = p.ref
  count : p'.count = p.count
  sender : p'.sender = p.sender
  user : ∀ n, p'.user n = (p.user n).blank
  held : f.held.length = p.count
  sessions : f.sessions.length = p.count
  sIdle : ∀ n, p.sender n = .idle ↔ J.sender (n, false) = .idle
  sWait : ∀ n, p.sender n = .waiting → J.sender (n, false) = .waiting ∧ p.inited
  uIdle : ∀ n, p.user n = .idle ↔ J.user (n, false) = .idle
  uWait : ∀ n x, p.user n = .waiting x → J.user (n, false) = .waiting x ∧ x.length = len
  uRun : ∀ n j, p.user n = .running j → j < p.count ∧ ∀ s, f.sessions[j]?.join = some s →
    ∃ x q, s.inputs = [x] ∧ J.user (n, false) = .record x q ∧
      (q = none ∨ q = some (.inl (s.ref, pre s.req))) ∧
      (f.owner s.ref = some 0 → f.served pre 0 tag (pre s.req) → q = none)
  record : ∀ n x q, J.user (n, false) = .record x (some q) →
    ∃ r a, q = .inl (r, a) ∧ f.started pre r tag a
  tags : ∀ s, some s ∈ f.sessions → s.tag = tag ∧ some s.ref ∈ f.held
  used : ∀ r a, .inl (r, a) ∈ J.used →
    f.started pre r tag a ∨ f.owner r = some 0 ∧ f.served pre 0 tag a

variable {p p' : Parties} {f g : Fn} {J J' : State}

theorem Rest.frame (h : Rest pre tag len p f p' J) (hJ : Frame J J') (e₁ : g.keys = f.keys)
    (e₂ : g.held = f.held) (e₃ : g.sessions = f.sessions) (e₄ : g.answers = f.answers) :
    Rest pre tag len p g p' J' := by
  have a : ∀ r, g.owner r = f.owner r := fun r => by simp [Fn.owner, e₁]
  have b : ∀ i t x, g.served pre i t x = f.served pre i t x := fun _ _ _ => by simp [Fn.served, e₄]
  have c : ∀ i t x, g.started pre i t x = f.started pre i t x := fun _ _ _ => by simp [Fn.started, e₃]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  constructor <;> (try simp only [a, b, c, e₁, e₂, e₃, hJ.inited, hJ.user, hJ.sender, hJ.used]) <;>
    assumption

theorem Rest.after {s} (h : Rest pre tag len p f p' J) (ha : After tag f J g s) :
    Rest pre tag len p g p' s.2 := by
  obtain ⟨-, -, e, hJ⟩ := ha
  exact h.frame hJ (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])

theorem Rest.next (h : Rest pre tag len p f p' J) (e : g = { f with tickets := g.tickets })
    (hJ : Frame J J') : Rest pre tag len p g p' J' :=
  h.frame hJ (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])

theorem Core.out {c o} (h : Core tag f J c) : Core tag f { J with out := o } c := { h with }

theorem Core.congr {c} (h : Core tag f J c) (e₁ : g.corrupt = f.corrupt) (e₂ : g.tickets = f.tickets)
    (e₃ : J'.compromised = J.compromised ∧ J'.inited = J.inited) (e₄ : J.tx ≤ J'.tx)
    (e₅ : ∀ n, J'.user (n, true) = J.user (n, true)) (e₆ : ∀ n, J'.sender (n, true) = J.sender (n, true))
    (e₇ : ∀ n, .inr n ∈ J'.used → .inr n ∈ J.used) : Core tag g J' c :=
  ⟨by rw [e₁, e₃.1]; exact h.corrupt, e₁ ▸ h.only, e₂ ▸ h.other,
    fun n => by rw [e₂]; exact (h.tx (e₃.1 ▸ n)).trans e₄, fun n => e₂ ▸ h.early (e₃.2 ▸ n),
    fun n hn => ⟨(e₅ n).trans (h.new n hn).1, (e₆ n).trans (h.new n hn).2.1,
      fun m => (h.new n hn).2.2 (e₇ n m)⟩⟩

theorem started_iff {r t a} : f.started pre r t a ↔
    ∃ s, some s ∈ f.sessions ∧ s.ref = r ∧ s.tag = t ∧ pre s.req = a := by
  simp only [Fn.started, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, s, rfl, e⟩; exact ⟨s, h, e⟩
  · rintro ⟨s, h, e⟩; exact ⟨_, h, s, rfl, e⟩

@[simp] theorem blank_started (r t a) : (blank f).started pre r t a = f.started pre r t a := by
  simp only [Fn.started, blank, List.any_map]; congr 1; funext s; cases s <;> rfl
@[simp] theorem blank_fresh (r t a) : (blank f).fresh pre r t a = f.fresh pre r t a := by
  simp only [Fn.fresh, blank_started]; rfl
theorem blank_grant (n i t r) : (blank f).grant pre n i t r = blank (f.grant pre n i t r) := by
  simp only [Fn.grant, blank_started]
  show (if (f.served pre i t (pre r) || (f.keys[i]?.join.any _)) = true then _ else _) = _
  split_ifs <;> rfl

theorem settle_eq (v : Bool) (s : Session) (resp d) : f.settle pre v s resp d =
    (if (f.owner s.ref).any (fun i => ((i, s.tag, s.req), resp) ∈ f.answers) then
      some (s.inputs.map fun _ => none) else d).bind fun ls =>
    if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
      ((f.owner s.ref).elim (some f) fun i => if f.served pre i s.tag (pre s.req) then some f else
        f.spend i s.tag (ls.count none)).map (ls.map (f.index s.ref), ·) else none := by
  have key : ∀ ls : List (Option Bytes), (do
      guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none)))
      let g ← match f.owner s.ref with
        | some i => if f.served pre i s.tag (pre s.req) then f else f.spend i s.tag (ls.count none)
        | none => f
      pure (ls.map (f.index s.ref), g) : Option (List Index × Fn)) =
      if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
      ((f.owner s.ref).elim (some f) fun i => if f.served pre i s.tag (pre s.req) then some f else
        f.spend i s.tag (ls.count none)).map (ls.map (f.index s.ref), ·) else none := by
    intro ls
    split_ifs with h
    · rw [show (guard _ : Option Unit) = some () from if_pos h]
      cases f.owner s.ref with
      | none => rfl
      | some i =>
        dsimp only [Option.elim]
        split_ifs
        · rfl
        · cases f.spend i s.tag (ls.count none) <;> rfl
    · rw [show (guard _ : Option Unit) = none from if_neg h]; rfl
  unfold Fn.settle
  dsimp only
  split_ifs
  · exact key _
  · cases d with
    | none => rfl
    | some ls => exact key _

theorem blank_settle (v : Bool) (s : Session) {x} (hs : s.inputs = [x]) (resp d) :
    (blank f).settle pre v { s with inputs := [[]] } resp d =
      (f.settle pre v s resp d).map (Prod.map id blank) := by
  rw [settle_eq, settle_eq, hs]
  show (Option.bind (if (f.owner s.ref).any (fun i => ((i, s.tag, s.req), resp) ∈ f.answers) then
    some [none] else d) _) = Option.map _ (Option.bind (if _ then some [none] else d) _)
  generalize (if (f.owner s.ref).any (fun i => ((i, s.tag, s.req), resp) ∈ f.answers) then
    some [(none : Option Bytes)] else d) = o
  rcases o with _ | ls
  · rfl
  show (if ls.length = 1 ∧ _ then Option.map _ ((f.owner s.ref).elim _ fun i =>
    if f.served pre i s.tag (pre s.req) then _ else _) else _) = Option.map _ (if ls.length = 1 ∧ _ then _ else _)
  split_ifs
  · cases f.owner s.ref with
    | none => rfl
    | some i =>
      dsimp only [Option.elim]
      split_ifs
      · rfl
      · rw [blank_spend]; cases f.spend i s.tag (ls.count none) <;> rfl
  · rfl

theorem Rest.owner (h : Rest pre tag len p f p' J) {r i} (e : f.owner r = some i) :
    i = 0 ∧ p.inited ∧ r = p.ref := by
  have := h.keys
  unfold Fn.owner at e
  split_ifs at this with hi <;> rw [this] at e
  · by_cases hr : p.ref = r <;> simp_all [List.idxOf?_cons]
  · simp at e

theorem Rest.owner_ref (h : Rest pre tag len p f p' J) (hi : p.inited) : f.owner p.ref = some 0 := by
  simp [Fn.owner, h.keys, hi, List.idxOf?_cons]

/-- What `settle` returns for a session with one input. -/
theorem Rest.settle (h : Rest pre tag len p f p' J) {v : Bool} {s : Session} {x} (hs : s.inputs = [x])
    (ht : s.tag = tag) {resp d is} (e : f.settle pre v s resp d = some (is, g)) :
    ∃ i, is = [i] ∧ (i ≠ .own 0 ∧ g = f ∨ i = .own 0 ∧ f.owner s.ref = some 0 ∧
      (f.served pre 0 tag (pre s.req) ∧ g = f ∨ f.spend 0 tag 1 = some g)) := by
  rw [settle_eq, Option.bind_eq_some_iff] at e
  obtain ⟨ls, -, e⟩ := e
  split_ifs at e with hl
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 (hl.1.trans (by rw [hs]; rfl))
  rw [Option.map_eq_some_iff] at e
  obtain ⟨g', e, e'⟩ := e
  cases e'
  refine ⟨_, rfl, ?_⟩
  rcases ho : f.owner s.ref with _ | i
  · rw [ho] at e; cases e
    exact .inl ⟨by cases l <;> simp [Fn.index, ho], rfl⟩
  obtain rfl := (h.owner ho).1
  rw [ho, ht] at e
  dsimp only [Option.elim] at e
  rcases l with _ | l
  · refine .inr ⟨by simp [Fn.index, ho], rfl, ?_⟩
    split_ifs at e with hv
    · exact .inl ⟨hv, (Option.some.inj e).symm⟩
    · exact .inr e
  · refine .inl ⟨by simp [Fn.index], ?_⟩
    split_ifs at e
    · exact (Option.some.inj e).symm
    · simp [Fn.spend] at e; exact e.symm

theorem Rest.init (h : Rest pre tag len p f p' J) (hi : ¬ p.inited) {r b nm}
    (hr : some r ∉ f.held) (e : J'.inited = true) (e₁ : J'.user = J.user) (e₂ : J'.sender = J.sender)
    (e₃ : J'.used = J.used) : Rest pre tag len { p with inited := true, ref := r, failed := b }
      { f with keys := f.keys ++ [some r], named := nm } { p' with ref := r } J' := by
  have hk : f.keys = [] := by simpa [hi] using h.keys
  refine { h with
    inited := e, keys := by simp [hk], ref := rfl, sIdle := e₂ ▸ h.sIdle
    sWait := fun n x => ⟨e₂ ▸ (h.sWait n x).1, rfl⟩, uIdle := e₁ ▸ h.uIdle, uWait := e₁ ▸ h.uWait
    uRun := fun n j x => ⟨(h.uRun n j x).1, fun s hs => ?_⟩, record := e₁ ▸ h.record
    used := fun r a m => (h.used r a (e₃ ▸ m)).imp_right fun o => absurd (h.owner o.1).2.1 hi }
  obtain ⟨x, q, a, b, c, -⟩ := (h.uRun n j x).2 s hs
  refine ⟨x, q, a, e₁ ▸ b, c, fun o => absurd ?_ hr⟩
  have : r = s.ref := by by_contra n; simp [Fn.owner, hk, List.idxOf?_cons, n] at o
  exact this ▸ (h.tags s (List.mem_of_getElem? (Option.join_eq_some_iff.1 hs))).2

theorem Rest.eval (h : Rest pre tag len p f p' J) {n x} (hn : p.user n = .idle) (hx : x.length = len) :
    Rest pre tag len { p with user := Function.update p.user n (.waiting x) } f
      { p' with user := Function.update p'.user n (.waiting []) } (J.evalBy (n, false) x) := by
  rw [State.evalBy, if_pos ((h.uIdle n).1 hn)]
  refine { h with user := ?_, uIdle := ?_, uWait := ?_, uRun := ?_, record := ?_ } <;> intro m <;>
    by_cases e : m = n <;> simp only [e, Function.update_self, ne_eq, not_false_eq_true, Prod.mk.injEq,
      Function.update_of_ne, and_true]
  all_goals first | exact h.user _ | exact h.uIdle _ | exact h.uWait _ | exact h.uRun _ | exact h.record _ | skip
  all_goals simp [Stage.blank, hx]

theorem Rest.sndr (h : Rest pre tag len p f p' J) {n} (hi : p.inited) (hn : p.sender n = .idle) :
    Rest pre tag len { p with sender := Function.update p.sender n .waiting } f
      { p' with sender := Function.update p'.sender n .waiting } (J.sndrBy (n, false)) := by
  rw [State.sndrBy, if_pos ((h.sIdle n).1 hn)]
  refine { h with sender := by simp [h.sender], sIdle := ?_, sWait := ?_ } <;> intro m <;>
    by_cases e : m = n <;> simp only [e, Function.update_self, ne_eq, not_false_eq_true, Prod.mk.injEq,
      Function.update_of_ne, and_true]
  all_goals first | exact h.sIdle _ | exact h.sWait _ | simp [hi]

/-- The server's sub-session ends without an answer; in `J` it still waits. -/
theorem Rest.refuse (h : Rest pre tag len p f p' J) {n} (hn : p.sender n = .waiting) :
    Rest pre tag len { p with sender := Function.update p.sender n .done } f
      { p' with sender := Function.update p'.sender n .done } J := by
  refine { h with sender := by simp [h.sender], sIdle := ?_, sWait := ?_ } <;> intro m <;>
    by_cases e : m = n <;> simp only [e, Function.update_self, ne_eq, not_false_eq_true,
      Function.update_of_ne]
  all_goals first | exact h.sIdle _ | exact h.sWait _ | simp [(h.sWait n hn).1]

theorem served_cons {f : Fn} {i t a r resp} :
    Fn.served pre { f with answers := ((0, tag, r), resp) :: f.answers } i t a =
      (decide ((0, tag, pre r) = (i, t, a)) || f.served pre i t a) := rfl

theorem Rest.answer (h : Rest pre tag len p f p' J) {n req resp} (hn : p.sender n = .waiting) :
    Rest pre tag len { p with sender := Function.update p.sender n .done }
      { f with answers := ((0, tag, req), resp) :: f.answers }
      { p' with sender := Function.update p'.sender n .done }
      (J.prefixS (n, false) (.inl (p.ref, pre req))) := by
  obtain ⟨hw, hi⟩ := h.sWait n hn
  rw [State.prefixS, if_neg (by simp [hw])]
  refine { h with
    sender := by simp [h.sender], sIdle := fun m => ?_, sWait := fun m => ?_, uIdle := fun m => ?_
    uWait := fun m x e => ?_, uRun := fun m j e => ⟨(h.uRun m j e).1, fun s hs => ?_⟩
    record := fun m x q e => ?_, used := fun r a e => ?_ }
  · by_cases e : m = n <;> simp [e, h.sIdle]
  · by_cases e : m = n <;> simp [e]; exact h.sWait m
  · rw [h.uIdle]; cases hu : J.user (m, false) <;> simp [User.ok, hu]
  · simp [h.uWait m x e, User.ok]
  · obtain ⟨x, q, a, b, c, d⟩ := (h.uRun m j e).2 s hs
    refine ⟨x, _, a, by simp only [b]; rfl, ?_, fun o v => ?_⟩
    · split_ifs; exacts [.inl rfl, c]
    · have : s.ref = p.ref := (h.owner o).2.2
      rw [served_cons] at v
      rcases c with rfl | rfl
      · simp
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq, true_and] at v
        rcases v with v | v
        · simp [this, v]
        · simp [d o v]
  · dsimp only at e
    rcases hu : J.user (m, false) with _ | _ | ⟨y, q'⟩ <;> simp only [hu, User.ok, Bool.false_eq_true,
      if_false, reduceCtorEq, User.record.injEq] at e
    split_ifs at e
    · simp at e
    · exact h.record m y q (e.2 ▸ hu)
  · rw [served_cons]
    rcases List.mem_cons.1 e with e | e
    · cases e; exact .inr ⟨h.owner_ref hi, by simp⟩
    · exact (h.used r a e).imp_right fun o => ⟨o.1, by simp [o.2]⟩

theorem Core.answer {c} (hc : Core tag f J c) (h : Rest pre tag len p f p' J) {n req}
    (hn : p.sender n = .waiting) : Core tag (f.grant pre 1 0 tag req)
      (J.prefixS (n, false) (.inl (p.ref, pre req))) c := by
  obtain ⟨hw, hi⟩ := h.sWait n hn
  rw [State.prefixS, if_neg (by simp [hw]), Fn.grant]
  simp only [Bool.false_eq_true, if_false]
  split_ifs with h1 h2 h2
  · exact hc.congr rfl rfl ⟨rfl, rfl⟩ le_rfl (by simp) (by simp) (by simp)
  · exact hc.congr rfl rfl ⟨rfl, rfl⟩ (Nat.le_succ _) (by simp) (by simp) (by simp)
  · obtain ⟨m, x, e⟩ := h2
    obtain ⟨r, a, e, e'⟩ := h.record m x _ e
    cases e; simp [h.keys, hi, e'] at h1
  · refine ⟨hc.corrupt, hc.only, fun i t e => by simp [hc.other i t e, e], fun e => ?_,
      fun e => absurd (h.inited.trans hi) e, fun m hm => ?_⟩
    · simpa using hc.tx e
    · simpa using hc.new m hm

theorem grant_eq (n i t r) : f.grant pre n i t r = { f with tickets := (f.grant pre n i t r).tickets } := by
  unfold Fn.grant; split_ifs <;> rfl

theorem started_mono {l hd nm} {r t a} (h : f.started pre r t a) :
    Fn.started pre { f with held := hd, named := nm, sessions := f.sessions ++ l } r t a := by
  obtain ⟨s, m, e⟩ := started_iff.1 h
  exact started_iff.2 ⟨s, List.mem_append_left _ m, e⟩

/-- A key arrives. The session starts with the reference and request in `o`, or not at all when `o` is none. -/
theorem Rest.start (h : Rest pre tag len p f p' J) {n x r nm} (hn : p.user n = .waiting x)
    (o : Option (Bytes × Bytes)) (ho : ∀ a ∈ o, r = some a.1 ∧ f.fresh pre a.1 tag a.2) :
    Rest pre tag len { p with user := Function.update p.user n (.running p.count), count := p.count + 1 }
      { f with held := f.held ++ [r], named := nm
               sessions := f.sessions ++ [o.map fun a => ⟨a.1, tag, a.2, [x], true⟩] }
      { p' with user := Function.update p'.user n (.running p'.count), count := p'.count + 1 }
      (o.elim J fun a => J.prefixU (n, false) (.inl (a.1, pre a.2))) := by
  have hw := (h.uWait n x hn).1
  have old : ∀ j < p.count, ∀ z, (f.sessions ++ [z])[j]? = f.sessions[j]? := fun j hj z =>
    List.getElem?_append_left (h.sessions ▸ hj)
  have new : ∀ z, (f.sessions ++ [z])[p.count]? = some z := fun z => by simp [← h.sessions]
  have tags : ∀ s, some s ∈ f.sessions ++ [o.map fun a => (⟨a.1, tag, a.2, [x], true⟩ : Session)] →
      s.tag = tag ∧ some s.ref ∈ f.held ++ [r] := fun s m => by
    rcases List.mem_append.1 m with m | m
    · exact ⟨(h.tags s m).1, List.mem_append_left _ (h.tags s m).2⟩
    · rcases o with _ | a <;> simp at m
      simp [m, (ho a rfl).1]
  have user : ∀ m, Function.update p'.user n (.running p'.count) m =
      (Function.update p.user n (.running p.count) m).blank := fun m => by
    by_cases e : m = n <;> simp [e, h.user, h.count, Stage.blank]
  rcases o with _ | ⟨a, req⟩
  · refine { h with
      count := by simp [h.count], user, held := by simp [h.held], sessions := by simp [h.sessions]
      uIdle := fun m => ?_, uWait := fun m => ?_, uRun := fun m j e => ?_, tags
      record := fun m y q e => (h.record m y q e).imp fun _ => .imp fun _ => .imp_right started_mono
      used := fun r a e => (h.used r a e).imp_left started_mono }
    · by_cases e : m = n <;> simp [e, hw, h.uIdle]
    · by_cases e : m = n <;> simp only [e, Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne]
      exacts [by simp, h.uWait m]
    · by_cases e' : m = n
      · simp [e'] at e; subst e; simp [new]
      · simp only [ne_eq, e', not_false_eq_true, Function.update_of_ne] at e
        exact ⟨Nat.lt_succ_of_lt (h.uRun m j e).1, fun s hs =>
          (h.uRun m j e).2 s (old j (h.uRun m j e).1 _ ▸ hs)⟩
  · have hf := (ho _ rfl).2
    simp only [Fn.fresh, Bool.and_eq_true, Bool.not_eq_true'] at hf
    have hu : Sum.inl (a, pre req) ∉ J.used := fun m => by
      rcases h.used _ _ m with e | e <;> simp_all
    have st : Fn.started pre { f with held := f.held ++ [r], named := nm, sessions := f.sessions ++
        [some ⟨a, tag, req, [x], true⟩] } a tag (pre req) := started_iff.2 ⟨⟨a, tag, req, [x], true⟩, by simp⟩
    simp only [Option.elim, State.prefixU, hw, if_neg hu]
    refine { h with
      count := by simp [h.count], user, held := by simp [h.held], sessions := by simp [h.sessions]
      uIdle := fun m => ?_, uWait := fun m => ?_, uRun := fun m j e => ?_, tags
      record := fun m y q e => ?_, used := fun r a e => ?_ }
    · by_cases e : m = n <;> simp [e, h.uIdle]
    · by_cases e : m = n <;> simp only [e, Function.update_self, ne_eq, not_false_eq_true,
        Function.update_of_ne, Prod.mk.injEq, and_true]
      exacts [by simp, h.uWait m]
    · by_cases e' : m = n
      · simp [e'] at e; subst e
        refine ⟨Nat.lt_succ_self _, fun s hs => ?_⟩
        simp only [new, Option.map_some, Option.join_some, Option.some.injEq] at hs
        subst hs
        refine ⟨x, _, rfl, by simp [e'], .inr rfl, fun o v => ?_⟩
        have o : f.owner a = some 0 := o
        have v : f.served pre 0 tag (pre req) := v
        simp_all
      · simp only [ne_eq, e', not_false_eq_true, Function.update_of_ne, Prod.mk.injEq, and_true] at e ⊢
        exact ⟨Nat.lt_succ_of_lt (h.uRun m j e).1, fun s hs =>
          (h.uRun m j e).2 s (old j (h.uRun m j e).1 _ ▸ hs)⟩
    · by_cases e' : m = n
      · simp [e'] at e; exact ⟨_, _, e.2.symm, st⟩
      · simp only [ne_eq, e', not_false_eq_true, Function.update_of_ne, Prod.mk.injEq, and_true] at e
        exact (h.record m y q e).imp fun _ => .imp fun _ => .imp_right started_mono
    · rcases List.mem_cons.1 e with e | e
      · cases e; exact .inl st
      · exact (h.used r a e).imp_left started_mono

/-- A session closes. -/
theorem Rest.close (h : Rest pre tag len p f p' J) {j s} (hs : f.sessions[j]?.join = some s) :
    Rest pre tag len p { f with sessions := f.sessions.set j (some { s with isOpen := false }) } p' J := by
  have hj := Option.join_eq_some_iff.1 hs
  have st : ∀ {r t a}, f.started pre r t a →
      Fn.started pre { f with sessions := f.sessions.set j (some { s with isOpen := false }) } r t a := by
    intro r t a e
    obtain ⟨z, m, e⟩ := started_iff.1 e
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m
    by_cases ij : j = i
    · subst ij; cases hj.symm.trans hi
      exact started_iff.2 ⟨{ s with isOpen := false },
        List.mem_set (List.getElem?_eq_some_iff.1 hj).1 _, e⟩
    · exact started_iff.2 ⟨z, List.mem_of_getElem? ((List.getElem?_set_ne ij).trans hi), e⟩
  refine { h with
    sessions := by simp [h.sessions], uRun := fun m i e => ⟨(h.uRun m i e).1, fun z hz => ?_⟩
    record := fun m y q e => (h.record m y q e).imp fun _ => .imp fun _ => .imp_right st
    tags := fun z m => ?_, used := fun r a e => (h.used r a e).imp_left st }
  · by_cases ij : j = i
    · subst ij
      simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1, Option.join_some,
        Option.some.injEq] at hz
      subst hz; exact (h.uRun m j e).2 s hs
    · exact (h.uRun m i e).2 z (by simpa only [List.getElem?_set_ne ij] using hz)
  · rcases List.mem_or_eq_of_mem_set m with m | m
    · exact h.tags z m
    · cases m; exact h.tags s (List.mem_of_getElem? hj)

end Sylvanite.Final.Uc.Jkx
