import HelpedWhiteout.Proof.BookInvStep
/-! # What is new after a step: each event, nonce and held batch is old or comes from the one move that makes it -/
noncomputable section
namespace HelpedWhiteout.Book
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s s' : State n D ι X Y} {p : ℕ} {i : Fin n} {a' : Proc n D ι X}

theorem update_some {α β : Type} {_ : DecidableEq α} {f : α → Option β} {p q : α} {v : Option β} {w : β} (h : update f p v q = some w) :
    q = p ∧ v = some w ∨ q ≠ p ∧ f q = some w := by
  by_cases e : q = p
  · subst e; exact .inl ⟨rfl, by simpa using h⟩
  · exact .inr ⟨e, by simpa [update_of_ne e] using h⟩

theorem Step.new_dealt (st : Step B s s') {b : Batch n D ι} {sv : Saved n D ι} {o : Bool} (hd : .dealt i b sv o ∈ s'.log) :
    .dealt i b sv o ∈ s.log ∨ ∃ p a, s.procs p = some a ∧ a.i = i ∧ B.Shape b.toOrder ∧ i ∈ b.M ∧ a.nonce = some (b.nonce i) ∧
      b.led.Above a.led ∧ B.Room b.toOrder ∧ (∀ j b', s.Did j b' → b'.rid = b.rid → b' = b) ∧ sv = b.opened :: a.last ∧
      s.disk i = a.last ∧ o = a.old ∧ s'.log = .dealt i b sv o :: s.log ∧ ∀ a', s'.procs p = some a' → a'.nonce = none := by
  cases st with
  | deal p a ha b₀ cm shape maker nonce above room same apart =>
    rcases List.mem_cons.1 hd with hd | hd
    · cases hd
      refine .inr ⟨p, a, ha, rfl, shape, maker, nonce, above, room, apart, rfl, same, rfl, rfl, fun a' h => ?_⟩
      simp only [update_self, Option.some.injEq] at h
      subst h; rfl
    · exact .inl hd
  | admit p a ha rid h hh every tags => cases every <;> exact .inl (by simpa using hd)
  | _ => exact .inl (by simpa using hd)

theorem Step.new_bound (st : Step B s s') {b : Batch n D ι} {msg : Y} {rq : Request n D X} (hb : .bound i b msg rq ∈ s'.log) :
    .bound i b msg rq ∈ s.log ∨ ∃ p a h, s.procs p = some a ∧ a.i = i ∧ a.held rq.rid = some h ∧ h.b = b ∧ h.ready ∧
      h.token rq.k = some ⟨rq.L i, none⟩ ∧ s'.log = .bound i b msg rq :: s.log ∧
      ∀ a' h' t, s'.procs p = some a' → a'.held rq.rid = some h' → h'.token rq.k = some t → t.bound = some rq := by
  cases st with
  | reveal p a ha msg₀ rq₀ h hh ready ht =>
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb
      refine .inr ⟨p, a, h, ha, rfl, hh, rfl, ready, ht, rfl, fun a' h' t e₁ e₂ e₃ => ?_⟩
      simp only [update_self, Option.some.injEq] at e₁
      subst e₁
      simp only [update_self, Option.some.injEq] at e₂
      subst e₂
      simp only [update_self, Option.some.injEq] at e₃
      subst e₃; rfl
    · exact .inl hb
  | admit p a ha rid h hh every tags => cases every <;> exact .inl (by simpa using hb)
  | _ => exact .inl (by simpa using hb)

theorem Step.new_closed (st : Step B s s') {rid : D} {rep : ι → ℕ} (hc : .closed i rid rep ∈ s'.log) :
    .closed i rid rep ∈ s.log ∨ ∃ p a h, s.procs p = some a ∧ a.i = i ∧ a.held rid = some h ∧ i ∈ h.b.S ∧ rep = h.closing B all ∧
      s'.log = .closed i rid rep :: s.log ∧ ∀ a', s'.procs p = some a' → a'.held rid = none := by
  cases st with
  | close p a ha rid₀ h hh signer =>
    rcases List.mem_cons.1 hc with hc | hc
    · cases hc
      refine .inr ⟨p, a, h, ha, rfl, hh, signer, rfl, rfl, fun a' e => ?_⟩
      simp only [update_self, Option.some.injEq] at e
      subst e; simp
    · exact .inl hc
  | admit p a ha rid h hh every tags => cases every <;> exact .inl (by simpa using hc)
  | _ => exact .inl (by simpa using hc)

theorem Step.new_sure (st : Step B s s') {b : Batch n D ι} (hs : .sure i b ∈ s'.log) :
    .sure i b ∈ s.log ∨ ∃ p a rid h, s.procs p = some a ∧ a.i = i ∧ a.held rid = some h ∧ h.b = b ∧
      ∀ j ∈ b.M.erase i \ B.C, ∃ b', s.Did j b' ∧ b'.rid = rid := by
  cases st with
  | admit p a ha rid h hh every tags =>
    cases every
    · exact .inl (by simpa using hs)
    · rcases List.mem_cons.1 hs with hs | hs
      · cases hs; exact .inr ⟨p, a, rid, h, ha, rfl, hh, rfl, tags⟩
      · exact .inl hs
  | _ => exact .inl (by simpa using hs)

theorem Step.new_proc (st : Step B s s') (ha' : s'.procs p = some a') : a'.i ∉ B.C ∨ ∃ a, s.procs p = some a ∧ a.i = a'.i := by
  cases st with
  | restore i sv was =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact .inr ⟨a, ha, rfl⟩
  | start q i honest =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact .inl honest
    · exact .inr ⟨_, e, rfl⟩
  | ends q =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
    · exact .inr ⟨_, e, rfl⟩
  | hello q a ha | deal q a ha | keep q a ha | pass q a ha | admit q a ha | reveal q a ha | answer q a ha | close q a ha
  | settle q a ha =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact .inr ⟨a, ha, rfl⟩
    · exact .inr ⟨_, e, rfl⟩

theorem Step.new_nonce (st : Step B s s') (ha' : s'.procs p = some a') {x : D} (hx : a'.nonce = some x) :
    (∃ a, s.procs p = some a ∧ a.i = a'.i ∧ a.nonce = some x) ∨
      .hello a'.i x ∉ s.log ∧ (∀ j b, s.Did j b → b.nonce a'.i ≠ x) ∧ s'.log = .hello a'.i x :: s.log ∧
        ∀ q ≠ p, s'.procs q = s.procs q := by
  cases st with
  | restore i sv was =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact .inl ⟨a, ha, rfl, hx⟩
  | ends q =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
    · exact .inl ⟨_, e, rfl, hx⟩
  | hello q a ha y fresh unlisted =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; cases hx; exact .inr ⟨fresh, unlisted, rfl, fun q hq => update_of_ne hq _ _⟩
    · exact .inl ⟨_, e, rfl, hx⟩
  | start q | deal q | keep q | pass q =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; cases hx
    · exact .inl ⟨_, e, rfl, hx⟩
  | admit q a ha | reveal q a ha | answer q a ha | close q a ha | settle q a ha =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact .inl ⟨a, ha, rfl, hx⟩
    · exact .inl ⟨_, e, rfl, hx⟩

theorem Step.new_held (st : Step B s s') (ha' : s'.procs p = some a') {rid : D} {h' : Held n D ι X} (hh' : a'.held rid = some h') :
    (∃ a h, s.procs p = some a ∧ a.i = a'.i ∧ a.held rid = some h ∧ h'.b = h.b ∧
      (h'.ready → h.ready ∨ ∃ every, ∀ j ∈ h.b.senders a.i every \ B.C, ∃ b, s.Did j b ∧ b.rid = rid) ∧
      ∀ k t, h'.token k = some t → h.token k = some t ∨ ∃ rq msg, rq.rid = rid ∧ rq.k = k ∧ h.token k = some ⟨rq.L a.i, none⟩ ∧
        t = ⟨rq.L a.i, some rq⟩ ∧ .bound a.i h.b msg rq ∈ s'.log) ∨
    ∃ a b cm sv o, s.procs p = some a ∧ a.i = a'.i ∧ a.nonce = some (b.nonce a.i) ∧ b.rid = rid ∧ h' = b.first a.i cm ∧
      (∀ j b', s.Did j b' → b'.rid = b.rid → b' = b) ∧ s'.log = .dealt a.i b sv o :: s.log ∧ ∀ q ≠ p, s'.procs q = s.procs q := by
  have same : ∀ a, s.procs p = some a → a.i = a'.i → a.held rid = some h' → ∃ a h, s.procs p = some a ∧ a.i = a'.i ∧
      a.held rid = some h ∧ h'.b = h.b ∧
      (h'.ready → h.ready ∨ ∃ every, ∀ j ∈ h.b.senders a.i every \ B.C, ∃ b, s.Did j b ∧ b.rid = rid) ∧
      ∀ k t, h'.token k = some t → h.token k = some t ∨ ∃ rq msg, rq.rid = rid ∧ rq.k = k ∧ h.token k = some ⟨rq.L a.i, none⟩ ∧
        t = ⟨rq.L a.i, some rq⟩ ∧ .bound a.i h.b msg rq ∈ s'.log :=
    fun a ha hi hh => ⟨a, h', ha, hi, hh, rfl, .inl, fun _ _ => .inl⟩
  cases st with
  | restore i sv was =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    exact .inl (same a ha rfl hh')
  | ends q =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
    · exact .inl (same _ e rfl hh')
  | start q =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; cases hh'
    · exact .inl (same _ e rfl hh')
  | hello q a ha | keep q a ha | pass q a ha | settle q a ha =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact .inl (same a ha rfl hh')
    · exact .inl (same _ e rfl hh')
  | deal q a ha b cm shape maker nonce above room disk apart =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      dsimp only at hh'
      rcases update_some hh' with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e; exact .inr ⟨a, b, cm, _, _, ha, rfl, nonce, rfl, rfl, apart, rfl, fun q hq => update_of_ne hq _ _⟩
      · exact .inl (same a ha rfl e)
    · exact .inl (same _ e rfl hh')
  | admit q a ha rid₀ h hh every tags =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      dsimp only at hh'
      rcases update_some hh' with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e; exact .inl ⟨a, h, ha, rfl, hh, rfl, fun _ => .inr ⟨every, tags⟩, fun _ _ => .inl⟩
      · exact .inl (same a ha rfl e)
    · exact .inl (same _ e rfl hh')
  | reveal q a ha msg rq h hh ready ht =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      dsimp only at hh'
      rcases update_some hh' with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e
        refine .inl ⟨a, h, ha, rfl, hh, rfl, .inl, fun k t ht' => ?_⟩
        rcases update_some ht' with ⟨rfl, e⟩ | ⟨_, e⟩
        · cases e; exact .inr ⟨rq, msg, rfl, rfl, ht, rfl, List.mem_cons_self⟩
        · exact .inl e
      · exact .inl (same a ha rfl e)
    · exact .inl (same _ e rfl hh')
  | answer q a ha rid₀ h hh k₀ cm rq ht e₀ =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      dsimp only at hh'
      rcases update_some hh' with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e
        refine .inl ⟨a, h, ha, rfl, hh, rfl, .inl, fun k t ht' => ?_⟩
        rcases update_some ht' with ⟨rfl, e⟩ | ⟨_, e⟩
        · cases e
        · exact .inl e
      · exact .inl (same a ha rfl e)
    · exact .inl (same _ e rfl hh')
  | close q a ha rid₀ h hh signer =>
    rcases update_some ha' with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e
      dsimp only at hh'
      rcases update_some hh' with ⟨rfl, e⟩ | ⟨_, e⟩
      · cases e
      · exact .inl (same a ha rfl e)
    · exact .inl (same _ e rfl hh')
end HelpedWhiteout.Book
