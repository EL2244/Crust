import Moulin.Proof.Majority.Link.FirmScribeStep
import Moulin.Proof.Majority.Sure.Defs
import MoulinUnaided.Proof.Whole.Channels.PadGood
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry)
open Moulin.Proof.Real.Firm.Scribe (yields_inRun yields_inWave some_ite)
open MoulinUnaided.Whole.PadLayer (member_at)
variable {G : Setup} {s s' : State G} {x : Call G} {a b : Request G} {c r : ℕ} {j : Party G}

inductive Did (x : Call G) (s s' : State G) : Prop
  | put : s'.requests = s.requests → (∀ r j d dw pool, (s.place r j).stage = .serving d dw pool → s'.place r j = s.place r j) → Did x s s'
  | opened {b : Request G} {ts m d dw pool v} : s'.requests = s.requests ++ [b] → b.run < s.runs.length →
      (s.place b.run b.party).stage = .serving d dw pool → ts.Nonempty → (∀ i ∈ ts, (pool.attempts i).isSome) →
      b.start = .request ts m :: (s.place b.run b.party).seen → b.attempts = .two v → b.seen = b.start →
      s'.place = update s.place b.run (update (s.place b.run) b.party ⟨(s.place b.run b.party).seen,
        .serving d dw { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }⟩) → Did x s s'
  | set {c : ℕ} {a b : Request G} : s.requests[c]? = some a → s'.requests = s.requests.set c b → s'.place = s.place → b.party = a.party → b.run = a.run →
      b.start = a.start → (Form a → Form b) →
      core b = core a ∨ (∃ y, x = .turn c y ∧ a.attempts ≠ .done ∧ b.seen = y :: a.seen) → Did x s s'
def Went (x : Call G) (s s' : State G) : Prop := s'.runs = s.runs ∧ s.tags ⊆ s'.tags ∧ Did x s s'
theorem Went.refl : Went x s s := ⟨rfl, List.Subset.refl _, .put rfl fun _ _ _ _ _ _ => rfl⟩
theorem went_put {m : PartyRun G} (hs : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool) (hr : s'.runs = s.runs)
    (ht : s.tags ⊆ s'.tags) (hw : s'.requests = s.requests) (hm : s'.place = (s.put r j m).place) : Went x s s' :=
  ⟨hr, ht, .put hw fun r' j' d dw pool e => by
    rw [hm]; exact (member_at ..).trans (if_neg fun h : r' = r ∧ j' = j => hs d dw pool (h.1 ▸ h.2 ▸ e))⟩
theorem went_step {u} (hu : s.runs[r]? = some u) (y) : Yields (fun o => ∀ z ∈ o, Went x s z.2) (s.step r j u y) := by
  have t0 : s.tags ⊆ s.tags := List.Subset.refl _
  have t1 {t} : s.tags ⊆ t :: s.tags := List.subset_cons_self _ _
  unfold State.step
  dsimp only
  split
  case h_8 d dw pool _ _ hs =>
    unfold State.begin
    dsimp only
    split_ifs <;> first | exact .pure nofun | skip
    all_goals
      rename_i h
      exact .any fun mu => .pure (on_some ⟨rfl, t1, .opened rfl (List.getElem?_eq_some_iff.1 hu).1 hs h.1 h.2.1 rfl rfl rfl rfl⟩)
  case h_10 => exact .pure nofun
  all_goals
    rename_i hs
    have hn : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool := by rw [hs]; nofun
  · exact .pure (on_some (went_put hn rfl t0 rfl rfl))
  · exact .pure (on_some (went_put hn rfl t1 rfl rfl))
  · exact .pure (on_some (went_put hn rfl t0 rfl rfl))
  · exact .pure (on_some (went_put hn rfl t1 rfl rfl))
  · exact .pure (some_ite (went_put hn rfl t1 rfl rfl))
  · next k =>
    split_ifs
    · cases k with
      | rho => exact fun _ _ => on_some (went_put hn rfl t0 rfl rfl)
      | weights => exact fun _ => on_some (went_put hn rfl t1 rfl rfl)
      | serve => exact on_some (went_put hn rfl t0 rfl rfl)
      | tee => exact some_ite (went_put hn rfl t1 rfl rfl)
      | tie => exact some_ite (went_put hn rfl t1 rfl rfl)
    · exact .pure nofun
  · exact .pure (some_ite (went_put hn rfl t0 rfl rfl))
  · exact .pure (on_some (went_put hn rfl t0 rfl rfl))
theorem went_follow (u L) : Yields (fun o => ∀ z ∈ o, Went x s z.2) (s.follow r j u L) := by
  unfold State.follow
  split
  case h_3 => exact .pure nofun
  all_goals
    rename_i hs
    have hn : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool := by rw [hs]; nofun
  · split_ifs
    · exact .any fun _ => .pure (on_some (went_put hn rfl (List.Subset.refl _) rfl rfl))
    · exact .pure nofun
  · exact .pure (some_ite (went_put hn rfl (List.subset_cons_self _ _) rfl rfl))
theorem form_core (e : core b = core a) (h : Form a) : Form b := by
  have e1 : b.attempts = a.attempts := congrArg (·.attempts) e
  have e2 : b.seen = a.seen := congrArg (·.seen) e
  have e3 : b.start = a.start := congrArg (·.start) e
  have e4 : b.picks = a.picks := congrArg (·.picks) e
  cases h with
  | two h1 h2 => exact .two (e1.trans h1) (e2.trans (h2.trans e3.symm))
  | ended h1 h2 => exact .ended (e1.trans h1) (e3 ▸ e2.trans h2)
  | three h1 h2 h3 => exact .three (e1.trans h1) (e3 ▸ e2.trans h2) (e4 ▸ h3)
  | four h1 h2 h3 => exact .four (e1.trans h1) (e3 ▸ e2.trans h2) (e4 ▸ h3)
  | done h1 h2 => exact .done (e1.trans h1) (e3 ▸ e2.trans h2)
theorem went_turn (ha : s.requests[c]? = some a) (u y) : Yields (fun o => ∀ z ∈ o, Went (.turn c y) s z.2) (s.turn u c a y) := by
  have t0 : s.tags ⊆ s.tags := List.Subset.refl _
  have t1 {t} : s.tags ⊆ t :: s.tags := List.subset_cons_self _ _
  unfold State.turn
  dsimp only
  split
  case h_4 => exact .pure nofun
  all_goals rename_i ts ht
  · refine .any fun picks => .pure ?_
    split_ifs
    · refine on_some ⟨rfl, t0, .set ha rfl rfl rfl rfl rfl (fun f => ?_) (.inr ⟨_, rfl, by rw [ht]; nofun, rfl⟩)⟩
      cases f with
      | two _ h2 => exact .ended rfl (congrArg _ h2)
      | ended h | three h | four h | done h => cases ht.symm.trans h
    · refine on_some ⟨rfl, t1, .set ha rfl rfl rfl rfl rfl (fun f => ?_) (.inr ⟨_, rfl, by rw [ht]; nofun, rfl⟩)⟩
      cases f with
      | two _ h2 =>
        refine .three rfl (congrArg _ h2) fun i hi => ?_
        obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 hi
        obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 e
        exact Option.isSome_of_mem e
      | ended h | three h | four h | done h => cases ht.symm.trans h
  · refine .pure (on_some ⟨rfl, t1, .set ha rfl rfl rfl rfl rfl (fun f => ?_) (.inr ⟨_, rfl, by rw [ht]; nofun, rfl⟩)⟩)
    cases f with
    | three h1 h2 h3 =>
      cases ht.symm.trans h1
      exact .four rfl (congrArg _ h2) fun i hi => h3 i (by simpa only [Option.isSome_map] using hi)
    | ended h | two h | four h | done h => cases ht.symm.trans h
  · refine .pure (on_some ⟨rfl, t0, .set ha rfl rfl rfl rfl rfl (fun f => ?_) (.inr ⟨_, rfl, by rw [ht]; nofun, rfl⟩)⟩)
    cases f with
    | four h1 h2 h3 => exact .done rfl (congrArg _ h2)
    | ended h | two h | three h | done h => cases ht.symm.trans h
def Still : Call G → Prop | .keygen _ | .batch .. | .reshare .. => False | _ => True
theorem went (hx : Still x) (s : State G) : Yields (fun r => Went x s r.2) (Box.answer x s) := by
  cases x with
  | keygen | batch | reshare => exact hx.elim
  | ora z => exact .map (.all fun _ => .refl)
  | look => exact Went.refl (x := .look)
  | toss ρ v =>
    simp only [Box.answer, State.toss]
    split_ifs
    exacts [.map (.all fun _ => ⟨rfl, List.Subset.refl _, .put rfl fun _ _ _ _ _ _ => rfl⟩), Went.refl (x := .toss ρ v)]
  | net r j y => exact yields_inRun (P := fun o => Went _ s o.2) .refl fun u hu => went_step hu y
  | relay r j L => exact yields_inRun (P := fun o => Went _ s o.2) .refl fun u _ => went_follow u L
  | turn c y => exact yields_inWave (P := fun o => Went _ s o.2) .refl fun u a ha _ => went_turn ha u y
  | unpad c =>
    refine yields_inWave (P := fun o => Went _ s o.2) .refl fun u a ha _ => .pure ?_
    unfold State.unpad
    split <;> first
      | exact some_ite ⟨rfl, List.Subset.refl _, .set ha rfl rfl rfl rfl rfl (form_core rfl) (.inl rfl)⟩ | exact nofun

theorem Lone.same (I : Lone s) {c' : ℕ} (ha : s.requests[c]? = some a) (hb : s.requests[c']? = some b) (e₁ : a.party = b.party)
    (e₂ : a.run = b.run) (e₃ : a.start = b.start) : c = c' := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  rcases lt_trichotomy c c' with h | h | h
  exacts [absurd e₃ (List.pairwise_iff_getElem.1 I.apart _ _ h1 h2 h e₁ e₂), h,
    absurd e₃.symm (List.pairwise_iff_getElem.1 I.apart _ _ h2 h1 h e₁.symm e₂.symm)]
theorem lone_init : Lone (.init : State G) := ⟨nofun, nofun, nofun, .nil⟩
theorem Went.lone (h : Went x s s') (I : Lone s) : Lone s' := by
  obtain ⟨hr, -, h⟩ := h
  cases h with
  | put hw hm =>
    refine ⟨hr ▸ hw ▸ I.run, fun a ha => ?_, hw ▸ I.form, hw ▸ I.apart⟩
    obtain ⟨ts, m, L, d, dw, pool, h1, h2, h3, h4⟩ := I.start a (hw ▸ ha)
    exact ⟨ts, m, L, d, dw, pool, h1, h2, by rw [hm _ _ _ _ _ h3, h3], h4⟩
  | @opened b ts m d dw pool v hw lt hs h1 h2 hb e₁ e₂ hm =>
    have mem {a} (ha : a ∈ s'.requests) : a ∈ s.requests ∨ a = b := by simpa only [hw, List.mem_append, List.mem_singleton] using ha
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
    · rcases mem ha with ha | rfl
      exacts [hr ▸ I.run a ha, hr ▸ lt]
    · rcases mem ha with ha | rfl
      · obtain ⟨ts', m', L, d', dw', pool', h3, h4, h5, h6⟩ := I.start a ha
        rw [hm, member_at]
        split_ifs with h'
        · rw [h'.1, h'.2, hs] at h5; cases h5
          exact ⟨ts', m', L, _, _, _, h3, h4, rfl, fun i hi => by dsimp only; split_ifs; exacts [rfl, h6 i hi]⟩
        · exact ⟨ts', m', L, d', dw', pool', h3, h4, h5, h6⟩
      · exact ⟨ts, m, _, d, dw, _, hb, h1, by rw [hm, member_at, if_pos ⟨rfl, rfl⟩], fun i hi => if_pos hi⟩
    · rcases mem ha with ha | rfl
      exacts [I.form a ha, .two e₁ e₂]
    · rw [hw]
      refine List.pairwise_append.2 ⟨I.apart, List.pairwise_singleton _ _, fun a ha _ h => List.mem_singleton.1 h ▸ fun e₁ e₂ e => ?_⟩
      obtain ⟨ts', m', L, d', dw', pool', h3, ⟨i, hi⟩, h5, h6⟩ := I.start a ha
      rw [e₁, e₂, hs] at h5
      cases h5; cases (h3.symm.trans (e.trans hb))
      exact absurd (h2 i hi) (by rw [h6 i hi]; nofun)
  | @set c a b ha hw hm e₁ e₂ e₃ hf _ =>
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    have ma := List.mem_of_getElem? ha
    have mem {x} (h : x ∈ s'.requests) : x ∈ s.requests ∨ x = b := List.mem_or_eq_of_mem_set (hw ▸ h)
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases mem hx with hx | rfl
      exacts [hr ▸ I.run x hx, by rw [hr, e₂]; exact I.run a ma]
    · rcases mem hx with hx | rfl
      exacts [hm ▸ I.start x hx, by rw [hm, e₁, e₂, e₃]; exact I.start a ma]
    · rcases mem hx with hx | rfl
      exacts [I.form x hx, hf (I.form a ma)]
    · have := I.apart
      rw [← List.pairwise_map (f := fun a : Request G => (a.party, a.run, a.start))
        (R := fun a b => a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 ≠ b.2.2)] at this ⊢
      rw [hw, List.map_set, e₁, e₂, e₃]
      rwa [show (s.requests.map fun a => (a.party, a.run, a.start)).set c (a.party, a.run, a.start) =
          s.requests.map fun a => (a.party, a.run, a.start) from List.ext_getElem? fun i => by
        by_cases e : c = i
        · subst e; simp [lt, (List.getElem?_eq_some_iff.1 ha).2]
        · rw [List.getElem?_set_ne e]]
theorem Form.done_of_four {a : Request G} (f : Form a) {ts m L} (e : a.start = .request ts m :: L) (h : Four a.seen) : a.attempts = .done := by
  cases f <;> rename_i h1 h2 <;> first | exact h1 | skip
  · rw [h2, e] at h; exact h.elim
  · rw [h1] at h; exact h.elim
  · rw [h1] at h; exact h.elim
theorem Lone.done (I : Lone s) (ha : s.requests[c]? = some a) (h : Four a.seen) : a.attempts = .done :=
  let ⟨_, _, _, _, _, _, e, _⟩ := I.start a (List.mem_of_getElem? ha); (I.form a (List.mem_of_getElem? ha)).done_of_four e h
theorem Went.old (h : Went x s s') (ha : s.requests[c]? = some a) (hx : (∀ y, x ≠ .turn c y) ∨ a.attempts = .done) :
    ∃ b, s'.requests[c]? = some b ∧ core b = core a := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  cases h.2.2 with
  | put hw => exact ⟨a, hw ▸ ha, rfl⟩
  | opened hw => exact ⟨a, by rw [hw, List.getElem?_append_left lt, ha], rfl⟩
  | @set c' a' b ha' hw _ _ _ _ _ e =>
    by_cases hc : c' = c
    · subst hc
      cases ha.symm.trans ha'
      refine ⟨b, hw ▸ List.getElem?_set_self lt, e.elim id fun ⟨y, e, n, _⟩ => ?_⟩
      exact (hx.elim (· y e) n).elim
    · exact ⟨a, by rw [hw, List.getElem?_set_ne hc, ha], rfl⟩
theorem Went.new (h : Went x s s') (hb : s'.requests[c]? = some b) (f : Four b.seen) (hx : ∀ y, x ≠ .turn c (.four y)) :
    ∃ a, s.requests[c]? = some a ∧ core b = core a := by
  cases h.2.2 with
  | put hw => exact ⟨b, hw ▸ hb, rfl⟩
  | opened hw _ _ _ _ e _ e' =>
    rw [hw] at hb
    rcases lt_or_ge c s.requests.length with lt | ge
    · exact ⟨b, List.getElem?_append_left lt ▸ hb, rfl⟩
    · rw [List.getElem?_append_right ge] at hb
      cases List.mem_singleton.1 (List.mem_of_getElem? hb)
      rw [e', e] at f; exact f.elim
  | @set c' a' b' ha' hw _ _ _ _ _ e =>
    by_cases hc : c' = c
    · subst hc
      rw [hw, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1] at hb
      cases hb
      refine ⟨a', ha', e.elim id fun ⟨y, e, _, e'⟩ => ?_⟩
      rw [e'] at f
      cases y <;> first | exact f.elim | exact (hx _ e).elim
    · exact ⟨b, by rw [← hb, hw, List.getElem?_set_ne hc], rfl⟩
end MoulinUnaided.Whole.StrongWin
