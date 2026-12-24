import RobustTables.Proof.Joined.Game.KeepsTurnTools

/-! # A step of a run keeps the invariant, and the simulator follows it -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open Keeping
namespace Turning
variable {U : Sets p.Party p.f} {w : Hid J C} {key : Key} {a : Under J C} {s : J.Inside C} {K K' : Records J} {T : J.R.Track} {u : Seats J C}
  {j : p.Party} {b : Name}

theorem twice {β : Type} (f : p.Party → Name → β) (v : β) (l n) : update f j (update (f j) b v) l n = if l = j ∧ n = b then v else f l n := by
  by_cases e : l = j <;> simp [e, update_apply]
theorem twice_self {β : Type} (f : p.Party → Name → β) (v : β) : update f j (update (f j) b v) j b = v := by simp
/-- The state after a step with no pass. -/
abbrev onto (s : J.Inside C) (T : J.R.Track) (u : Seats J C) : J.Inside C := ((s.1.1, T, s.1.2.2), u)
variable (U w key) in
/-- What a record says of the run of `j` on `b`. -/
def Says (s : J.Inside C) (j : p.Party) (b : Name) (r : J.Record) : Prop :=
  ∃ G ∈ groundOf key s b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = entryOf U w G b j r.now ()
/-- A step that changes one run, its record and the seats. -/
theorem kept_run (k : Kept U w key a.low s K) (hk : T.known = s.1.2.1.known) (ho : T.offers = s.1.2.1.offers) (l : Lasts s.2 u)
    (away : ∀ i n, ¬ (i = j ∧ n = b) → T.runs i n = s.1.2.1.runs i n ∧ K' i n = K i n)
    (seat : ∀ v, T.runs j b = some (v, .committed) → ∃ G ∈ groundOf key s b, ∃ x, u.1.seat v.last j = some x ∧ x.m = entryOf U w G b j v)
    (record : ∀ r, K' j b = some r → j ∈ X.crew b ∧ s.1.1.1.names none ≠ none ∧ (∃ v ph, T.runs j b = some (v, ph) ∧ (ph ≠ .over → v = r.now)) ∧
      Says U w key s j b r) : Kept U w key a.low (onto s T u) K' := by
  have g (n) : groundOf key (onto s T u) n = groundOf key s n := by simp only [groundOf, hk, ho]
  refine ⟨k.old, k.run, k.slots, fun n e => ?_, fun i n v e => ?_, fun i n r e => ?_⟩
  · dsimp only at e ⊢
    rw [ho] at e; rw [hk]; exact k.offers n e
  · rw [g]
    by_cases c : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := c
      exact seat v e
    · obtain ⟨G, c₁, x, c₂, c₃⟩ := k.seats i n v ((away i n c).1.symm.trans e)
      obtain ⟨x', d₁, d₂⟩ := l _ _ _ c₂
      exact ⟨G, c₁, x', d₁, d₂.trans c₃⟩
  · rw [g]
    by_cases c : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := c
      exact record r e
    · have := k.records i n r ((away i n c).2.symm.trans e)
      rwa [← (away i n c).1] at this
/-- The run ends or stays, and the record stays. -/
theorem kept_over (k : Kept U w key a.low s K) (l : Lasts s.2 u) (v : J.R.Sight) : Kept U w key a.low (onto s (s.1.2.1.put j b v .over) u) K :=
  kept_run (j := j) (b := b) k rfl rfl l (fun i n c => ⟨(twice ..).trans (if_neg c), rfl⟩) (fun _ e => nomatch (twice_self ..).symm.trans e) fun r e =>
    let ⟨c₁, c₂, _, c₄⟩ := k.records j b r e; ⟨c₁, c₂, ⟨v, .over, twice_self .., fun c => (c rfl).elim⟩, c₄⟩
theorem kept_seats (k : Kept U w key a.low s K) (l : Lasts s.2 u) : Kept U w key a.low (onto s s.1.2.1 u) K :=
  ⟨k.old, k.run, k.slots, k.offers, fun i n v e => let ⟨G, c₁, _, c₂, c₃⟩ := k.seats i n v e; let ⟨x', d₁, d₂⟩ := l _ _ _ c₂; ⟨G, c₁, x', d₁, d₂.trans c₃⟩,
    k.records⟩
theorem ground_eq {G G'} (e : G ∈ groundOf key s b) (e' : G' ∈ groundOf key s b) : G = G' := Option.some.inj ((Option.mem_def.1 e).symm.trans e')

theorem kept_start (k : Kept U w key a.low s K) (y : Bytes) {r} (hr : r ∈ (turned U w key a (.start j b y) s).support) :
    Kept U w key a.low (onto s r.1.2.1 r.2) (recordOf a.links K (.start j b y) r.1.1) ∧ r.1.2.1.known = s.1.2.1.known ∧ r.1.2.1.offers = s.1.2.1.offers ∧
      (r.1.1 ≠ none → s.1.2.1.offers b ≠ none) := by
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rcases onBatch_cases key s j b with no | ⟨G, ground, ready, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, fun e => (e rfl).elim⟩
  rw [yes] at hr
  split_ifs at hr with c
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, fun e => (e rfl).elim⟩
  rw [(gives_extra w a _).seq, (gives_send w a _).seq] at hr
  rw [mem_lawWith_pure.1 hr]
  obtain ⟨_, o, -, ho, -⟩ := mem_ground.1 ground
  refine ⟨kept_run (j := j) (b := b) k rfl rfl (.refl _) (fun i n c => ⟨(twice ..).trans (if_neg c), (twice ..).trans (if_neg c)⟩)
    (fun _ e => nomatch (twice_self ..).symm.trans e) fun r e => ?_, rfl, rfl, fun _ => ho.trans_ne nofun⟩
  obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
  refine ⟨(mem_sdiff.1 (k.run.crew j b (.inr ready))).1, ?_, ⟨_, .talking, twice_self .., fun _ => rfl⟩, G, ground, fun z hz => ?_, nofun⟩
  · exact ((k.old.first j b).resolve_left (by rw [ready]; nofun)).resolve_left (by rw [ready]; nofun)
  · rw [List.mem_singleton.1 hz]

theorem kept_reply (k : Kept U w key a.low s K) (y : J.R.Reply) {r} (hr : r ∈ (turned U w key a (.reply j b y) s).support) :
    Kept U w key a.low (onto s r.1.2.1 r.2) (recordOf a.links K (.reply j b y) r.1.1) ∧ r.1.2.1.known = s.1.2.1.known ∧ r.1.2.1.offers = s.1.2.1.offers := by
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rcases onBatch_cases key s j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩
  rw [yes] at hr
  rcases run : s.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.talking =>
    by_cases c : v.Takes b y
    swap
    · rw [if_neg c] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩
    rw [if_pos c, (gives_extra w a _).seq] at hr
    generalize hv : ({ v with
      last := (a.links (.inl (.step (v.said.length + 1) v.last y))).1
      said := v.said ++ [(y, (a.links (.inl (.step (v.said.length + 1) v.last y))).2)] } : J.R.Sight) = v' at hr
    have next {u : Seats J C} (l : Lasts s.2 u) (z : J.R.Msg ⊕ J.R.Dg) (ph : Course.Phase) (msg : ∀ m, z = .inl m → m = Wording.real w.1 (v'.sending C U.1 G b j))
        (seat : ph = .committed → ∃ x, u.1.seat v'.last j = some x ∧ x.m = entryOf U w G b j v') :
        Kept U w key a.low (onto s (s.1.2.1.put j b v' ph) u) (recordOf a.links K (.reply j b y) (some z)) := by
      have seat' (x) (e : (s.1.2.1.put j b v' ph).runs j b = some (x, .committed)) :
          ∃ G ∈ groundOf key s b, ∃ x', u.1.seat x.last j = some x' ∧ x'.m = entryOf U w G b j x := by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((twice_self ..).symm.trans e))
        exact ⟨G, ground, seat rfl⟩
      simp only [recordOf]
      rcases old : K j b with _ | t
      · exact kept_run (j := j) (b := b) k rfl rfl l (fun i n c => ⟨(twice ..).trans (if_neg c), rfl⟩) seat' fun r e => nomatch old.symm.trans e
      obtain ⟨c₁, c₂, ⟨v₀, ph₀, c₃, c₄⟩, G', ground', said, -⟩ := k.records j b t old
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
      obtain rfl : G = G' := ground_eq ground ground'
      have now := c₄ nofun
      refine kept_run (j := j) (b := b) k rfl rfl l (fun i n c => ⟨(twice ..).trans (if_neg c), (twice ..).trans (if_neg c)⟩) seat' fun r e => ?_
      obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
      rw [← now, hv]
      refine ⟨c₁, c₂, ⟨v', ph, twice_self .., fun _ => rfl⟩, G, ground, fun x hx => (List.mem_append.1 hx).elim (said x) fun hx => ?_, nofun⟩
      rcases z with m | d
      · rw [List.mem_singleton.1 hx]; exact msg m rfl
      · cases hx
    split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact ⟨kept_over k (.refl _) _, rfl, rfl⟩
    · rw [(gives_send w a _).seq] at hr
      rw [mem_lawWith_pure.1 hr]
      exact ⟨next (.refl _) _ _ (fun m e => (Sum.inl.inj e).symm) nofun, rfl, rfl⟩
    · obtain ⟨⟨h, u⟩, hh, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨l, seat⟩ := mem_commit hh
      rw [mem_lawWith_pure.1 hr]
      rcases h with _ | h
      · simp only [if_true]; exact ⟨kept_over k l v', rfl, rfl⟩
      · exact ⟨next l (.inr h) _ nofun fun _ => by subst hv; exact seat nofun, rfl, rfl⟩
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩

theorem kept_root (k : Kept U w key a.low s K) (ρ : J.R.Dg) {r} (hr : r ∈ (turned U w key a (.root j b ρ) s).support) :
    Kept U w key a.low (onto s r.1.2.1 r.2) (recordOf a.links K (.root j b ρ) r.1.1) ∧ r.1.2.1.known = s.1.2.1.known ∧ r.1.2.1.offers = s.1.2.1.offers := by
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rcases onBatch_cases key s j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩
  rw [yes] at hr
  rcases run : s.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.committed =>
    obtain ⟨⟨e, u⟩, hh, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨l, shown⟩ := mem_root hh
    have k' := kept_seats k l
    refine ⟨?_, rfl, rfl⟩
    rcases e with _ | e
    · exact k'
    simp only [recordOf]
    rcases old : K j b with _ | t
    · exact k'
    obtain ⟨c₁, c₂, ⟨v₀, ph₀, c₃, c₄⟩, G', ground', said, -⟩ := k.records j b t old
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
    refine kept_run (j := j) (b := b) k rfl rfl l (fun i n c => ⟨rfl, (twice ..).trans (if_neg c)⟩) (k'.seats j b) fun r h => ?_
    obtain rfl := Option.some.inj ((twice_self ..).symm.trans h)
    refine ⟨c₁, c₂, ⟨v, _, run, c₄⟩, G', ground', said, fun z hz => ?_⟩
    obtain ⟨G'', ground'', x, d₁, d₂⟩ := k.seats j b v run
    obtain ⟨x', d₃, d₄⟩ := shown e rfl
    obtain rfl : G' = G'' := ground_eq ground' ground''
    obtain rfl : x = x' := Option.some.inj (d₁.symm.trans d₃)
    rw [← Option.some.inj (Option.mem_def.1 hz), d₄, d₂, c₄ nofun]
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩

theorem kept_list (k : Kept U w key a.low s K) (E) {r} (hr : r ∈ (turned U w key a (.list j b E) s).support) :
    Kept U w key a.low (onto s r.1.2.1 r.2) K ∧ r.1.2.1.known = s.1.2.1.known ∧ r.1.2.1.offers = s.1.2.1.offers := by
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rcases onBatch_cases key s j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩
  rw [yes] at hr
  rcases run : s.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.committed =>
    obtain ⟨⟨e, u⟩, hh, rfl⟩ := mem_lawWith_map.1 hr
    have l := mem_list hh
    dsimp only
    split_ifs
    exacts [⟨kept_seats k l, rfl, rfl⟩, ⟨kept_over k l v, rfl, rfl⟩]
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl⟩

/-- All steps, before the pass. -/
theorem kept_turn (k : Kept U w key a.low s K) (x : J.R.Turn C) {r} (hr : r ∈ (turned U w key a x s).support) :
    Kept U w key a.low (onto s r.1.2.1 r.2) (recordOf a.links K x r.1.1) ∧ Grew s (onto s r.1.2.1 r.2) ∧
      ∀ z, Tracks z s → Tracks (followed z (.inr x) r.1.1) (onto s r.1.2.1 r.2) := by
  have same {K'} (h : Kept U w key a.low (onto s r.1.2.1 r.2) K' ∧ r.1.2.1.known = s.1.2.1.known ∧ r.1.2.1.offers = s.1.2.1.offers) :
      Kept U w key a.low (onto s r.1.2.1 r.2) K' ∧ Grew s (onto s r.1.2.1 r.2) ∧ ∀ z, Tracks z s → Tracks z (onto s r.1.2.1 r.2) :=
    ⟨h.1, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => h.2.1, fun n _ => congrFun h.2.2 n⟩,
      fun z e => ⟨e.1, e.2.1.trans h.2.1.symm, e.2.2.trans (by dsimp only; rw [h.2.2])⟩⟩
  cases x with
  | ask z =>
    refine same ?_
    rw [turned_eq] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have : y.2 = s.2 := by
      split_ifs at hy
      · rw [mem_lawWith_pure.1 hy]
      · rw [(gives_extra w a _).law_map, PMF.mem_support_pure_iff] at hy; rw [hy]
    dsimp only
    rw [this]
    exact ⟨k, rfl, rfl⟩
  | fix n =>
    rw [turned_eq] at hr
    rw [mem_lawWith_pure.1 hr]
    have g : Grew s (onto s { s.1.2.1 with known := some (s.1.2.1.known.getD n) } s.2) := ⟨fun _ _ => id, fun _ _ => rfl, fun e => by
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      show some (s.1.2.1.known.getD n) = _
      rw [e]; rfl, fun _ _ => rfl⟩
    exact ⟨kept_of k g k.old k.run k.slots (fun _ => .inl) rfl rfl, g, fun z e => ⟨e.1, congrArg (fun m : Option J.R.Known => some (m.getD n)) e.2.1, e.2.2⟩⟩
  | offer n o =>
    rw [turned_eq] at hr
    have iff (z) (e : Tracks z s) : (z.1.known ≠ none ∧ z.1.offers n = none ∧ ∀ i ∈ X.attempts n, z.1.front.names (some (.attempt i)) ≠ none) ↔
        s.1.2.1.known ≠ none ∧ s.1.2.1.offers n = none ∧ ∀ i ∈ X.attempts n, s.1.1.1.names (some (.attempt i)) ≠ none := by
      rw [e.2.1, e.2.2, show z.1.front.names = _ from e.1.1]
      simp only [Option.map_eq_none_iff]
    simp only [Course.running] at hr
    split_ifs at hr with c
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_sample] at hy
      obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have g : Grew s (onto s { s.1.2.1 with offers := update s.1.2.1.offers n (some (o, μ)) } s.2) :=
        ⟨fun _ _ => id, fun _ _ => rfl, fun _ => rfl, fun i e => update_of_ne (by rintro rfl; exact e c.2.1) ..⟩
      refine ⟨kept_of k g k.old k.run k.slots (fun i e => ?_) rfl rfl, g, fun z e => ?_⟩
      · by_cases d : i = n
        · subst d; exact .inr ⟨c.1, c.2.2⟩
        · exact .inl ((update_of_ne d ..).symm.trans_ne e)
      · simp only [followed, if_pos ((iff z e).2 c)]
        refine ⟨e.1, e.2.1, funext fun i => ?_⟩
        dsimp only
        by_cases d : i = n
        · subst d; rw [update_self, update_self]; rfl
        · rw [update_of_ne d, update_of_ne d, e.2.2]
    · rw [mem_lawWith_pure.1 hr]
      refine ⟨k, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun z e => ?_⟩
      simp only [followed, if_neg fun d => c ((iff z e).1 d)]
      exact e
  | start j b y => exact same (let h := kept_start k y hr; ⟨h.1, h.2.1, h.2.2.1⟩)
  | reply j b y => exact same (kept_reply k y hr)
  | root j b ρ => exact same (kept_root k ρ hr)
  | list j b E => exact same (kept_list k E hr)
theorem Stays.trans {c : All X} {s₁ s₂ s₃ : J.Inside C} (h : Stays w key c s₁ s₂) (h' : Stays w key c s₂ s₃) : Stays w key c s₁ s₃ := fun src runs e =>
  let ⟨x, y⟩ := h src runs e; let ⟨x', y'⟩ := h' src runs x; ⟨x', fun t side => (y' t side).trans (y t side)⟩
end Turning
open Turning

theorem keepsTurn_of (core : KeepsCore) : KeepsTurn := fun p X J _ _ C U w Q ε key a s K fine k => by
  refine ⟨fun x r hr => ?_, fun j b y r hr e => ?_⟩ <;> rw [below_turn] at hr <;> obtain ⟨⟨⟨z, T, o⟩, u⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · obtain ⟨k', g, t⟩ := kept_turn k x hz
    have st : Stays w key a.low s (onto s T u) := stays_of g (Sworn.Stays.refl _ _)
    rcases o with _ | y
    · exact ⟨k', st, t⟩
    obtain ⟨c, d⟩ := (core p X J C U w Q ε key a.low fine).2 (.pass y.1 y.2.1 y.2.2.first.2) (onto s T u) _ (s.1.2.2 ∨ Course.Breaks s.1.1 y.2.1 y.2.2) k' nofun
      ((), s.1.1.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), s.1.1.2) (Pairs.mem_pure.2 rfl)
    refine ⟨c, Stays.trans st d, fun v e => ?_⟩
    obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := t v e
    obtain ⟨n₁, n₂⟩ := Sworn.Following.note_names s.1.1.1 ∅ (.pass y.1 y.2.1 y.2.2.first.2) nofun
    exact ⟨⟨e₁.trans n₁.symm, e₂.trans n₂.symm, e₃⟩, e₄⟩
  · obtain ⟨-, -, ho, h⟩ := kept_start k y hz
    have : T.offers b ≠ none := (congrFun ho b).trans_ne (h e)
    rcases o with _ | y <;> exact this

end RobustTables.Knitting
