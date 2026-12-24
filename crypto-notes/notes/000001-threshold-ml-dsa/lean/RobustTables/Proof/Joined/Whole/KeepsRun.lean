import RobustTables.Proof.Joined.Whole.KeepsRunTools

/-! # A step of a run keeps the invariants -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Both.Turning (Lasts twice_self)
variable {Z : Setup E J} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {j : p.Party} {b : Name} {ε : ℝ} {T : J.R.Track} {u : Seats J.toJoint C} {K : Records J.toJoint}
namespace Running
theorem both {β : Type} (f : p.Party → Name → β) (v : β) (l n) : update f j (update (f j) b v) l n = if l = j ∧ n = b then v else f l n := Both.Turning.twice ..
variable (Z a) in
/-- What a record says of the run of j on b. -/
def Says (s : Inside E J.toJoint) (L : Book' C C' J) (j : p.Party) (b : Name) (r : J.Record) : Prop :=
  ∃ G ∈ groundOf Z a s L j b, (∀ y ∈ r.said, y.2 = Wording.real Z.w (y.1.sending C {j} G b j)) ∧ ∀ e ∈ r.entry, e = entryOf Z G b j r.now ()
/-- A step that changes one run that is not over, its record and the seats. -/
theorem kept_run (k : Kept Z a s L) (hk : T.known = s.1.1.track.known) (ho : T.offers = s.1.1.track.offers) (l : Lasts s.1.2 u)
    (live : ∀ v, s.1.1.track.runs j b ≠ some (v, .over))
    (away : ∀ i n, ¬ (i = j ∧ n = b) → T.runs i n = s.1.1.track.runs i n ∧ K i n = L.records i n)
    (seat : ∀ v, T.runs j b = some (v, .committed) → ∃ G ∈ groundOf Z a s L j b, ∃ x, u.1.seat v.last j = some x ∧ x.m = entryOf Z G b j v)
    (held : K j b ≠ none)
    (record : ∀ r, K j b = some r → (∃ v ph, T.runs j b = some (v, ph) ∧ (ph ≠ .over → v = r.now)) ∧ Says Z a s L j b r) :
    Kept Z a (amid s T u) { L with records := K } := by
  have g (i n) : groundOf Z a (amid s T u) { L with records := K } i n = groundOf Z a s L i n := by simp only [groundOf, hk, ho]; rfl
  refine ⟨k.engine, ⟨k.ties.fixed, k.ties.salts, k.ties.runs, k.ties.known.trans hk.symm, fun n => (k.ties.offers n).trans (by rw [← ho]), k.ties.takers,
    k.ties.set, k.ties.named, k.ties.keyed, k.ties.dealt, k.ties.has⟩, own_amid k.own fun i n ⟨⟨v, c₁⟩, r, c₂, c₃⟩ => ?_, k.rear,
    ⟨fun i n v e => ?_, fun i n e => ?_, fun i n r e => ?_⟩⟩
  · have c : ¬ (i = j ∧ n = b) := by rintro ⟨rfl, rfl⟩; exact live v c₁
    exact ⟨⟨v, (away i n c).1.trans c₁⟩, r, (away i n c).2.trans c₂, c₃⟩
  · rw [g]
    by_cases c : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := c
      exact seat v e
    · obtain ⟨G, c₁, x, c₂, c₃⟩ := k.ran.seats i n v ((away i n c).1.symm.trans e)
      obtain ⟨x', d₁, d₂⟩ := l _ _ _ c₂
      exact ⟨G, c₁, x', d₁, d₂.trans c₃⟩
  · by_cases c : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := c
      exact held
    · exact (away i n c).2.trans_ne (k.ran.runs i n ((away i n c).1.symm.trans_ne e))
  · rw [g]
    by_cases c : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := c
      exact record r e
    · have := k.ran.records i n r ((away i n c).2.symm.trans e)
      rwa [← (away i n c).1] at this
/-- The run ends, and the record stays. -/
theorem kept_over (k : Kept Z a s L) (l : Lasts s.1.2 u) {v₀ ph} (run : s.1.1.track.runs j b = some (v₀, ph)) (hp : ph ≠ .over) (v : J.R.Sight) :
    Kept Z a (amid s (s.1.1.track.put j b v .over) u) L :=
  kept_run (j := j) (b := b) (K := L.records) k rfl rfl l (fun _ e => hp (Prod.mk.inj (Option.some.inj (run.symm.trans e))).2)
    (fun i n c => ⟨(both ..).trans (if_neg c), rfl⟩) (fun _ e => nomatch (twice_self ..).symm.trans e) (k.ran.runs j b (run.trans_ne nofun)) fun r e =>
    ⟨⟨v, .over, twice_self .., fun c => (c rfl).elim⟩, (k.ran.records j b r e).2⟩
theorem kept_seats (k : Kept Z a s L) (l : Lasts s.1.2 u) : Kept Z a (amid s s.1.1.track u) L :=
  ⟨k.engine, k.ties, ⟨k.own.dealt, k.own.kept, k.own.ready, k.own.passed, k.own.marks, fun i c e => by have := k.own.said i c e; cases c <;> exact this⟩, k.rear,
    fun i n v e => let ⟨G, c₁, _, c₂, c₃⟩ := k.ran.seats i n v e; let ⟨x', d₁, d₂⟩ := l _ _ _ c₂; ⟨G, c₁, x', d₁, d₂.trans c₃⟩, k.ran.runs, k.ran.records⟩
variable (Z a) in
/-- The step keeps the invariants, names nothing and is no pass. -/
def Mild (s : Inside E J.toJoint) (L : Book' C C' J) (x : J.R.Turn C) (r : (x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J.toJoint C × Eng E) : Prop :=
  Kept Z a (amid s r.1.2.1 r.2.1) { L with records := recordOf a.links L.records x r.1.1 } ∧ r.1.2.1.known = s.1.1.track.known ∧
    r.1.2.1.offers = s.1.1.track.offers ∧ r.2.2 = s.2 ∧ r.1.2.2 = none

theorem kept_start (good : Good Z ε) (k : Kept Z a s L) (y : Bytes) {r} (hr : r ∈ (ran Z a (.start j b y) s).support) : Mild Z a s L (.start j b y) r := by
  simp only [ran, Chain.running] at hr
  rcases onOwn_cases good k j b with no | ⟨G, ground, G', -, same, yes⟩
  · rw [no, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩
  rw [yes, lawWith_seq, hall_below, engine_result, PMF.pure_map, PMF.pure_bind] at hr
  dsimp only at hr
  split_ifs at hr with c
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩
  rw [(hall_extra Z a _).seq, (hall_send Z a _).seq] at hr
  rw [mem_lawWith_pure.1 hr]
  refine ⟨kept_run (j := j) (b := b) k rfl rfl (.refl _) (fun _ e => nomatch c.1.symm.trans e) (fun i n c => ⟨(both ..).trans (if_neg c), (both ..).trans (if_neg c)⟩)
    (fun _ e => nomatch (twice_self ..).symm.trans e) ((twice_self ..).trans_ne nofun) fun r e => ?_, rfl, rfl, rfl, rfl⟩
  obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
  refine ⟨⟨_, .talking, twice_self .., fun _ => rfl⟩, G, ground, fun z hz => ?_, nofun⟩
  rw [List.mem_singleton.1 hz, ← (same _).1]

theorem kept_reply (good : Good Z ε) (k : Kept Z a s L) (y : J.R.Reply) {r} (hr : r ∈ (ran Z a (.reply j b y) s).support) : Mild Z a s L (.reply j b y) r := by
  simp only [ran, Chain.running] at hr
  rcases onOwn_cases good k j b with no | ⟨G, ground, G', -, same, yes⟩
  · rw [no, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩
  rw [yes] at hr
  rcases run : s.1.1.track.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.talking =>
    by_cases c : v.Takes b y
    swap
    · rw [if_neg c] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩
    rw [if_pos c, (hall_extra Z a _).seq] at hr
    generalize hv : ({ v with
      last := (a.links (.inl (.step (v.said.length + 1) v.last y))).1
      said := v.said ++ [(y, (a.links (.inl (.step (v.said.length + 1) v.last y))).2)] } : J.R.Sight) = v' at hr
    have next {u : Seats J.toJoint C} (l : Lasts s.1.2 u) (z : J.R.Msg ⊕ J.R.Dg) (ph : Course.Phase) (msg : ∀ m, z = .inl m → m = Wording.real Z.w (v'.sending C {j} G b j))
        (seat : ph = .committed → ∃ x, u.1.seat v'.last j = some x ∧ x.m = entryOf Z G b j v') :
        Kept Z a (amid s (s.1.1.track.put j b v' ph) u) { L with records := recordOf a.links L.records (.reply j b y) (some z) } := by
      have seat' (x) (e : (s.1.1.track.put j b v' ph).runs j b = some (x, .committed)) :
          ∃ G ∈ groundOf Z a s L j b, ∃ x', u.1.seat x.last j = some x' ∧ x'.m = entryOf Z G b j x := by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((twice_self ..).symm.trans e))
        exact ⟨G, ground, seat rfl⟩
      obtain ⟨t, old⟩ := Option.ne_none_iff_exists'.1 (k.ran.runs j b (run.trans_ne nofun))
      simp only [recordOf, old, Option.elim_some]
      obtain ⟨⟨v₀, ph₀, c₃, c₄⟩, G'', ground', said, -⟩ := k.ran.records j b t old
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
      obtain rfl : G = G'' := ground_eq ground ground'
      have now := c₄ nofun
      refine kept_run (j := j) (b := b) k rfl rfl l (fun _ e => nomatch run.symm.trans e) (fun i n c => ⟨(both ..).trans (if_neg c), (both ..).trans (if_neg c)⟩) seat'
        ((twice_self ..).trans_ne nofun) fun r e => ?_
      obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
      rw [← now, hv]
      refine ⟨⟨v', ph, twice_self .., fun _ => rfl⟩, G, ground, fun x hx => (List.mem_append.1 hx).elim (said x) fun hx => ?_, nofun⟩
      rcases z with m | d
      · rw [List.mem_singleton.1 hx]; exact msg m rfl
      · cases hx
    split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact ⟨kept_over k (.refl _) run nofun _, rfl, rfl, rfl, rfl⟩
    · rw [(hall_send Z a _).seq] at hr
      rw [mem_lawWith_pure.1 hr]
      exact ⟨next (.refl _) _ _ (fun m e => by rw [← Sum.inl.inj e, (same _).1]) nofun, rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨h, u, e⟩, hh, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨he, l, seat⟩ := mem_commit hh
      rw [(same _).2] at seat
      rw [mem_lawWith_pure.1 hr]
      rcases h with _ | h
      · simp only [if_true]; exact ⟨kept_over k l run nofun v', rfl, rfl, he, rfl⟩
      · exact ⟨next l (.inr h) _ nofun fun _ => by subst hv; exact seat nofun, rfl, rfl, he, rfl⟩
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩

theorem kept_root (good : Good Z ε) (k : Kept Z a s L) (ρ : J.R.Dg) {r} (hr : r ∈ (ran Z a (.root j b ρ) s).support) : Mild Z a s L (.root j b ρ) r := by
  simp only [ran, Chain.running] at hr
  rcases onOwn_cases good k j b with no | ⟨G, ground, G', -, -, yes⟩
  · rw [no, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩
  rw [yes] at hr
  rcases run : s.1.1.track.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.committed =>
    obtain ⟨⟨e, u, _⟩, hh, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨he, l, shown⟩ := mem_root hh
    have k' := kept_seats k l
    refine ⟨?_, rfl, rfl, he, rfl⟩
    rcases e with _ | e
    · exact k'
    obtain ⟨t, old⟩ := Option.ne_none_iff_exists'.1 (k.ran.runs j b (run.trans_ne nofun))
    simp only [recordOf, old, Option.elim_some]
    obtain ⟨⟨v₀, ph₀, c₃, c₄⟩, G', ground', said, -⟩ := k.ran.records j b t old
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
    refine kept_run (j := j) (b := b) k rfl rfl l (fun _ e => nomatch run.symm.trans e) (fun i n c => ⟨rfl, (both ..).trans (if_neg c)⟩) (k'.ran.seats j b)
      ((twice_self ..).trans_ne nofun) fun r h => ?_
    obtain rfl := Option.some.inj ((twice_self ..).symm.trans h)
    refine ⟨⟨v, _, run, c₄⟩, G', ground', said, fun z hz => ?_⟩
    obtain ⟨G'', ground'', x, d₁, d₂⟩ := k.ran.seats j b v run
    obtain ⟨x', d₃, d₄⟩ := shown e rfl
    obtain rfl : G' = G'' := ground_eq ground' ground''
    obtain rfl : x = x' := Option.some.inj (d₁.symm.trans d₃)
    rw [← Option.some.inj (Option.mem_def.1 hz), d₄, d₂, c₄ nofun]
  all_goals rw [mem_lawWith_pure.1 hr]; exact ⟨k, rfl, rfl, rfl, rfl⟩

theorem kept_list (rear : RearStays) (good : Good Z ε) (k : Kept Z a s L) (l) : ∀ r ∈ (acted Z a (.run (.list j b l)) s).support, Kept Z a r.2 L ∧ Grew s L r.2 L := by
  intro r hr
  have same : Grew s L s L := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [acted_run] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [ran, Chain.running] at hy
  rcases onOwn_cases good k j b with no | ⟨G, ground, G', ready, -, yes⟩
  · rw [no, PMF.mem_support_pure_iff] at hy; rw [hy]; exact ⟨k, same⟩
  rw [yes] at hy
  rcases run : s.1.1.track.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hy
  case some.committed =>
    by_cases made : Chain.Made s.1.1.home j v.first.2
    swap
    · rw [if_neg made] at hy; rw [mem_lawWith_pure.1 hy]; exact ⟨k, same⟩
    rw [if_pos made] at hy
    obtain ⟨⟨e, u, z⟩, hh, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨he, h⟩ := mem_list hh
    dsimp only at he h ⊢
    subst he
    by_cases c : e = some True
    · subst c
      obtain ⟨t, old⟩ := Option.ne_none_iff_exists'.1 (k.ran.runs j b (run.trans_ne nofun))
      obtain ⟨⟨v₀, ph₀, c₃, c₄⟩, -⟩ := k.ran.records j b t old
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
      simp only [if_true, reduceCtorEq, if_false]
      exact ⟨kept_pass rear good (kept_over k h run nofun v) (twice_self ..) old (c₄ nofun) ready _,
        fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · rw [if_neg c]
      split_ifs
      exacts [⟨kept_seats k h, grew_amid rfl rfl⟩, ⟨kept_over k h run nofun v, grew_amid rfl rfl⟩]
  all_goals rw [mem_lawWith_pure.1 hy]; exact ⟨k, same⟩
theorem of_mild {x : J.R.Turn C} (h : ∀ r ∈ (ran Z a x s).support, Mild Z a s L x r) : ∀ r ∈ (acted Z a (.run x) s).support,
    Kept Z a r.2 { L with records := recordOf a.links L.records x r.1 } ∧ Grew s L r.2 { L with records := recordOf a.links L.records x r.1 } := by
  intro r hr
  rw [acted_run] at hr
  obtain ⟨⟨⟨y, T, o⟩, u, e⟩, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h _ hy
  dsimp only at c₁ c₂ c₃ c₄ c₅
  subst c₄ c₅
  exact ⟨c₁, grew_amid c₂ c₃⟩
/-- The known values of the runs and an offer are named. -/
theorem kept_named (good : Good Z ε) (k : Kept Z a s L) {kn of} (runs : T.runs = s.1.1.track.runs) (hk : kn = T.known) (ho : ∀ n, of n = (T.offers n).map (·.1))
    (gk : s.1.1.track.known ≠ none → T.known = s.1.1.track.known) (go : ∀ n, s.1.1.track.offers n ≠ none → T.offers n = s.1.1.track.offers n) :
    Kept Z a (amid s T s.1.2) { L with known := kn, offers := of } ∧ Grew s L (amid s T s.1.2) { L with known := kn, offers := of } :=
  have g : Grew s L (amid s T s.1.2) { L with known := kn, offers := of } := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, gk, go, fun _ _ _ => rfl⟩
  ⟨⟨k.engine, ⟨k.ties.fixed, k.ties.salts, k.ties.runs, hk, ho, k.ties.takers, k.ties.set, k.ties.named, k.ties.keyed, k.ties.dealt, k.ties.has⟩,
    own_amid (K := L.records) k.own fun _ _ e => ⟨runs ▸ e.1, e.2⟩, k.rear, ranStays _ _ _ _ _ _ _ Z ε good a s L _ _ k g runs rfl rfl⟩, g⟩
end Running
open Running

theorem keepsRun_of (rear : RearStays) : KeepsRun := fun p F Y C C' E J _ _ Z ε good => by
  refine ⟨fun x a s L k => ?_, fun a s j b y r hr e => ?_⟩
  · cases x with
    | ask z =>
      intro r hr
      rw [acted_ask, PMF.mem_support_pure_iff] at hr
      rw [hr]
      exact ⟨k, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    | fix n =>
      intro r hr
      rw [acted_run] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [mem_lawWith_pure.1 hy]
      refine kept_named (T := { s.1.1.track with known := some (s.1.1.track.known.getD n) }) good k rfl
        (congrArg (fun m : Option J.R.Known => some (m.getD n)) k.ties.known) k.ties.offers (fun e => ?_) fun _ _ => rfl
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      show some (s.1.1.track.known.getD n) = _
      rw [e]; rfl
    | offer n o =>
      intro r hr
      rw [acted_run] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have iff : (L.known ≠ none ∧ L.offers n = none ∧ ∃ j, L.kept j n ≠ none) ↔
          s.1.1.track.known ≠ none ∧ s.1.1.track.offers n = none ∧ (s.1.1.home.takers n).Nonempty := by
        rw [k.ties.known, k.ties.offers, k.ties.takers, Option.map_eq_none_iff]
      simp only [ran, Chain.running] at hy
      simp only [logAfter, Log.after]
      split_ifs at hy with c
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
        rw [lawWith_sample] at hz
        obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
        rw [if_pos (iff.2 c)]
        refine kept_named (T := { s.1.1.track with offers := update s.1.1.track.offers n (some (o, μ)) }) good k rfl k.ties.known (fun i => ?_) (fun _ => rfl)
          fun i e => update_of_ne (by rintro rfl; exact e c.2.1) ..
        dsimp only
        by_cases d : i = n
        · subst d; rw [update_self, update_self]; rfl
        · rw [update_of_ne d, update_of_ne d, k.ties.offers]
      · rw [mem_lawWith_pure.1 hy, if_neg fun d => c (iff.1 d)]
        exact ⟨k, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    | start j b y => exact of_mild fun _ => kept_start good k y
    | reply j b y => exact of_mild fun _ => kept_reply good k y
    | root j b ρ => exact of_mild fun _ => kept_root good k ρ
    | list j b l => exact kept_list rear good k l
  · rw [acted_run] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp only [ran, Chain.running] at hz
    rw [hall_onOwn] at hz
    split at hz
    swap
    · rw [PMF.mem_support_pure_iff] at hz; exact (e (by rw [hz])).elim
    rename_i k o hk ho
    split_ifs at hz
    swap
    · rw [PMF.mem_support_pure_iff] at hz; exact (e (by rw [hz])).elim
    rw [lawWith_seq, hall_below, engine_result, PMF.pure_map, PMF.pure_bind] at hz
    dsimp only at hz
    split_ifs at hz
    swap
    · exact (e (by rw [mem_lawWith_pure.1 hz])).elim
    rw [(hall_extra Z a _).seq, (hall_send Z a _).seq] at hz
    rw [mem_lawWith_pure.1 hz]
    exact ho.trans_ne nofun

end RobustTables.Whole.Knit.Hop
