import RobustTables.Proof.PassesJoined.KeepsTurnTools
import RobustTables.Proof.Joined.Game.KeepsTurn

/-! # A step of a run keeps what holds of runs, records and chains -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (recordOf entryOf)
open RobustTables.Knitting.Turning (twice twice_self)
set_option linter.unusedSectionVars false
namespace Turning
variable {U : Sets p.Party p.f} {w : Hid J C} {key : Key} {c : Links J C} {s : Low J C} {K K' : Records J} {T : J.R.Track} {S : Seats J C} {L : Trail J}
  {j : p.Party} {b : Name}

/-- The state after a step with no pass. -/
abbrev onto (s : Low J C) (T : J.R.Track) (S : Seats J C) (L : Trail J) : Low J C := (((s.1.1.1, T, s.1.1.2.2), S), L)
variable (U w) in
/-- What a record says of the run of `j` on `b`. -/
def Says (s : J.Inside C) (j : p.Party) (b : Name) (r : J.Record) : Prop :=
  ∃ G ∈ groundOf s b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = entryOf U w G b j r.now ()
/-- A step that changes one run, its record, the seats and the record of calls. -/
theorem runs_run (k : Runs U w key c s K) (hk : T.known = s.1.1.2.1.known) (ho : T.offers = s.1.1.2.1.offers) {y} (l : Lasts y s.1.2 S) (t : Trod s.2 L) (h : Held c L)
    (away : ∀ i n, ¬ (i = j ∧ n = b) → T.runs i n = s.1.1.2.1.runs i n ∧ K' i n = K i n)
    (lead : ∀ v ph, T.runs j b = some (v, ph) → ∃ x, Leads L (b, x) v.name v.last v.said)
    (seat : ∀ v, T.runs j b = some (v, .committed) → ∃ G ∈ groundOf s.1 b, ∃ x, S.1.seat v.last j = some x ∧ x.m = entryOf U w G b j v ∧ x.frame = ⟨X.crew b, univ, v.name⟩)
    (old : ∀ v ph, s.1.1.2.1.runs j b = some (v, ph) → ph ≠ .talking → ∃ ph', T.runs j b = some (v, ph') ∧ ph' ≠ .talking)
    (new : ∀ κ i, y = some (κ, i) → i = j ∧ ∃ v ph, T.runs j b = some (v, ph) ∧ ph ≠ .talking ∧ v.last = κ)
    (record : ∀ r, K' j b = some r → j ∈ X.crew b ∧ s.1.1.1.1.names none ≠ none ∧ (∃ v ph, T.runs j b = some (v, ph) ∧ (ph ≠ .over → v = r.now)) ∧
      Says U w s.1 j b r) : Runs U w key c (onto s T S L) K' := by
  have g (n) : groundOf (onto s T S L).1 n = groundOf s.1 n := by simp only [groundOf, hk, ho]
  refine ⟨k.run, k.slots, fun n e => ?_, h, fun i n v ph e => ?_, fun i n v e => ?_, fun κ i e => ?_, fun i n r e => ?_⟩
  · dsimp only at e ⊢
    rw [ho] at e; rw [hk]; exact k.offers n e
  · by_cases d : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := d
      exact lead v ph e
    · obtain ⟨x, q⟩ := k.leads i n v ph ((away i n d).1.symm.trans e)
      exact ⟨x, q.mono t⟩
  · rw [g]
    by_cases d : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := d
      exact seat v e
    · obtain ⟨G, c₁, x, c₂, c₃, c₄⟩ := k.seats i n v ((away i n d).1.symm.trans e)
      obtain ⟨x', d₁, d₂, d₃⟩ := l.1 _ _ _ c₂
      exact ⟨G, c₁, x', d₁, d₂.trans c₃, d₃.trans c₄⟩
  · rcases l.2 κ i e with q | q
    · obtain ⟨n, v, ph, c₁, c₂, c₃⟩ := k.seated κ i q
      by_cases d : i = j ∧ n = b
      · obtain ⟨rfl, rfl⟩ := d
        obtain ⟨ph', d₁, d₂⟩ := old v ph c₁ c₂
        exact ⟨n, v, ph', d₁, d₂, c₃⟩
      · exact ⟨n, v, ph, (away i n d).1.trans c₁, c₂, c₃⟩
    · obtain ⟨rfl, v, ph, d⟩ := new κ i q
      exact ⟨b, v, ph, d⟩
  · rw [g]
    by_cases d : i = j ∧ n = b
    · obtain ⟨rfl, rfl⟩ := d
      exact record r e
    · have := k.records i n r ((away i n d).2.symm.trans e)
      rwa [← (away i n d).1] at this
/-- The run ends on the view `v`, and the record stays. -/
theorem runs_over (k : Runs U w key c s K) (l : Lasts none s.1.2 S) (t : Trod s.2 L) (h : Held c L) {v : J.R.Sight} (lead : ∃ x, Leads L (b, x) v.name v.last v.said)
    (old : ∀ v' ph, s.1.1.2.1.runs j b = some (v', ph) → ph ≠ .talking → v' = v) : Runs U w key c (onto s (s.1.1.2.1.put j b v .over) S L) K :=
  runs_run (j := j) (b := b) k rfl rfl l t h (fun i n d => ⟨(twice ..).trans (if_neg d), rfl⟩)
    (fun _ _ e => by cases (twice_self ..).symm.trans e; exact lead) (fun _ e => nomatch (twice_self ..).symm.trans e)
    (fun v' ph e d => ⟨.over, by rw [old v' ph e d]; exact twice_self .., nofun⟩) nofun fun r e =>
    let ⟨c₁, c₂, _, c₄⟩ := k.records j b r e; ⟨c₁, c₂, ⟨v, .over, twice_self .., fun d => (d rfl).elim⟩, c₄⟩
theorem runs_seats (k : Runs U w key c s K) (l : Lasts none s.1.2 S) (t : Trod s.2 L) (h : Held c L) : Runs U w key c (onto s s.1.1.2.1 S L) K :=
  ⟨k.run, k.slots, k.offers, h, fun i n v ph e => let ⟨x, q⟩ := k.leads i n v ph e; ⟨x, q.mono t⟩,
    fun i n v e => let ⟨G, c₁, _, c₂, c₃, c₄⟩ := k.seats i n v e; let ⟨x', d₁, d₂, d₃⟩ := l.1 _ _ _ c₂; ⟨G, c₁, x', d₁, d₂.trans c₃, d₃.trans c₄⟩,
    fun κ i e => k.seated κ i ((l.2 κ i e).resolve_right nofun), k.records⟩
variable (U w c) in
/-- The outcomes of a step. -/
abbrev Takes (s : Low J C) (x : J.R.Turn C) (r : (x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J C × Trail J) : Prop :=
  r ∈ (lawWith (tooling w c) (Course.running U s.1.1.1.1 (blanked (opened s.1.1.1)) s.1.1.2.1 x) (s.1.2, s.2)).support
variable (U w key c) in
/-- What a step on one run leaves. -/
def Left (s : Low J C) (K : Records J) (T : J.R.Track) (r : Seats J C × Trail J) : Prop :=
  Runs U w key c (onto s T r.1 r.2) K ∧ Trod s.2 r.2 ∧ T.known = s.1.1.2.1.known ∧ T.offers = s.1.1.2.1.offers
theorem left_same (k : Runs U w key c s K) : Left U w key c s K s.1.1.2.1 (s.1.2, s.2) := ⟨k, fun _ _ => id, rfl, rfl⟩

theorem runs_start (k : Runs U w key c s K) (first : s.1.1.1.1.stage j b = .ready → s.1.1.1.1.names none ≠ none) (y : Bytes) {r} (hr : Takes U w c s (.start j b y) r) :
    Left U w key c s (recordOf c K (.start j b y) r.1.1) r.1.2.1 r.2 ∧ (r.1.1 ≠ none → s.1.1.2.1.offers b ≠ none) := by
  simp only [Takes, Course.running] at hr
  rcases onBatch_cases s.1 j b with no | ⟨G, ground, ready, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨left_same k, fun e => (e rfl).elim⟩
  rw [yes] at hr
  split_ifs at hr with d
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨left_same k, fun e => (e rfl).elim⟩
  rw [extra_seq, send_seq] at hr
  rw [mem_lawWith_pure.1 hr]
  obtain ⟨_, o, -, ho, -⟩ := mem_ground.1 ground
  refine ⟨⟨runs_run (j := j) (b := b) k rfl rfl (.refl none _) (trod_grows (c := c) (.inl (.name (b, y)))) (trod_held k.trail (.inl (.name (b, y))))
    (fun i n d => ⟨(twice ..).trans (if_neg d), (twice ..).trans (if_neg d)⟩) (fun _ _ e => ?_)
    (fun _ e => nomatch (twice_self ..).symm.trans e) (fun _ _ e => nomatch d.1.symm.trans e) nofun fun r e => ?_, trod_grows (c := c) (.inl (.name (b, y))), rfl, rfl⟩, fun _ => ho.trans_ne nofun⟩
  · cases (twice_self ..).symm.trans e
    exact ⟨y, .base (trod_self k.trail _)⟩
  obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
  refine ⟨(mem_sdiff.1 (k.run.crew j b (.inr ready))).1, first ready, ⟨_, .talking, twice_self .., fun _ => rfl⟩, G, ground, fun z hz => ?_, nofun⟩
  rw [List.mem_singleton.1 hz]

theorem runs_reply (k : Runs U w key c s K) (y : J.R.Reply) {r} (hr : Takes U w c s (.reply j b y) r) : Left U w key c s (recordOf c K (.reply j b y) r.1.1) r.1.2.1 r.2 := by
  simp only [Takes, Course.running] at hr
  rcases onBatch_cases s.1 j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact left_same k
  rw [yes] at hr
  rcases run : s.1.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.talking =>
    by_cases d : v.Takes b y
    swap
    · rw [if_neg d] at hr; rw [mem_lawWith_pure.1 hr]; exact left_same k
    rw [if_pos d, extra_seq] at hr
    have t : Trod s.2 (trod c (.inl (.step (v.said.length + 1) v.last y)) s.2) := trod_grows _
    have h := trod_held k.trail (.inl (.step (v.said.length + 1) v.last y))
    have lead : ∃ x, Leads (trod c (.inl (.step (v.said.length + 1) v.last y)) s.2) (b, x) v.name (c (.inl (.step (v.said.length + 1) v.last y))).1
        (v.said ++ [(y, (c (.inl (.step (v.said.length + 1) v.last y))).2)]) :=
      let ⟨x, q⟩ := k.leads j b v _ run; ⟨x, .step (q.mono t) (trod_self k.trail _)⟩
    generalize trod c (.inl (.step (v.said.length + 1) v.last y)) s.2 = L at hr t h lead
    have talk (v' ph) (e : s.1.1.2.1.runs j b = some (v', ph)) (n : ph ≠ .talking) : False := by cases run.symm.trans e; exact n rfl
    generalize hv : ({ v with
      last := (c (.inl (.step (v.said.length + 1) v.last y))).1
      said := v.said ++ [(y, (c (.inl (.step (v.said.length + 1) v.last y))).2)] } : J.R.Sight) = v' at hr
    have lead : ∃ x, Leads L (b, x) v'.name v'.last v'.said := by subst hv; exact lead
    have next {S : Seats J C} {q} (l : Lasts q s.1.2 S) (z : J.R.Msg ⊕ J.R.Dg) (ph : Course.Phase) (msg : ∀ m, z = .inl m → m = Wording.real w.1 (v'.sending C U.1 G b j))
        (seat : ph = .committed → ∃ x, S.1.seat v'.last j = some x ∧ x.m = entryOf U w G b j v' ∧ x.frame = ⟨X.crew b, univ, v'.name⟩)
        (new : ∀ κ i, q = some (κ, i) → i = j ∧ ph ≠ .talking ∧ v'.last = κ) :
        Runs U w key c (onto s (s.1.1.2.1.put j b v' ph) S L) (recordOf c K (.reply j b y) (some z)) := by
      have seat' (x) (e : (s.1.1.2.1.put j b v' ph).runs j b = some (x, .committed)) :
          ∃ G ∈ groundOf s.1 b, ∃ x', S.1.seat x.last j = some x' ∧ x'.m = entryOf U w G b j x ∧ x'.frame = ⟨X.crew b, univ, x.name⟩ := by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((twice_self ..).symm.trans e))
        exact ⟨G, ground, seat rfl⟩
      have lead' (x ph') (e : (s.1.1.2.1.put j b v' ph).runs j b = some (x, ph')) : ∃ n, Leads L (b, n) x.name x.last x.said := by
        cases (twice_self ..).symm.trans e; exact lead
      have new' (κ i) (e : q = some (κ, i)) : i = j ∧ ∃ x ph', (s.1.1.2.1.put j b v' ph).runs j b = some (x, ph') ∧ ph' ≠ .talking ∧ x.last = κ :=
        ⟨(new κ i e).1, v', ph, twice_self .., (new κ i e).2⟩
      simp only [recordOf]
      rcases old : K j b with _ | o
      · exact runs_run (j := j) (b := b) k rfl rfl l t h (fun i n d => ⟨(twice ..).trans (if_neg d), rfl⟩) lead' seat' (fun _ _ e n => (talk _ _ e n).elim) new'
          fun r e => nomatch old.symm.trans e
      obtain ⟨c₁, c₂, ⟨v₀, ph₀, c₃, c₄⟩, G', ground', said, -⟩ := k.records j b o old
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
      obtain rfl : G = G' := ground_eq ground ground'
      have now := c₄ nofun
      refine runs_run (j := j) (b := b) k rfl rfl l t h (fun i n d => ⟨(twice ..).trans (if_neg d), (twice ..).trans (if_neg d)⟩) lead' seat'
        (fun _ _ e n => (talk _ _ e n).elim) new' fun r e => ?_
      obtain rfl := Option.some.inj ((twice_self ..).symm.trans e)
      rw [← now, hv]
      refine ⟨c₁, c₂, ⟨v', ph, twice_self .., fun _ => rfl⟩, G, ground, fun x hx => (List.mem_append.1 hx).elim (said x) fun hx => ?_, nofun⟩
      rcases z with m | d
      · rw [List.mem_singleton.1 hx]; exact msg m rfl
      · cases hx
    have ended : Runs U w key c (onto s (s.1.1.2.1.put j b v' .over) s.1.2 L) K := runs_over k (.refl _ _) t h lead fun _ _ e n => (talk _ _ e n).elim
    split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact ⟨ended, t, rfl, rfl⟩
    · rw [send_seq] at hr
      rw [mem_lawWith_pure.1 hr]
      exact ⟨next (.refl none _) _ _ (fun m e => (Sum.inl.inj e).symm) nofun nofun, t, rfl, rfl⟩
    · obtain ⟨z, hh, hr⟩ := mem_lawWith_seq.1 hr
      rw [law_act] at hh
      obtain ⟨⟨o, S⟩, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh
      rw [mem_lawWith_pure.1 hr]
      rcases mem_commit hq with ⟨rfl, rfl⟩ | ⟨n, l, seat⟩
      · simp only [if_true]; exact ⟨ended, t, rfl, rfl⟩
      · obtain ⟨o, rfl⟩ := Option.ne_none_iff_exists'.1 n
        exact ⟨next l (.inr o) _ nofun (fun _ => by subst hv; exact seat) (by rintro _ _ ⟨⟩; exact ⟨rfl, nofun, by rw [← hv]⟩), t, rfl, rfl⟩
  all_goals rw [mem_lawWith_pure.1 hr]; exact left_same k

theorem runs_root (k : Runs U w key c s K) (ρ : J.R.Dg) {r} (hr : Takes U w c s (.root j b ρ) r) : Left U w key c s (recordOf c K (.root j b ρ) r.1.1) r.1.2.1 r.2 := by
  simp only [Takes, Course.running] at hr
  rcases onBatch_cases s.1 j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact left_same k
  rw [yes] at hr
  rcases run : s.1.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.committed =>
    obtain ⟨z, hh, rfl⟩ := mem_lawWith_map.1 hr
    rw [law_act] at hh
    obtain ⟨⟨e, S⟩, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh
    obtain ⟨l, shown⟩ := mem_root hq
    have k' := runs_seats k l (fun _ _ => id) k.trail
    refine ⟨?_, fun _ _ => id, rfl, rfl⟩
    rcases e with _ | e
    · exact k'
    simp only [recordOf]
    rcases old : K j b with _ | t
    · exact k'
    obtain ⟨c₁, c₂, ⟨v₀, ph₀, c₃, c₄⟩, G', ground', said, -⟩ := k.records j b t old
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans c₃))
    refine runs_run (j := j) (b := b) k rfl rfl l (fun _ _ => id) k.trail (fun i n d => ⟨rfl, (twice ..).trans (if_neg d)⟩) (k.leads j b) (k'.seats j b)
      (fun _ ph e n => ⟨ph, e, n⟩) nofun fun r h => ?_
    obtain rfl := Option.some.inj ((twice_self ..).symm.trans h)
    refine ⟨c₁, c₂, ⟨v, _, run, c₄⟩, G', ground', said, fun z hz => ?_⟩
    obtain ⟨G'', ground'', x, d₁, d₂, -⟩ := k.seats j b v run
    obtain ⟨x', d₃, d₄⟩ := shown e rfl
    obtain rfl : G' = G'' := ground_eq ground' ground''
    obtain rfl : x = x' := Option.some.inj (d₁.symm.trans d₃)
    rw [← Option.some.inj (Option.mem_def.1 hz), d₄, d₂, c₄ nofun]
  all_goals rw [mem_lawWith_pure.1 hr]; exact left_same k

theorem runs_list (k : Runs U w key c s K) (E) {r} (hr : Takes U w c s (.list j b E) r) : Left U w key c s K r.1.2.1 r.2 := by
  simp only [Takes, Course.running] at hr
  rcases onBatch_cases s.1 j b with no | ⟨G, ground, -, yes⟩
  · rw [no] at hr; rw [mem_lawWith_pure.1 hr]; exact left_same k
  rw [yes] at hr
  rcases run : s.1.1.2.1.runs j b with _ | ⟨v, _ | _ | _⟩ <;> simp only [run] at hr
  case some.committed =>
    obtain ⟨z, hh, rfl⟩ := mem_lawWith_map.1 hr
    rw [law_act] at hh
    obtain ⟨⟨e, S⟩, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh
    have l := mem_list hq
    dsimp only
    split_ifs
    exacts [⟨runs_seats k l (fun _ _ => id) k.trail, fun _ _ => id, rfl, rfl⟩,
      ⟨runs_over k l (fun _ _ => id) k.trail (k.leads j b v _ run) fun _ _ e _ => by cases run.symm.trans e; rfl, fun _ _ => id, rfl, rfl⟩]
  all_goals rw [mem_lawWith_pure.1 hr]; exact left_same k
end Turning

end RobustTables.Passes.Onward
