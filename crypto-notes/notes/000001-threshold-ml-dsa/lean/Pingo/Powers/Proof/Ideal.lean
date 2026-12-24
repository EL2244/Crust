import Pingo.Powers.Proof.Truths
import Pingo.Powers.Proof.IdealHost
/-! From the game with the simulator's rules to the ideal world. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {ω : G.Table} {s : Mid G} {t : Both G} {i : G.Party} {ν : G.Nonce}

/-- The state of a run in the middle game and at the functionality. -/
def RunRel : G.Run → G.Run → Prop
  | .live L j v, b => b = .live L j ⟨v.pid, []⟩
  | .stopped, b => b = .stopped ∨ ∃ L j v, b = .live L j v
  | a, b => b = a

/-- The state of the ideal world behind a state of the game with the simulator's rules. -/
structure Rel (ω : G.Table) (s : Mid G) (t : Both G) : Prop where
  tab : t.2.2 = s.tab
  known : t.1.known = s.known
  known' : t.2.1.known = s.known.map (·.secrets)
  hid : t.2.1.hid = ω.secrets
  own : ∀ pid r p, t.1.own (.mask pid r p) = ω (.mask pid r p)
  log : t.1.log = s.log
  live : ∀ i ν L j v, t.1.runs i ν = .live L j v ↔ s.runs i ν = .live L j v
  runs : ∀ i ν, RunRel (s.runs i ν) (t.2.1.runs i ν)
  pool : ∀ i ν h, s.hist i ν = some h → ∃ P, t.2.1.pools h.v.pid = some P ∧ i ∈ P.started
  named : ∀ pid P, t.2.1.pools pid = some P → (∃ i ν h, s.hist i ν = some h ∧ h.v.pid = pid ∧ h.L = P.lay) ∧
    P.named = (s.shown pid).map fun z => named z.L z.v (mix ω s.table)

theorem RunRel.eq {a b c : G.Run} (h : RunRel a b) (hc : c = .unused ∨ c = .drawn ∨ ∃ p o, c = .passed p o) : b = c ↔ a = c := by
  cases a <;> simp only [RunRel] at h
  case stopped => rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rcases hc with rfl | rfl | ⟨_, _, rfl⟩ <;> simp
  case live => subst h; rcases hc with rfl | rfl | ⟨_, _, rfl⟩ <;> simp
  all_goals rw [h]

theorem RunRel.output {a b : G.Run} (h : RunRel a b) : b.output = a.output := by
  cases a <;> simp only [RunRel] at h
  case stopped => rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl
  all_goals subst h; rfl

theorem Rel.table (hr : Rel ω s t) : t.1.table = s.table := by simp only [Sim.table, Mid.table, hr.known]
theorem Rel.fixed (hr : Rel ω s t) : t.2.1.known.isSome = s.known.isSome := by simp [hr.known']
theorem Rel.secrets (hr : Rel ω s t) (hk : s.known.isSome) : t.2.1.secrets = mix ω.secrets s.table.secrets := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  simp only [Func.secrets, hr.known', hr.hid, e, Mid.table, Option.map_some, Option.getD_some]
theorem Rel.passed (hr : Rel ω s t) (pid : G.Dg) : t.2.1.runs.Passed pid ↔ s.runs.Passed pid :=
  exists₃_congr fun i ν _ => (hr.runs i ν).eq (.inr (.inr ⟨_, _, rfl⟩))

/-- The named values read masks alone. -/
theorem named_congr (L : G.Lay) (v : G.View) {a b : G.Table} (h : ∀ r p, a (.mask v.pid r p) = b (.mask v.pid r p)) :
    named L v a = named L v b := by
  funext l c u
  simp only [named]
  split_ifs
  · simp only [powers, mu, points, inputs, h]
  · rfl
theorem Rel.named_own (hr : Rel ω s t) (L : G.Lay) (v : G.View) : Setting.named L v (mix t.1.own s.table) =
    Setting.named L v (mix ω s.table) := named_congr L v fun r p => funext fun A => by simp only [mix, hr.own]

theorem runs_set {a b : G.Runs} (h : ∀ i ν, RunRel (a i ν) (b i ν)) {x y : G.Run} (k : RunRel x y) (i' ν') :
    RunRel (a.set i ν x i' ν') (b.set i ν y i' ν') := by
  simp only [Runs.set]; split_ifs; exact k; exact h _ _
theorem runs_set_left {a b : G.Runs} (h : ∀ i ν, RunRel (a i ν) (b i ν)) {x : G.Run} (k : RunRel x (b i ν)) (i' ν') :
    RunRel (a.set i ν x i' ν') (b i' ν') := by
  simp only [Runs.set]; split_ifs with e
  · rw [e.1, e.2]; exact k
  · exact h _ _
theorem live_set {a b : G.Runs} (h : ∀ i ν L j v, b i ν = .live L j v ↔ a i ν = .live L j v) {x y : G.Run}
    (k : ∀ L j v, y = .live L j v ↔ x = .live L j v) (i' ν' L j v) :
    b.set i ν y i' ν' = .live L j v ↔ a.set i ν x i' ν' = .live L j v := by
  simp only [Runs.set]; split_ifs; exact k _ _ _; exact h _ _ _ _ _
theorem live_set_left {a b : G.Runs} (h : ∀ i ν L j v, b i ν = .live L j v ↔ a i ν = .live L j v) {x : G.Run}
    (k : ∀ L j v, x ≠ .live L j v) (k' : ∀ L j v, a i ν ≠ .live L j v) (i' ν' L j v) :
    b i' ν' = .live L j v ↔ a.set i ν x i' ν' = .live L j v := by
  simp only [Runs.set]; split_ifs with e
  · rw [e.1, e.2, h]; exact iff_of_false (k' _ _ _) (k _ _ _)
  · exact h _ _ _ _ _

theorem send_eq (k : G.Table) (l : G.Log) (L : G.Lay) (j : Fin G.T) (v : G.View) :
    (simRules ω).send k l L j v = l.send k L j v := by
  unfold Rules.send Log.send
  split_ifs with a b
  · simp only [simRules, PMF.map_comp]; congr 1; funext u; simp only [comp, Log.round, if_pos b]
  · congr 1; funext u; simp only [Log.round, if_neg b]
  · rfl

theorem Rel.at (hr : Rel ω s t) (T : Tb G) : Rel ω (s.at T) (t.1, t.2.1, T) :=
  ⟨rfl, hr.known, hr.known', hr.hid, hr.own, hr.log, hr.live, hr.runs, hr.pool, hr.named⟩

/-- A run sends after a reply. -/
theorem Rel.reply (hr : Rel ω s t) {h : Entry G} {v : G.View} (hl : s.runs i ν = .live h.L h.j v)
    (hh : s.hist i ν = some ⟨h.x, h.L, h.j, v⟩) (e : h.v.pid = v.pid) (l : G.Log) :
    Rel ω (s.after i ν h l) ({ t.1 with runs := t.1.runs.set i ν (.live h.L h.j h.v), log := l }, t.2.1, t.2.2) := by
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, rfl, live_set hr.live fun _ _ _ => Iff.rfl, runs_set_left hr.runs ?_,
    fun i' ν' h' hh' => ?_, fun pid P hp => ?_⟩
  · have := hr.runs i ν
    rwa [hl, RunRel, ← e] at this
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh')
      rw [e]; exact hr.pool _ _ _ hh
    · exact hr.pool _ _ _ (by rwa [hist_ne _ _ k] at hh')
  · obtain ⟨⟨i', ν', h', b, c, d⟩, f⟩ := hr.named pid P hp
    refine ⟨?_, f⟩
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj (hh.symm.trans b)
      exact ⟨_, _, h, hist_self s l, e.trans c, d⟩
    · exact ⟨i', ν', h', by rwa [hist_ne _ _ k], c, d⟩

/-- A run sends its first message. -/
theorem Rel.start (hr : Rel ω s t) (hs : Inv s) {x : G.Name} {L : G.Lay} {j : Fin G.T} {pid : G.Dg}
    (rd : Ready s i ν ⟨x, L, j, ⟨pid, []⟩⟩) (l : G.Log) :
    Rel ω (s.after i ν ⟨x, L, j, ⟨pid, []⟩⟩ l) ({ t.1 with runs := t.1.runs.set i ν (.live L j ⟨pid, []⟩), log := l },
      begun t.2.1 i ν L j pid, t.2.2) := by
  have no : s.hist i ν = none := by
    rcases rd.next with ⟨-, k, -⟩ | ⟨r, k, -⟩
    · exact k
    · cases k
  have up : (begun t.2.1 i ν L j pid).pools pid =
      some { poolOf t.2.1 L pid with started := insert i (poolOf t.2.1 L pid).started } := by simp only [begun, update_self]
  have upn : ∀ p, p ≠ pid → (begun t.2.1 i ν L j pid).pools p = t.2.1.pools p := fun p e => update_of_ne e ..
  have sh : s.shown pid = none := Option.not_isSome_iff_eq_none.1 fun k => rd.not_passed hs ((hs.shown _).1 k)
  have pl : (poolOf t.2.1 L pid).lay = L ∧ (poolOf t.2.1 L pid).named = none := by
    unfold poolOf
    cases e : t.2.1.pools pid with
    | none => exact ⟨rfl, rfl⟩
    | some P =>
      obtain ⟨⟨i', ν', h', b, c', d⟩, f⟩ := hr.named _ _ e
      exact ⟨d ▸ ((hs.entry _ _ _ b).2.2.2.1.same_pid hs.clean rd.chain c').2, by rw [Option.getD_some, f, sh]; rfl⟩
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, rfl, live_set hr.live fun _ _ _ => Iff.rfl, runs_set hr.runs rfl,
    fun i' ν' h' hh' => ?_, fun pid' P' hp => ?_⟩
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh')
      exact ⟨_, up, mem_insert_self _ _⟩
    · rw [hist_ne _ _ k] at hh'
      obtain ⟨P', b, c⟩ := hr.pool _ _ _ hh'
      by_cases e : h'.v.pid = pid
      · rw [e] at b ⊢
        exact ⟨_, up, mem_insert_of_mem (by rwa [poolOf, b])⟩
      · exact ⟨P', (upn _ e).trans b, c⟩
  · by_cases e : pid' = pid
    · subst e
      obtain rfl := Option.some.inj (up.symm.trans hp)
      exact ⟨⟨i, ν, _, hist_self s l, rfl, pl.1.symm⟩, pl.2.trans (by rw [show (s.after i ν _ l).shown pid' = none from sh]; rfl)⟩
    · obtain ⟨⟨i', ν', h', b, c, d⟩, f⟩ := hr.named pid' P' ((upn _ e).symm.trans hp)
      refine ⟨⟨i', ν', h', ?_, c, d⟩, f⟩
      rwa [hist_ne _ _ (by rintro ⟨rfl, rfl⟩; rw [no] at b; cases b)]

theorem Rel.fail (hr : Rel ω s t) {L j v} (hl : s.runs i ν = .live L j v) :
    Rel ω (s.stop i ν) ({ t.1 with runs := t.1.runs.set i ν .stopped }, judge t.2.1 i ν none, t.2.2) := by
  have a := hr.runs i ν
  rw [hl, RunRel] at a
  have : judge t.2.1 i ν none = { t.2.1 with runs := t.2.1.runs.set i ν .stopped } := by
    simp only [judge, a]
    cases t.2.1.pools v.pid <;> rfl
  rw [this]
  exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, hr.log, live_set hr.live fun _ _ _ => Iff.rfl, runs_set hr.runs (.inl rfl),
    hr.pool, hr.named⟩

theorem Rel.pass (hr : Rel ω s t) (hs : Inv s) (hd : Shows s fun L v => namedPts L v (mix ω s.table)) {L j v}
    (hl : s.runs i ν = .live L j v) (lt : ¬ v.len < 31) {y : G.F} (hp : s.log.Passes s.table L j v y) :
    Rel ω (s.pass i ν L j v (namedPts L v (mix ω s.table))) ({ t.1 with runs := t.1.runs.set i ν .stopped },
      judge t.2.1 i ν (some (Setting.named L v (mix t.1.own s.table))), t.2.2) := by
  obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
  have c := (hs.entry _ _ _ hx).2.2.2.1
  have e : v.len = 31 := le_antisymm c.len_le (not_lt.1 lt)
  obtain ⟨-, st, -, only⟩ := hs.complete hx e hp.1
  obtain ⟨P, hP, -⟩ := hr.pool _ _ _ hx
  obtain ⟨⟨i', ν', h', n2, n3, n4⟩, n5⟩ := hr.named _ _ hP
  have eL : P.lay = L := n4.symm.trans (only _ _ _ n2 n3).2.1
  have al : ∀ l, Honest P.lay l → P.lay.S l ∈ P.started := fun l hl' => by
    rw [eL] at hl' ⊢
    obtain ⟨ν1, h1, a, a'⟩ := st l hl'
    obtain ⟨P', k, k'⟩ := hr.pool _ _ _ a
    have := (hs.entry _ _ _ a).2.2.2.1.name
    rw [a', c.name] at this
    rw [← Option.some.inj this, hP] at k
    cases k; exact k'
  have z : (s.shown v.pid).getD ⟨L, v, namedPts L v (mix ω s.table)⟩ = ⟨L, v, namedPts L v (mix ω s.table)⟩ := by
    obtain ⟨b', eb⟩ := hs.first_pass hx e hp.1 (namedPts L v (mix ω s.table))
    cases k : s.shown v.pid with
    | none => rfl
    | some z =>
      rw [k, Option.getD_some] at eb
      have := hd _ _ k
      rw [eb] at this ⊢
      exact congrArg _ this
  have nm : P.named.getD (Setting.named L v (mix ω s.table)) = Setting.named L v (mix ω s.table) := by
    rw [n5]
    cases k : s.shown v.pid with
    | none => rfl
    | some z' => rw [k, Option.getD_some] at z; rw [z]; rfl
  have a := hr.runs i ν
  rw [hl, RunRel] at a
  have hP' : t.2.1.pools v.pid = some P := hP
  have : judge t.2.1 i ν (some (Setting.named L v (mix t.1.own s.table))) = { t.2.1 with
      runs := t.2.1.runs.set i ν (.passed v.pid (namedPts L v (mix ω s.table) j))
      pools := update t.2.1.pools v.pid (some { P with named := some (Setting.named L v (mix ω s.table)) }) } := by
    simp only [judge, a, hP', if_pos al]
    rw [hr.named_own, nm, hr.secrets (hs.entry _ _ _ hx).2.1, eL]
    rfl
  rw [this]
  have up : update t.2.1.pools v.pid (some { P with named := some (Setting.named L v (mix ω s.table)) }) v.pid =
      some { P with named := some (Setting.named L v (mix ω s.table)) } := update_self ..
  have upn : ∀ p, p ≠ v.pid →
      update t.2.1.pools v.pid (some { P with named := some (Setting.named L v (mix ω s.table)) }) p = t.2.1.pools p :=
    fun p e => update_of_ne e ..
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, hr.log, live_set hr.live fun _ _ _ => by simp,
    runs_set hr.runs (by rw [z]; rfl), fun i1 ν1 h1 hh => ?_, fun pid P' hp' => ?_⟩
  · obtain ⟨P', k1, k2⟩ := hr.pool _ _ _ hh
    by_cases e : h1.v.pid = v.pid
    · rw [e] at k1 ⊢
      obtain rfl := Option.some.inj (hP'.symm.trans k1)
      exact ⟨_, up, k2⟩
    · exact ⟨P', (upn _ e).trans k1, k2⟩
  · by_cases e : pid = v.pid
    · subst e
      obtain rfl := Option.some.inj (up.symm.trans hp')
      exact ⟨⟨i', ν', h', n2, n3, n4⟩, by simp only [Mid.pass, update_self, z]; rfl⟩
    · obtain ⟨a, b⟩ := hr.named pid P' ((upn _ e).symm.trans hp')
      exact ⟨a, by simp only [Mid.pass, update_of_ne e]; exact b⟩

/-- The second middle game and the ideal world take each step together. -/
theorem rel_step (hr : Rel ω s t) (hs : Inv s) (hd : Shows s fun L v => namedPts L v (mix ω s.table)) (c : G.Call)
    (u : Call.Ans G c → Mid G → ℝ≥0∞) (u' : Call.Ans G c → Both G → ℝ≥0∞)
    (hz : ∀ a s' t', (a, s') ∈ (gen (simRules ω) c s).support → Inv s' → Rel ω s' t' → u a s' ≤ u' a t') :
    mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host c t) fun r => u' r.1 r.2 := by
  have key : ∀ a s' t', (a, s') ∈ (gen (simRules ω) c s).support → Rel ω s' t' → ind (Inv s') * u a s' ≤ u' a t' :=
    fun a s' t' m k => by
      by_cases i : Inv s'
      · rw [ind_pos i, one_mul]; exact hz a s' t' m i k
      · rw [ind_neg i, zero_mul]; exact zero_le
  have pure : ∀ {a s' t'}, gen (simRules ω) c s = .pure (a, s') → host c t = .pure (a, t') → Rel ω s' t' →
      mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host c t) fun r => u' r.1 r.2 :=
    fun {a _ _} e e' k => by
      have := key a _ _ (by rw [e]; simp) k
      rwa [e, e', mean_pure, mean_pure]
  have maps : ∀ {β : Type} (p : PMF β) f f', gen (simRules ω) c s = p.map f → host c t = p.map f' →
      (∀ b, (f' b).1 = (f b).1 ∧ Rel ω (f b).2 (f' b).2) →
      mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host c t) fun r => u' r.1 r.2 :=
    fun p f f' e e' k => by
      have := fun b (hb : b ∈ p.support) => key (f b).1 (f b).2 _ (by rw [e]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩) (k b).2
      rw [e, e', mean_map, mean_map]
      exact mean_mono _ fun b hb => by rw [(k b).1]; exact this b hb
  cases c with
  | hash z => exact maps _ _ _ rfl (by rw [host, hr.tab]) fun b => ⟨rfl, hr.at _⟩
  | fix k =>
    refine pure rfl rfl ?_
    cases e : s.known with
    | some k' =>
      exact ⟨hr.tab, by simp [hr.known, e], by simp [hr.known', e], hr.hid, hr.own, hr.log, hr.live, hr.runs, hr.pool, hr.named⟩
    | none =>
      exact ⟨hr.tab, by simp [hr.known, e], by simp [hr.known', e], hr.hid, hr.own, hr.log, hr.live, hr.runs, hr.pool,
        fun pid P hp => by
          obtain ⟨⟨i, ν, h, hh, -⟩, -⟩ := hr.named pid P hp
          have := (hs.entry _ _ _ hh).2.1
          simp [e] at this⟩
  | draw i =>
    by_cases k : i ∉ G.corrupt ∧ s.known.isSome
    · refine maps _ _ _ (if_pos k) (if_pos (by rwa [hr.fixed])) fun ν => ⟨rfl, ?_⟩
      simp only [(hr.runs i ν).eq (.inl rfl)]
      split_ifs with e
      · exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, hr.log,
          live_set_left hr.live (fun _ _ _ k => by cases k) (fun _ _ _ k => by rw [e] at k; cases k), runs_set hr.runs rfl,
          hr.pool, hr.named⟩
      · exact hr
    · exact pure (if_neg k) (if_neg (by rwa [hr.fixed])) hr
  | result i ν => exact pure rfl (by rw [host, (hr.runs i ν).output]) hr
  | pieces A pid =>
    refine pure rfl ?_ hr
    rw [host, hr.passed]
    congr 2
    split_ifs with p
    · obtain ⟨i, ν, o, k⟩ := p
      obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
      rw [hr.secrets (hs.entry _ _ _ hh).2.1]
      rfl
    · rfl
  | plain A x =>
    refine maps _ _ _ rfl (by rw [host, hr.tab]) fun b => ⟨?_, hr.at _⟩
    simp only [hr.fixed]
    split_ifs with p
    · rw [hr.secrets p.1]; rfl
    · rfl
  | start i ν x =>
    by_cases k : s.runs i ν = .drawn
    · have k' := ((hr.runs i ν).eq (.inr (.inl rfl))).2 k
      cases e : opens i ν x with
      | none =>
        refine pure (by simp only [gen, if_pos k, e]; rfl) (by simp only [host, if_pos k', e]; rfl) ?_
        exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.own, hr.log,
          live_set_left hr.live (fun _ _ _ k => by cases k) (fun _ _ _ z => by rw [k] at z; cases z),
          runs_set hr.runs (.inl rfl), hr.pool, hr.named⟩
      | some y =>
        obtain ⟨L, j⟩ := y
        simp only [gen, host, if_pos k, if_pos k', e, mean_bind, mean_map, Mid.sends, hr.tab] at key ⊢
        refine mean_mono _ fun r hm => ?_
        by_cases cl : Clean r.2
        · have rd := ready_start hs k e hm
          erw [send_eq, hr.log, hr.table]
          refine mean_mono _ fun o ho => key _ _ _ ?_ ((hr.at r.2).start (hs.at (ro_extends hm) cl) rd o.2)
          refine (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hm, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
            (PMF.mem_support_map_iff _ _ _).2 ⟨o, by rw [send_eq]; exact ho, rfl⟩, rfl⟩⟩
        · exact (mean_le _ fun o _ => by rw [ind_neg fun i => cl i.clean, zero_mul]).trans zero_le
    · exact pure (if_neg k) (if_neg (by rwa [(hr.runs i ν).eq (.inr (.inl rfl))])) hr
  | reply i ν e =>
    by_cases k : ∃ L j v, s.runs i ν = .live L j v
    · obtain ⟨L, j, v, k⟩ := k
      obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ k
      have k' := (hr.live _ _ _ _ _).2 k
      by_cases lt : v.len < 31
      · simp only [gen, host, k, k', hx, if_pos lt, mean_bind, hr.tab] at key ⊢
        refine mean_mono _ fun r hm => ?_
        have mem := fun a s' t' ho => key a s' t' ((PMF.mem_support_bind_iff _ _ _).2 ⟨r, hm, ho⟩)
        cases e' : r.1 with
        | none =>
          simp only [e', mean_pure] at mem ⊢
          refine mem _ _ _ (by simp) ⟨rfl, hr.known, hr.known', hr.hid, hr.own, hr.log, live_set hr.live fun _ _ _ => Iff.rfl,
            runs_set_left hr.runs ?_, hr.pool, hr.named⟩
          have := hr.runs i ν
          rw [k] at this
          exact .inr ⟨_, _, _, this⟩
        | some v' =>
          have ep : v'.pid = v.pid := by
            rcases mem_advance hm with ⟨-, rfl⟩ | ⟨m, a, -, -, z⟩
            · cases e'
            · rw [e'] at z; cases z; rfl
          simp only [e', Mid.sends, mean_map] at mem ⊢
          erw [send_eq, hr.log, hr.table]
          refine mean_mono _ fun o ho => mem _ _ _ ?_ ((hr.at r.2).reply (h := ⟨x, L, j, v'⟩) k hx ep o.2)
          exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, by rw [send_eq]; exact ho, rfl⟩
      · exact pure (by simp only [gen, k, hx, if_neg lt]; rfl) (by simp only [host, k', if_neg lt]) hr
    · refine pure (a := .stop) ?_ ?_ hr
      · simp only [gen]; split
        · next L j v _ z _ => exact absurd ⟨L, j, v, z⟩ k
        · rfl
      · simp only [host]; split
        · next L j v z => exact absurd ⟨L, j, v, (hr.live _ _ _ _ _).1 z⟩ k
        · rfl
  | verdict i ν y =>
    by_cases k : ∃ L j v, s.runs i ν = .live L j v
    · obtain ⟨L, j, v, k⟩ := k
      have k' := (hr.live _ _ _ _ _).2 k
      by_cases lt : v.len < 31
      · exact pure (by simp only [gen, k, if_pos lt]; rfl) (by simp only [host, k', if_pos lt]) hr
      · by_cases p : s.log.Passes s.table L j v y
        · exact pure (by simp only [gen, k, if_neg lt, if_pos p]; rfl)
            (by simp only [host, k', if_neg lt, hr.log, hr.table, if_pos p]) (hr.pass hs hd k lt p)
        · exact pure (by simp only [gen, k, if_neg lt, if_neg p]; rfl)
            (by simp only [host, k', if_neg lt, hr.log, hr.table, if_neg p]) (hr.fail k)
    · refine pure (a := ()) ?_ ?_ hr
      · simp only [gen]; split
        · next L j v z => exact absurd ⟨L, j, v, z⟩ k
        · rfl
      · simp only [host]; split
        · next L j v z => exact absurd ⟨L, j, v, (hr.live _ _ _ _ _).1 z⟩ k
        · rfl

/-- A table of streams with its masks from a second, independent table has the law of one table. -/
theorem mean_streams_masks (φ : G.Table → ℝ≥0∞) : mean G.streams φ =
    mean G.streams fun own => mean G.streams fun t => φ (redraw (fun ℓ _ => IsMask ℓ) t own) := by
  simp only [streams, mean_map]
  rw [mean_graft IsMask]
  refine mean_congr _ fun w _ => mean_congr _ fun w' _ => congrArg φ (funext fun ℓ => funext fun A => ?_)
  simp only [graft, redraw]
  split_ifs <;> rfl

theorem toIdeal {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α × G.Secrets → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean G.streams (fun t => val (gen (simRules t)) (drop Inv) (fun a => g (a, t.secrets)) A (Mid.first G)) ≤
      mean (beside G.ideal (·.2.1.hid) A) g := by
  rw [ideal_beside, mean_streams_masks]
  refine mean_mono _ fun own _ => mean_mono _ fun t _ => ?_
  rw [show Table.secrets (redraw (fun ℓ _ => IsMask ℓ) t own) = t.secrets from funext fun _ => funext fun _ => if_neg id]
  set ω := redraw (fun ℓ _ => IsMask ℓ) t own
  let Z := {z : Mid G × Both G // Inv z.1 ∧ (Shows z.1 fun L v => namedPts L v (mix ω z.1.table)) ∧ Rel ω z.1 z.2}
  have step : ∀ c (z : Z), Step (gen (simRules ω)) host (drop Inv) free (fun z : Z => .pure z.1.1)
      (fun z => .pure z.1.2) c z 0 fun _ => 0 := by
    rintro c ⟨⟨s, t⟩, hs, hd, hr⟩ u u' - hz
    simp only [mean_pure, add_zero, drop, free] at hz ⊢
    exact rel_step hr hs hd c u u' fun a s' t' m i k => hz a ⟨(s', t'), i, hd.step hs m, k⟩
  have := link_exact (small_drop _) step (fun a => hg (a, t.secrets)) A ⟨(Mid.first G, Both.first own t.secrets), Inv.first, fun _ _ h => (nomatch h),
    rfl, rfl, rfl, funext fun _ => funext fun _ => (if_neg id).symm, fun _ _ _ => funext fun _ => (if_pos trivial).symm, rfl,
    fun _ _ _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
  simpa only [mean_pure, val_free] using this

end Pingo.Powers.Proof
