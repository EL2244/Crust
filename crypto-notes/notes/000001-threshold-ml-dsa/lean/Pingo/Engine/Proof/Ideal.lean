import Pingo.Engine.Proof.Truths
import Pingo.Engine.Proof.IdealEager
/-! From the second middle game to the ideal world. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {ω : Spare G} {s : Mid G} {t : Both G} {i : G.Party} {ν : G.Nonce}

/-- The state of a run in the middle game and at the functionality. -/
def RunRel : G.Run → G.Run → Prop
  | .live L j v, b => b = .live L j ⟨v.pid, []⟩
  | .stopped, b => b = .stopped ∨ ∃ L j v, b = .live L j v
  | a, b => b = a

/-- The state of the ideal world behind a state of the second middle game. -/
structure Rel (ω : Spare G) (s : Mid G) (t : Both G) : Prop where
  tab : t.2.2 = s.tab
  known : t.1.known = s.known
  known' : t.2.1.known = s.known.map (·.bits)
  hid : t.2.1.hid = ω.1
  log : t.1.log = s.log
  live : ∀ i ν L j v, t.1.runs i ν = .live L j v ↔ s.runs i ν = .live L j v
  runs : ∀ i ν, RunRel (s.runs i ν) (t.2.1.runs i ν)
  pool : ∀ i ν h, s.hist i ν = some h → t.1.masked h.v.pid = ω.masked s.table h.L h.v.pid ∧
    ∃ P, t.2.1.pools h.v.pid = some P ∧ i ∈ P.started
  named : ∀ pid P, t.2.1.pools pid = some P → (P.coins = fun a => (G.circ.coin (ω.2 pid a) : ℤ)) ∧
    (∃ i ν h, s.hist i ν = some h ∧ h.v.pid = pid ∧ h.L = P.lay) ∧
    ∀ g, P.digest = some g → ∃ i ν d, s.runs i ν = .passed pid (d, g)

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
theorem Rel.bits (hr : Rel ω s t) (hk : s.known.isSome) (pid : G.Dg) : t.2.1.bits pid = pick (ω.1 pid) (s.table.bits pid) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  simp only [Func.bits, hr.known', hr.hid, e, Mid.table, Option.map_some, Option.getD_some]
theorem Rel.passed (hr : Rel ω s t) (pid : G.Dg) : t.2.1.runs.Passed pid ↔ s.runs.Passed pid :=
  exists₃_congr fun i ν _ => (hr.runs i ν).eq (.inr (.inr ⟨_, _, rfl⟩))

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
theorem keeps_pass {a : G.Runs} {x : G.Run} (k : ∀ p o, a i ν ≠ .passed p o) {pid g} (h : ∃ i ν d, a i ν = .passed pid (d, g)) :
    ∃ i' ν' d, a.set i ν x i' ν' = .passed pid (d, g) := by
  obtain ⟨i', ν', d, e⟩ := h
  exact ⟨i', ν', d, by rwa [set_ne _ _ (by rintro ⟨rfl, rfl⟩; exact k _ _ e)]⟩

theorem masked_ideal {P : G.Pool} {L : G.Lay} {pid : G.Dg} (k : G.Table) (h1 : P.lay = L)
    (h2 : P.coins = fun a => (G.circ.coin (ω.2 pid a) : ℤ)) : P.masked (pick (ω.1 pid) (k.bits pid)) = ω.masked k L pid := by
  obtain ⟨l, c, st, d⟩ := P
  cases h1; cases h2; rfl

theorem send_eq (k : G.Table) (l : G.Log) (L : G.Lay) (j : Fin G.T) (v : G.View) :
    (simRules ω).send k l L j v = l.send k (ω.masked k L v.pid) L j v := by
  unfold Rules.send Log.send
  split_ifs with a b
  · simp only [simRules, PMF.map_comp]; congr 1; funext u; simp only [comp, Log.round, if_pos b]
  · congr 1; funext u; simp only [Log.round, if_neg b]
  · rfl

theorem agrees_cut {l : G.Log} {v : G.View} (a : l.Agrees v) {r : ℕ} (hr : r ≤ v.len) : l.Agrees (cut v r) := fun k h1 h2 => by
  rw [cut_len hr] at h2
  rw [digest_cut (by omega), a k h1 (by omega), cut_seen]
  conv_lhs => rw [← List.take_append_drop r v.seen]
  rw [reply_append _ _ h1 (by rw [List.length_take, seen_length]; omega)]

/-- A view that agrees with the drawn sums shows the masked coins. -/
theorem shown_eq (hR : G.circ.Reads) (hs : Inv s) (hd : Digits s ω) {h : Entry G} (hh : s.hist i ν = some h)
    (e : h.v.len = last h.L) (a : s.log.Agrees h.v) : shownCoins h.v.seen = ω.masked s.table h.L h.v.pid := by
  funext b
  have rd := fun l => hR.2.2.2.1 (G.circ.out l)
  have le : ∀ l, G.circ.round (G.circ.out l) ≤ h.v.len := fun l => (rd l).2.trans (by rw [e, last]; omega)
  by_cases m : b ∈ h.L.atts
  · rw [← number_digit (ω.masked s.table h.L h.v.pid b)]
    refine congrArg number (funext fun l => ?_)
    obtain ⟨r, er⟩ : ∃ r, G.circ.round (G.circ.out l) = r + 1 := ⟨_, (Nat.sub_add_cancel (rd l).1).symm⟩
    have := le l
    have k := a (r + 1) (by omega) (by omega)
    rw [replies, er]
    exact hd.1 _ _ _ hh r (by omega) (by omega) _ k (agrees_cut a (by omega)) l b er m
  · have : ∀ l, replies h.v.seen b (G.circ.out l) = 0 := fun l => by
      rw [replies, ← (hs.entry _ _ _ hh).2.2.2.1.kept _ (rd l).1 (by rw [seen_length]; exact le l)]
      simp [keep, m]
    simp [shownCoins, this, number, Spare.masked, Pool.masked, m]

theorem Rel.at (hr : Rel ω s t) (T : Tb G) : Rel ω (s.at T) (t.1, t.2.1, T) :=
  ⟨rfl, hr.known, hr.known', hr.hid, hr.log, hr.live, hr.runs, hr.pool, hr.named⟩

/-- A run sends after a reply. -/
theorem Rel.reply (hr : Rel ω s t) {h : Entry G} {v : G.View} (hl : s.runs i ν = .live h.L h.j v)
    (hh : s.hist i ν = some ⟨h.x, h.L, h.j, v⟩) (e : h.v.pid = v.pid) (l : G.Log) :
    Rel ω (s.after i ν h l) ({ t.1 with runs := t.1.runs.set i ν (.live h.L h.j h.v), log := l }, t.2.1, t.2.2) := by
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, rfl, live_set hr.live fun _ _ _ => Iff.rfl, runs_set_left hr.runs ?_,
    fun i' ν' h' hh' => ?_, fun pid P hp => ?_⟩
  · have := hr.runs i ν
    rwa [hl, RunRel, ← e] at this
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh')
      rw [e]; exact hr.pool _ _ _ hh
    · exact hr.pool _ _ _ (by rwa [hist_ne _ _ k] at hh')
  · obtain ⟨a, ⟨i', ν', h', b, c, d⟩, f⟩ := hr.named pid P hp
    refine ⟨a, ?_, fun g hg => keeps_pass (fun _ _ k => by rw [hl] at k; cases k) (f g hg)⟩
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj (hh.symm.trans b)
      exact ⟨_, _, h, hist_self s l, e.trans c, d⟩
    · exact ⟨i', ν', h', by rwa [hist_ne _ _ k], c, d⟩

/-- The pool at a start has the layout of the run and the coins of `ω`. -/
theorem Rel.poolOf (hr : Rel ω s t) (hs : Inv s) {x : G.Name} {L : G.Lay} {v : G.View} (c : Chain s.tab x L v) :
    ∃ P, poolOf (eager ω.2) t.2.1 L v.pid = .pure P ∧ P.lay = L ∧ (P.coins = fun a => (G.circ.coin (ω.2 v.pid a) : ℤ)) ∧
      (t.2.1.pools v.pid = some P ∨ (t.2.1.pools v.pid = none ∧ P.digest = none)) := by
  unfold Proof.poolOf
  cases e : t.2.1.pools v.pid with
  | none => exact ⟨_, PMF.pure_map _ _, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  | some P =>
    obtain ⟨a, ⟨i', ν', h', b, c', d⟩, -⟩ := hr.named _ _ e
    exact ⟨P, rfl, d ▸ ((hs.entry _ _ _ b).2.2.2.1.same_pid hs.clean c c').2, a, .inl rfl⟩

/-- A run sends its first message. -/
theorem Rel.start (hr : Rel ω s t) (hs : Inv s) {x : G.Name} {L : G.Lay} {j : Fin G.T} {pid : G.Dg}
    (rd : Ready s i ν ⟨x, L, j, ⟨pid, []⟩⟩) {P : G.Pool} (h1 : P.lay = L) (h2 : P.coins = fun a => (G.circ.coin (ω.2 pid a) : ℤ))
    (h3 : t.2.1.pools pid = some P ∨ (t.2.1.pools pid = none ∧ P.digest = none)) (l : G.Log) :
    Rel ω (s.after i ν ⟨x, L, j, ⟨pid, []⟩⟩ l) ({ t.1 with
      runs := t.1.runs.set i ν (.live L j ⟨pid, []⟩), masked := update t.1.masked pid (ω.masked s.table L pid), log := l },
      begun t.2.1 i ν L j pid P, t.2.2) := by
  have no : s.hist i ν = none := by
    rcases rd.next with ⟨-, k, -⟩ | ⟨r, k, -⟩
    · exact k
    · cases k
  have up : (begun t.2.1 i ν L j pid P).pools pid = some { P with started := insert i P.started } := by
    simp only [begun, update_self]
  have upn : ∀ p, p ≠ pid → (begun t.2.1 i ν L j pid P).pools p = t.2.1.pools p := fun p e => update_of_ne e ..
  have um : update t.1.masked pid (ω.masked s.table L pid) pid = ω.masked s.table L pid := update_self ..
  have umn : ∀ p, p ≠ pid → update t.1.masked pid (ω.masked s.table L pid) p = t.1.masked p := fun p e => update_of_ne e ..
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, rfl, live_set hr.live fun _ _ _ => Iff.rfl, runs_set hr.runs rfl,
    fun i' ν' h' hh' => ?_, fun pid' P' hp => ?_⟩
  · by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      obtain rfl := Option.some.inj ((hist_self s l).symm.trans hh')
      exact ⟨um, _, up, mem_insert_self _ _⟩
    · rw [hist_ne _ _ k] at hh'
      obtain ⟨a, P', b, c⟩ := hr.pool _ _ _ hh'
      by_cases e : h'.v.pid = pid
      · have eL := ((hs.entry _ _ _ hh').2.2.2.1.same_pid hs.clean rd.chain e).2
        rw [e] at b ⊢
        obtain rfl : P = P' := by
          rcases h3 with k | ⟨k, -⟩ <;> rw [k] at b <;> cases b; rfl
        exact ⟨by rw [eL]; exact um, _, up, mem_insert_of_mem c⟩
      · exact ⟨(umn _ e).trans a, P', (upn _ e).trans b, c⟩
  · by_cases e : pid' = pid
    · subst e
      obtain rfl := Option.some.inj (up.symm.trans hp)
      refine ⟨h2, ⟨i, ν, _, hist_self s l, rfl, h1.symm⟩, fun g hg => ?_⟩
      rcases h3 with k | ⟨-, k⟩
      · exact keeps_pass rd.not_done ((hr.named _ _ k).2.2 g hg)
      · rw [k] at hg; cases hg
    · obtain ⟨a, ⟨i', ν', h', b, c, d⟩, f⟩ := hr.named pid' P' ((upn _ e).symm.trans hp)
      refine ⟨a, ⟨i', ν', h', ?_, c, d⟩, fun g hg => keeps_pass rd.not_done (f g hg)⟩
      rwa [hist_ne _ _ (by rintro ⟨rfl, rfl⟩; rw [no] at b; cases b)]

theorem Rel.fail (hr : Rel ω s t) {L j v} (hl : s.runs i ν = .live L j v) :
    Rel ω (s.stop i ν) ({ t.1 with runs := t.1.runs.set i ν .stopped }, judge t.2.1 i ν none, t.2.2) := by
  have a := hr.runs i ν
  rw [hl, RunRel] at a
  have : judge t.2.1 i ν none = { t.2.1 with runs := t.2.1.runs.set i ν .stopped } := by
    simp only [judge, a]
    cases t.2.1.pools v.pid <;> rfl
  rw [this]
  exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.log, live_set hr.live fun _ _ _ => Iff.rfl, runs_set hr.runs (.inl rfl), hr.pool,
    fun pid P hp => let ⟨a, b, c⟩ := hr.named pid P hp
      ⟨a, b, fun g hg => keeps_pass (fun _ _ k => by rw [hl] at k; cases k) (c g hg)⟩⟩

theorem Rel.pass (hR : G.circ.Reads) (hr : Rel ω s t) (hs : Inv s) (hd : Digits s ω) {L j v} (hl : s.runs i ν = .live L j v)
    (lt : ¬ v.len < last L) {y : G.F} (hp : s.log.Passes s.table L j v y) (b : G.Group → G.Bits) :
    Rel ω (s.pass i ν v b) ({ t.1 with runs := t.1.runs.set i ν .stopped }, judge t.2.1 i ν (some v.now), t.2.2) := by
  obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
  have c := (hs.entry _ _ _ hx).2.2.2.1
  have e : v.len = last L := le_antisymm c.len_le (not_lt.1 lt)
  obtain ⟨-, st, -, only⟩ := hs.complete hx e hp.1
  obtain ⟨-, P, hP, -⟩ := hr.pool _ _ _ hx
  obtain ⟨n1, ⟨i', ν', h', n2, n3, n4⟩, n5⟩ := hr.named _ _ hP
  have eL : P.lay = L := n4.symm.trans (only _ _ _ n2 n3).2.1
  have al : P.Allows v.now := by
    refine ⟨fun l hl' => ?_, ?_⟩
    · rw [eL] at hl' ⊢
      obtain ⟨ν1, h1, a, a'⟩ := st l hl'
      obtain ⟨-, P', k, k'⟩ := hr.pool _ _ _ a
      have := (hs.entry _ _ _ a).2.2.2.1.name
      rw [a', c.name] at this
      rw [← Option.some.inj this, hP] at k
      cases k; exact k'
    · cases d : P.digest with
      | none => exact .inl rfl
      | some g =>
        obtain ⟨i1, ν1, d1, k⟩ := n5 g d
        obtain ⟨h1, a, a', -, -, -, f⟩ := hs.passed _ _ _ _ k
        rw [(only _ _ _ a a'.symm).2.2] at f
        exact .inr (congrArg some (Prod.ext_iff.1 f).2)
  have out : P.masked (t.2.1.bits v.pid) = shownCoins v.seen := by
    rw [shown_eq hR hs hd hx e hp.2.1, hr.bits (hs.entry _ _ _ hx).2.1]
    exact masked_ideal _ eL n1
  have a := hr.runs i ν
  rw [hl, RunRel] at a
  have hP' : t.2.1.pools v.pid = some P := hP
  have : judge t.2.1 i ν (some v.now) = { t.2.1 with
      runs := t.2.1.runs.set i ν (.passed v.pid (shownCoins v.seen, v.now))
      pools := update t.2.1.pools v.pid (some { P with digest := some v.now }) } := by
    simp only [judge, a, hP', if_pos al, out]
  rw [this]
  have up : update t.2.1.pools v.pid (some { P with digest := some v.now }) v.pid = some { P with digest := some v.now } :=
    update_self ..
  have upn : ∀ p, p ≠ v.pid → update t.2.1.pools v.pid (some { P with digest := some v.now }) p = t.2.1.pools p :=
    fun p e => update_of_ne e ..
  refine ⟨hr.tab, hr.known, hr.known', hr.hid, hr.log, live_set hr.live fun _ _ _ => by simp, runs_set hr.runs rfl,
    fun i1 ν1 h1 hh => ?_, fun pid P' hp' => ?_⟩
  · obtain ⟨k, P', k1, k2⟩ := hr.pool _ _ _ hh
    refine ⟨k, ?_⟩
    by_cases e : h1.v.pid = v.pid
    · rw [e] at k1 ⊢
      obtain rfl := Option.some.inj (hP'.symm.trans k1)
      exact ⟨_, up, k2⟩
    · exact ⟨P', (upn _ e).trans k1, k2⟩
  · by_cases e : pid = v.pid
    · subst e
      obtain rfl := Option.some.inj (up.symm.trans hp')
      refine ⟨n1, ⟨i', ν', h', n2, n3, n4⟩, fun g hg => ?_⟩
      cases hg
      exact ⟨i, ν, _, set_self ..⟩
    · obtain ⟨a, b, c⟩ := hr.named pid P' ((upn _ e).symm.trans hp')
      exact ⟨a, b, fun g hg => keeps_pass (fun _ _ k => by rw [hl] at k; cases k) (c g hg)⟩

/-- The second middle game and the ideal world with coins drawn at the start take each step together. -/
theorem rel_step (hR : G.circ.Reads) (hr : Rel ω s t) (hs : Inv s) (hd : Digits s ω) (c : G.Call)
    (u : Call.Ans G c → Mid G → ℝ≥0∞) (u' : Call.Ans G c → Both G → ℝ≥0∞)
    (hz : ∀ a s' t', (a, s') ∈ (gen (simRules ω) c s).support → Inv s' → Rel ω s' t' → u a s' ≤ u' a t') :
    mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host (eager ω.2) c t) fun r => u' r.1 r.2 := by
  have key : ∀ a s' t', (a, s') ∈ (gen (simRules ω) c s).support → Rel ω s' t' → ind (Inv s') * u a s' ≤ u' a t' :=
    fun a s' t' m k => by
      by_cases i : Inv s'
      · rw [ind_pos i, one_mul]; exact hz a s' t' m i k
      · rw [ind_neg i, zero_mul]; exact zero_le
  have pure : ∀ {a s' t'}, gen (simRules ω) c s = .pure (a, s') → host (eager ω.2) c t = .pure (a, t') → Rel ω s' t' →
      mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host (eager ω.2) c t) fun r => u' r.1 r.2 :=
    fun {a _ _} e e' k => by
      have := key a _ _ (by rw [e]; simp) k
      rwa [e, e', mean_pure, mean_pure]
  have maps : ∀ {β : Type} (p : PMF β) f f', gen (simRules ω) c s = p.map f → host (eager ω.2) c t = p.map f' →
      (∀ b, (f' b).1 = (f b).1 ∧ Rel ω (f b).2 (f' b).2) →
      mean (gen (simRules ω) c s) (fun r => ind (Inv r.2) * u r.1 r.2) ≤ mean (host (eager ω.2) c t) fun r => u' r.1 r.2 :=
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
      exact ⟨hr.tab, by simp [hr.known, e], by simp [hr.known', e], hr.hid, hr.log, hr.live, hr.runs, hr.pool, hr.named⟩
    | none =>
      exact ⟨hr.tab, by simp [hr.known, e], by simp [hr.known', e], hr.hid, hr.log, hr.live, hr.runs,
        fun i ν h hh => by have := (hs.entry _ _ _ hh).2.1; simp [e] at this, hr.named⟩
  | draw i =>
    by_cases k : i ∉ G.corrupt ∧ s.known.isSome
    · refine maps _ _ _ (if_pos k) (if_pos (by rwa [hr.fixed])) fun ν => ⟨rfl, ?_⟩
      simp only [(hr.runs i ν).eq (.inl rfl)]
      split_ifs with e
      · exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.log,
          live_set_left hr.live (fun _ _ _ k => by cases k) (fun _ _ _ k => by rw [e] at k; cases k), runs_set hr.runs rfl,
          hr.pool, fun pid P hp => let ⟨a, b, c⟩ := hr.named pid P hp
            ⟨a, b, fun g hg => keeps_pass (fun _ _ k => by rw [e] at k; cases k) (c g hg)⟩⟩
      · exact hr
    · exact pure (if_neg k) (if_neg (by rwa [hr.fixed])) hr
  | result i ν => exact pure rfl (by rw [host, (hr.runs i ν).output]) hr
  | bits A pid =>
    refine pure rfl ?_ hr
    rw [host, hr.passed]
    congr 2
    cases e : s.shown pid with
    | none => exact if_neg fun p => by have := (hs.shown pid).2 p; simp [e] at this
    | some b =>
      have p := (hs.shown pid).1 (by simp [e])
      rw [if_pos p]
      obtain ⟨i, ν, o, k⟩ := p
      obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
      rw [hr.bits (hs.entry _ _ _ hh).2.1, hd.2 _ _ e]
      rfl
  | start i ν x =>
    by_cases k : s.runs i ν = .drawn
    · have k' := ((hr.runs i ν).eq (.inr (.inl rfl))).2 k
      cases e : opens i ν x with
      | none =>
        refine pure (by simp only [gen, if_pos k, e]; rfl) (by simp only [host, if_pos k', e]; rfl) ?_
        exact ⟨hr.tab, hr.known, hr.known', hr.hid, hr.log,
          live_set_left hr.live (fun _ _ _ k => by cases k) (fun _ _ _ z => by rw [k] at z; cases z),
          runs_set hr.runs (.inl rfl), hr.pool, fun pid P hp => let ⟨a, b, c⟩ := hr.named pid P hp
            ⟨a, b, fun g hg => keeps_pass (fun _ _ z => by rw [k] at z; cases z) (c g hg)⟩⟩
      | some y =>
        obtain ⟨L, j⟩ := y
        simp only [gen, host, if_pos k, if_pos k', e, mean_bind, mean_map, Mid.sends, hr.tab] at key ⊢
        refine mean_mono _ fun r hm => ?_
        by_cases cl : Clean r.2
        · have rd := ready_start hs k e hm
          obtain ⟨P, p1, p2, p3, p4⟩ := (hr.at r.2).poolOf (hs.at (ro_extends hm) cl) rd.chain
          have pm : P.masked (t.2.1.bits r.1) = ω.masked s.table L r.1 := by
            rw [hr.bits rd.fixed]; exact masked_ideal _ p2 p3
          erw [p1, mean_pure, pm, send_eq, hr.log, hr.table]
          refine mean_mono _ fun o ho => key _ _ _ ?_ ((hr.at r.2).start (hs.at (ro_extends hm) cl) rd p2 p3 p4 o.2)
          refine (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hm, (PMF.mem_support_map_iff _ _ _).2 ⟨_,
            (PMF.mem_support_map_iff _ _ _).2 ⟨o, by rw [send_eq]; exact ho, rfl⟩, rfl⟩⟩
        · exact (mean_le _ fun o _ => by rw [ind_neg fun i => cl i.clean, zero_mul]).trans zero_le
    · exact pure (if_neg k) (if_neg (by rwa [(hr.runs i ν).eq (.inr (.inl rfl))])) hr
  | reply i ν e =>
    by_cases k : ∃ L j v, s.runs i ν = .live L j v
    · obtain ⟨L, j, v, k⟩ := k
      obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ k
      have k' := (hr.live _ _ _ _ _).2 k
      by_cases lt : v.len < last L
      · simp only [gen, host, k, k', hx, if_pos lt, mean_bind, hr.tab] at key ⊢
        refine mean_mono _ fun r hm => ?_
        have mem := fun a s' t' ho => key a s' t' ((PMF.mem_support_bind_iff _ _ _).2 ⟨r, hm, ho⟩)
        cases e' : r.1 with
        | none =>
          simp only [e', mean_pure] at mem ⊢
          refine mem _ _ _ (by simp) ⟨rfl, hr.known, hr.known', hr.hid, hr.log, live_set hr.live fun _ _ _ => Iff.rfl,
            runs_set_left hr.runs ?_, hr.pool, fun pid P hp => let ⟨a, b, c⟩ := hr.named pid P hp
              ⟨a, b, fun g hg => keeps_pass (fun _ _ z => by cases k.symm.trans z) (c g hg)⟩⟩
          have := hr.runs i ν
          rw [k] at this
          exact .inr ⟨_, _, _, this⟩
        | some v' =>
          have ep : v'.pid = v.pid := by
            rcases mem_advance hm with ⟨-, rfl⟩ | ⟨m, a, -, -, z⟩
            · cases e'
            · rw [e'] at z; split_ifs at z; cases z; rfl
          simp only [e', Mid.sends, mean_map] at mem ⊢
          erw [send_eq, hr.log, hr.table, (hr.pool _ _ _ hx).1, ep]
          refine mean_mono _ fun o ho => mem _ _ _ ?_ ((hr.at r.2).reply (h := ⟨x, L, j, v'⟩) k hx ep o.2)
          exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, by rw [send_eq, ep]; exact ho, rfl⟩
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
      by_cases lt : v.len < last L
      · exact pure (by simp only [gen, k, if_pos lt]; rfl) (by simp only [host, k', if_pos lt]) hr
      · by_cases p : s.log.Passes s.table L j v y
        · exact pure (by simp only [gen, k, if_neg lt, if_pos p]; rfl)
            (by simp only [host, k', if_neg lt, hr.log, hr.table, if_pos p]) (hr.pass hR hs hd k lt p _)
        · exact pure (by simp only [gen, k, if_neg lt, if_neg p]; rfl)
            (by simp only [host, k', if_neg lt, hr.log, hr.table, if_neg p]) (hr.fail k)
    · refine pure (a := ()) ?_ ?_ hr
      · simp only [gen]; split
        · next L j v z => exact absurd ⟨L, j, v, z⟩ k
        · rfl
      · simp only [host]; split
        · next L j v z => exact absurd ⟨L, j, v, (hr.live _ _ _ _ _).1 z⟩ k
        · rfl

theorem toIdeal (ok : G.Ok) (good : G.circ.Good) {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞}
    (hg : ∀ a, g a ≤ 1) :
    mean (unif (Spare G)) (fun ω => val (gen (simRules ω)) Inv g A (Mid.first G)) ≤
      mean ((G.ideal G.circ.law).law A) g := by
  let t : (G.Dg → G.Group → G.Bits) → Both G := fun b =>
    (⟨none, fun _ _ => .unused, fun _ _ => 0, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩,
      ⟨b, none, fun _ _ => .unused, fun _ => none⟩, fun _ => none)
  have one : ∀ ω : Spare G, val (gen (simRules ω)) Inv g A (Mid.first G) ≤
      val (host (eager ω.2)) (fun _ => True) g A (t ω.1) := fun ω => by
    let Z := {z : Mid G × Both G // Inv z.1 ∧ Digits z.1 ω ∧ Rel ω z.1 z.2}
    have step : ∀ c (z : Z), Step (gen (simRules ω)) (host (eager ω.2)) Inv (fun _ => True) (fun z : Z => .pure z.1.1)
        (fun z => .pure z.1.2) c z 0 fun _ => 0 := by
      rintro c ⟨⟨s, t⟩, hs, hd, hr⟩ u u' - hz
      simp only [mean_pure, add_zero, ind_pos trivial, one_mul] at hz ⊢
      exact rel_step good.1 hr hs hd c u u' fun a s' t' m i k => hz a ⟨(s', t'), i, hd.step good.1 hs m i.clean, k⟩
    have := link_exact step hg A ⟨(Mid.first G, t ω.1), Inv.first, ⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩,
      rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
    simpa only [mean_pure] using this
  refine (mean_mono _ fun ω _ => one ω).trans ?_
  have e : (unif (Spare G)) = (unif (G.Dg → G.Group → G.Bits)).bind fun b => (unif (Fairs G)).map (b, ·) := by
    convert unif_prod
  rw [e, Env.mean_law]
  simp only [mean_bind, mean_map]
  refine le_trans ?_ ((mean_map _ _ _).trans (mean_bind _ _ _)).ge
  refine mean_mono _ fun b _ => (eager_le A hg (t b) fun _ => rfl).trans (le_of_eq ?_)
  refine Eq.trans ?_ ((mean_map _ _ _).trans (mean_pure _ _)).symm
  rw [val_true, show (G.ideal G.circ.law).answer = host fun _ => Subgaussian.pi fun _ => G.circ.law from
    funext fun c => funext fun t => ideal_answer _ c t]
  rfl

end Pingo.Engine.Proof
