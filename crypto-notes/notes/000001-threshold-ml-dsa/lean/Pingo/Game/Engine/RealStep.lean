import Pingo.Game.Engine.RealCore
/-! One step of an honest signer, in the protocol with its engine and in the real world. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
variable {T : Tapes Γ} {S : κ.Pages} {hid : (κ.setting C).Table} {st : Party Γ → Signer κ} {t : Tab κ.Ans} {s : Front κ}
  {b : Back κ C} {i : Party Γ} {n : ℕ} {L : Layout Γ} {j : Place Γ}

theorem Track.held {r : (κ.setting C).Runs} {ν v z} (h : Track r i ν L j v z) (p) (e : held z = some p) : r.Passed p := by
  cases z <;> first | exact h p e | cases e
theorem Track.of_held {r : (κ.setting C).Runs} {ν v z} (h : z = .ended ∨ ∃ p, Engine.held z = some p ∧ r.Passed p) :
    Track r i ν L j v z := by
  rcases h with rfl | ⟨p, e, k⟩
  · exact nofun
  · cases z <;> first | exact fun q e' => Option.some.inj (e.symm.trans e') ▸ k | cases e

/-- Equal messages and the invariant after a step of party `i`. -/
abbrev Good (T : Tapes Γ) (S : κ.Pages) (hid : (κ.setting C).Table) (st : Party Γ → Signer κ) (i : Party Γ)
    (r : (Says κ × Signer κ) × Tab κ.Ans) (r' : (Says κ × Front κ) × Back κ C) : Prop :=
  r.1.1 = r'.1.1 ∧ Core T S hid (update st i r.1.2) r.2 r'.1.2 r'.2

theorem plain_real (h : Core T S hid st t s b) {x} (hx : ¬ Special (s.state i) i n x) (out) :
    Coupled (fun r r' => Good T S hid st i r r' ∧ After (s.state i) n x (r.1.1.1, r.1.2.state)) 1 0
      (lawWith (loc i (mixed T S hid)) ((st i).old i n x out) t) (lawWith (watched rhost) (s.old C T i n x out) b) := by
  simp only [Signer.old, Front.old, lawWith_map, h.state]
  refine cmap (quiet_real (step_within hx) h.streams (fun q e => ?_) i out h.tabs) ?_
  · obtain ⟨⟨L, j, z⟩, e, e'⟩ := Option.bind_eq_some_iff.1 e
    exact (h.run _ _ _ _ _ e).2.2.held q e'
  rintro ⟨a, t'⟩ ⟨⟨_, tab'⟩, _⟩ ⟨rfl, ha, rfl, ht⟩
  refine ⟨⟨rfl, h.step (n := n) rfl rfl (fun _ _ _ => rfl) h.streams ht (fun m hm => ⟨ha.others m hm, rfl⟩) subset_rfl (fun _ _ _ => rfl)
    (fun _ => id) (fun m hm k => ⟨rfl, fun k' => h.apart i m n hm k fun e => k' (ha.empty e)⟩) (fun L j z e => ?_) (h.fresh _ _)⟩, ha⟩
  cases e' : (s.state i).desk.pool n with
  | none => cases (ha.empty e').symm.trans e
  | some r =>
    obtain ⟨L', j', z'⟩ := r
    obtain ⟨z'', k, k'⟩ := ha.stage _ _ _ e'
    cases k.symm.trans e
    obtain ⟨a1, a2, a3⟩ := h.run _ _ _ _ _ e'
    refine ⟨a1, a2, ?_⟩
    split_ifs at k' with c c'
    · exact .of_held (.inl k')
    · exact k' ▸ a3
    · obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 c
      exact .of_held (k'.imp_right fun k' => ⟨p, k'.trans c, a3.held p c⟩)

theorem roots_real (h : Core T S hid st t s b) {pid} (e : (s.state i).desk.pool n = some ⟨L, j, .started pid⟩) {t₁} {b₁ : Back κ C}
    (hs : Streams T S hid b₁.2.1) (ht : Tabs t₁ s.tab b₁.2.2) (drawn : b₁.1.drawn = b.1.drawn)
    (runs : ∀ l ν, ¬ (l = i ∧ ν = s.nonce i n) → b₁.2.1.runs l ν = b.2.1.runs l ν)
    (passed : ∀ p, b.2.1.runs.Passed p → b₁.2.1.runs.Passed p) {out} (hout : out ≠ none → b₁.2.1.runs.Passed pid) :
    Coupled (Good T S hid st i) 1 0 (lawWith (loc i (mixed T S hid)) ((st i).old i n (.inr .roots) out) t₁)
      (lawWith (watched rhost) (s.old C T i n (.inr .roots) out) b₁) := by
  have w : Within (Quiet none) (fun a => (∀ m, m ≠ n → a.2.desk.pool m = (s.state i).desk.pool m) ∧
      ∃ z, a.2.desk.pool n = some ⟨L, j, z⟩ ∧ (z = .ended ∨ out ≠ none ∧ held z = some pid))
      (out.elim (pure (none, moved (s.state i) n L j .ended)) (rooting (s.state i) n L j pid)) := by
    cases out with
    | none => exact ⟨fun _ hm => update_of_ne hm .., _, update_self .., .inl rfl⟩
    | some r => exact (rooting_within ..).mono (fun _ => id) fun a ⟨a1, z, a2, a3⟩ => ⟨a1, z, a2, a3.imp_right fun k => ⟨nofun, k⟩⟩
  simp only [Signer.old, Front.old, lawWith_map, h.state, step_roots e]
  refine cmap (quiet_real w hs nofun i out ht) ?_
  rintro ⟨a, t'⟩ ⟨⟨_, tab'⟩, _⟩ ⟨rfl, ⟨ha, z, k, k'⟩, rfl, ht⟩
  obtain ⟨a1, a2, -⟩ := h.run _ _ _ _ _ e
  have ne := fun m (hm : m ≠ n) k => h.apart i m n hm k (by simp [e])
  refine ⟨rfl, h.step (n := n) rfl rfl (fun _ _ _ => rfl) hs ht (fun m hm => ⟨ha m hm, rfl⟩) drawn.ge runs passed
    (fun m hm k => ⟨runs _ _ fun z => ne m hm k z.2, fun _ => ne m hm k⟩) (fun L j z e => ?_) fun k => (k (drawn.ge a2)).elim⟩
  cases k.symm.trans e
  exact ⟨a1, drawn.ge a2, .of_held (k'.imp_right fun k' => ⟨pid, k'.2, hout k'.1⟩)⟩

/-- The signer sends on a view. -/
theorem sends_real {r : (κ.setting C).Real} (hs : Streams T S hid r) (hj : L.S j = i) (x : Signer κ) (o) (v : κ.own.View) (t) :
    lawWith (loc i (mixed T S hid)) (x.sends n o L j v) t =
      .pure (((o, κ.sent (send (κ.lay L) j (recast C v) r.table)), { x with view := update x.view n v }), t) := by
  subst hj
  obtain ⟨u, e, k⟩ := law_streams (h := loc (L.S j) (mixed T S hid)) (u := t) (fun _ => rfl) v
  rw [Signer.sends, lawWith_map, e, PMF.pure_map, hs.table, recast_send, k.send]

/-- The invariant after the run has taken a new view. -/
theorem Core.live (h : Core T S hid st t s b) {z pid} (e : (s.state i).desk.pool n = some ⟨L, j, z⟩)
    (old : ∀ p o, b.2.1.runs i (s.nonce i n) ≠ .passed p o) {x : Signer κ} {s' : Front κ} {v : κ.own.View} {t' o w}
    (state : s'.state = update s.state i x.state) (nonce : s'.nonce = s.nonce) (ht : Tabs t' s'.tab o) (hw : w.drawn = b.1.drawn)
    (others : ∀ m, m ≠ n → x.state.desk.pool m = (s.state i).desk.pool m ∧ x.view m = (st i).view m)
    (own : x.state.desk.pool n = some ⟨L, j, .started pid⟩) (hv : v.pid = pid) :
    Core T S hid (update st i { x with view := update x.view n v }) t' s'
      (w, setRun b.2.1 i (s.nonce i n) (.live (κ.lay L) j (recast C v)), o) := by
  obtain ⟨a1, a2, -⟩ := h.run _ _ _ _ _ e
  have ne := fun m (hm : m ≠ n) k => h.apart i m n hm k (by simp [e])
  refine h.step (n := n) (ν₀ := s.nonce i n) (by rw [nonce]) state (fun _ _ _ => by rw [nonce]) ⟨h.streams.hid, h.streams.known⟩ ht
    (fun m hm => ⟨(others m hm).1, (update_of_ne hm ..).trans (others m hm).2⟩) hw.ge (fun l ν k => if_neg k)
    (fun _ => passed_set old _) (fun m hm k => ⟨if_neg fun z => ne m hm k z.2, fun _ => ne m hm k⟩) (fun L j z e => ?_)
    fun k => (k (hw.ge a2)).elim
  cases own.symm.trans e
  exact ⟨a1, hw.ge a2, (if_pos ⟨rfl, rfl⟩).trans (by simp only [update_self]), by simp only [update_self, hv]⟩

theorem name_real (h : Core T S hid st t s b) (hi : i ∉ C) (k : Opens i L) :
    Coupled (fun r r' => Good T S hid st i r r' ∨ r'.2.1.bad) 1 0
      (lawWith (loc i (mixed T S hid)) ((st i).step i n (.inl (.other (some L)))) t)
      (lawWith (watched rhost) (s.step C T i n (.inl (.other (some L)))) b) := by
  obtain ⟨w, r, o⟩ := b
  simp only [Signer.step, Signer.old, Front.step, dif_pos k, step_name k, via_map, via_sample, lawWith_map, lawWith_sample, asks,
    lawWith_call, watched, rhost_draw (G := κ.setting C) hi (by rw [h.streams.known]; rfl), PMF.map_comp]
  refine cmap_same _ fun ν _ => ?_
  by_cases d : (i, ν) ∈ w.drawn
  · exact .inr (.inr d)
  have u := h.fresh i ν d
  have ne : ∀ m, (s.state i).desk.pool m ≠ none → s.nonce i m ≠ ν := fun m k e => by
    obtain ⟨⟨_, _, _⟩, k⟩ := Option.ne_none_iff_exists'.1 k
    exact d (e ▸ (h.run _ _ _ _ _ k).2.1)
  have nn : update s.nonce i (update (s.nonce i) n ν) i n = ν := by simp only [update_self]
  refine .inl ⟨rfl, h.step (n := n) nn (by rw [h.state]; rfl) (fun l m c => ?_) ⟨h.streams.hid, h.streams.known⟩ h.tabs
    (fun m hm => ⟨by rw [h.state]; exact update_of_ne hm .., rfl⟩) (Set.subset_insert _ _) (fun l ν' c => ?_) (fun p c => ?_)
    (fun m hm c => ⟨?_, fun _ => ne m c⟩) (fun L' j z e => ?_) fun c => (c (Set.mem_insert _ _)).elim⟩
  · by_cases e : l = i
    · subst e; exact (congrFun (update_self ..) m).trans (update_of_ne (fun e => c ⟨rfl, e⟩) ..)
    · exact congrFun (update_of_ne e ..) m
  · exact (congrFun₂ (if_pos u) _ _).trans (if_neg c)
  · exact (congrArg (Runs.Passed · p) (if_pos u)).mpr (passed_set (fun _ _ e => by cases u.symm.trans e) _ c)
  · exact (congrFun₂ (if_pos u) _ _).trans (if_neg fun z => ne m c z.2)
  · cases (update_self ..).symm.trans e
    exact ⟨k.1.choose_spec, Set.mem_insert _ _, rfl, (congrFun₂ (if_pos u) _ _).trans (if_pos ⟨rfl, rfl⟩)⟩

theorem coins_real (h : Core T S hid st t s b) {ν} (e : (s.state i).desk.pool n = some ⟨L, j, .named ν⟩) (list) :
    Coupled (fun r r' => Good T S hid st i r r' ∨ r'.2.1.bad) 1 0
      (lawWith (loc i (mixed T S hid)) ((st i).step i n (.inr (.old (.coins list)))) t)
      (lawWith (watched rhost) (s.step C T i n (.inr (.old (.coins list)))) b) := by
  obtain ⟨w, r, o⟩ := b
  obtain ⟨a1, a2, rfl, a3⟩ := h.run _ _ _ _ _ e
  have ne := fun m (hm : m ≠ n) k => h.apart i m n hm k (by simp [e])
  have np : ∀ p o, r.runs i (s.nonce i n) ≠ .passed p o := fun _ _ k => by cases a3.symm.trans k
  simp only [Signer.step, Signer.old, Front.step, e, h.state, step_coins e, asks, lawWith_map, lawWith_call, watched]
  split_ifs with k
  · rw [rhost_start (G := κ.setting C) a3 ((opens_eq a1 _ _).trans (if_pos k)), PMF.map_comp, PMF.map_comp]
    refine cbind (h.tabs.ro_name (L, list)) ?_
    rintro ⟨pid : Dig, t'⟩ ⟨_, o'⟩ ⟨rfl, ht⟩
    have run : Signer.running n ⟨moved (s.state i) n L j (.started pid), (st i).view⟩ = some (L, j, pid) := by
      simp only [Signer.running, moved, Desk.after, update_self]
    change Coupled _ 1 0 (lawWith _ ((Signer.running n ⟨moved (s.state i) n L j (.started pid), (st i).view⟩).elim _ _) t') (.pure _)
    rw [run, Option.elim_some, sends_real h.streams a1]
    exact Coupled.pure (Or.inl ⟨rfl, h.live e np rfl rfl ht rfl (fun m hm => ⟨update_of_ne hm .., rfl⟩) (update_self ..) rfl⟩)
  · rw [rhost_refuse (G := κ.setting C) a3 ((opens_eq a1 _ _).trans (if_neg k)), PMF.pure_map, PMF.pure_map]
    have run : Signer.running n ⟨moved (s.state i) n L j .ended, (st i).view⟩ = none := by
      simp only [Signer.running, moved, Desk.after, update_self]
    simp only [via_pure, map_pure, pure_bind, run, Option.elim_none, lawWith_pure]
    refine .pure (.inl ⟨rfl, h.step (n := n) rfl rfl (fun _ _ _ => rfl) ⟨h.streams.hid, h.streams.known⟩ h.tabs
      (fun m hm => ⟨update_of_ne hm .., rfl⟩) subset_rfl (fun _ _ c => if_neg c) (fun _ => passed_set np _)
      (fun m hm c => ⟨if_neg fun z => ne m hm c z.2, fun _ => ne m hm c⟩) (fun L' j' z c => ?_) fun c => (c a2).elim⟩)
    cases (update_self ..).symm.trans c
    exact ⟨a1, a2, .of_held (.inl rfl)⟩

theorem running_of (h : Core T S hid st t s b) {pid} (e : (s.state i).desk.pool n = some ⟨L, j, .started pid⟩) :
    (st i).running n = some (L, j, pid) := by simp only [Signer.running, h.state, e]

theorem advance_real {tab o} (ht : Tabs t tab o) (z) (v : κ.own.View) (e) :
    Coupled (fun r r' => r'.1 = r.1.map (recast C) ∧ (∀ v', r.1 = some v' → v'.pid = v.pid) ∧ Tabs r.2 tab r'.2) 1 0
      (lawWith (loc i z) (advance hashing (κ.lay L) v e) t)
      (lawWith (ro (Hash.law (κ.setting C))) (advance call (κ.lay L) (recast C v) e) o) := by
  rw [advance_eq, advance_eq, recast_now]
  by_cases k : keep (G := κ.bare) (κ.lay L) (v.len + 1) e = e
  · rw [if_pos k, if_pos (by exact k), lawWith_map, lawWith_map, lawWith_call,
      show lawWith (loc i z) (hashing (.chain (v.len + 1) v.now e)) t = ro (lawsAll κ) (.inr (v.len + 1, v.now, e)) t from
        lawWith_call (loc i z) (.inl (.inr _)) t]
    refine cmap (ht.ro_chain (v.len + 1) v.now e) ?_
    rintro ⟨a, t'⟩ ⟨_, o'⟩ ⟨rfl, ht⟩
    exact ⟨recast_next .., fun _ => next_pid, ht⟩
  · rw [if_neg k, if_neg (by exact k)]
    exact .pure ⟨rfl, nofun, ht⟩

theorem reply_real (h : Core T S hid st t s b) {pid} (e : (s.state i).desk.pool n = some ⟨L, j, .started pid⟩) (m) :
    Coupled (Good T S hid st i) 1 0 (lawWith (loc i (mixed T S hid)) ((st i).step i n (.inr (.reply m))) t)
      (lawWith (watched rhost) (s.step C T i n (.inr (.reply m))) b) := by
  obtain ⟨w, r, o⟩ := b
  obtain ⟨a1, a2, a3, a4⟩ := h.run _ _ _ _ _ e
  have np : ∀ p o, r.runs i (s.nonce i n) ≠ .passed p o := fun _ _ k => by cases a3.symm.trans k
  have stop : ∀ {t₁ o₁}, Tabs t₁ s.tab o₁ → Coupled (Good T S hid st i) 1 0
      (lawWith (loc i (mixed T S hid)) ((st i).old i n (.inr .roots) none) t₁)
      (lawWith (watched rhost) (s.old C T i n (.inr .roots) none) (w, setRun r i (s.nonce i n) .stopped, o₁)) := fun {_ o₁} ht =>
    roots_real h e (b₁ := (w, setRun r i (s.nonce i n) .stopped, o₁)) ⟨h.streams.hid, h.streams.known⟩ ht rfl (fun _ _ c => if_neg c) (fun _ => passed_set np _) nofun
  rw [Signer.step, running_of h e, Option.elim_some]
  simp only [Front.step, e, asks]
  rw [lawWith_call_seq, watched, rhost_reply (G := κ.setting C) a3]
  by_cases lt : ((st i).view n).len < last (G := κ.own) (κ.lay L)
  · rw [if_pos lt, if_pos (by exact lt), lawWith_seq, PMF.map_comp, PMF.bind_map]
    refine cbind (advance_real h.tabs _ _ m) ?_
    rintro ⟨_ | v, t'⟩ ⟨_, o'⟩ ⟨rfl, c, ht⟩
    · simp only [comp, Option.map_none, Option.elim_none, Arith.sent, if_true]
      exact stop ht
    · rw [comp_apply, comp_apply, show (Option.map (recast C) (some v, t').1, o').1 = some (recast C v) from rfl,
        Option.elim_some, Option.elim_some]
      simp only [sends_real h.streams a1, Watch.note]
      change Coupled _ 1 0 _ (lawWith _ (if κ.sent (send (κ.lay L) j (recast C v) r.table) = none then _ else _) _)
      rw [if_neg (sent_send (recast C v) r.table), lawWith_pure]
      refine Coupled.pure ⟨rfl, ?_⟩
      exact h.live (x := st i) (s' := s) (v := v) (w := w) e np (by rw [h.state, update_eq_self]) rfl ht rfl
        (fun m hm => ⟨by rw [h.state], rfl⟩) (by rw [h.state, e]) ((c v rfl).trans a4)
  · rw [if_neg lt, if_neg (by exact lt), PMF.pure_map, PMF.pure_bind]
    simp only [Arith.sent, if_true]
    exact roots_real h e h.streams h.tabs rfl (fun _ _ _ => rfl) (fun _ => id) nofun

theorem verdict_real (h : Core T S hid st t s b) {pid} (e : (s.state i).desk.pool n = some ⟨L, j, .started pid⟩) (y) :
    Coupled (Good T S hid st i) 1 0 (lawWith (loc i (mixed T S hid)) ((st i).step i n (.inr (.verdict y))) t)
      (lawWith (watched rhost) (s.step C T i n (.inr (.verdict y))) b) := by
  obtain ⟨w, r, o⟩ := b
  obtain ⟨a1, a2, a3, a4⟩ := h.run _ _ _ _ _ e
  have np : ∀ p o, r.runs i (s.nonce i n) ≠ .passed p o := fun _ _ k => by cases a3.symm.trans k
  obtain ⟨u, eu, k⟩ := law_streams (L := L) (j := j) (h := loc i (mixed T S hid)) (u := t) (z := mixed T S hid)
    (fun _ => by rw [a1]; rfl) ((st i).view n)
  have set : ∀ x out, (out ≠ none → ∃ y, x = .passed pid y) → Coupled (Good T S hid st i) 1 0
      (lawWith (loc i (mixed T S hid)) ((st i).old i n (.inr .roots) out) t)
      (lawWith (watched rhost) (s.old C T i n (.inr .roots) out) (w, setRun r i (s.nonce i n) x, o)) := fun x out hx =>
    roots_real h e (b₁ := (w, setRun r i (s.nonce i n) x, o)) ⟨h.streams.hid, h.streams.known⟩ h.tabs rfl (fun _ _ c => if_neg c)
      (fun _ => passed_set np _) fun c => (hx c).elim fun y c => ⟨i, _, y, (if_pos ⟨rfl, rfl⟩).trans c⟩
  have own : ∀ x, (setRun r i (s.nonce i n) x).runs i (s.nonce i n) = x := fun _ => if_pos ⟨rfl, rfl⟩
  have tw : toward (κ.lay L) (recast C ((st i).view n)) r.table j j = toward (κ.lay L) ((st i).view n) u j j := by
    rw [Streams.table (r := r) h.streams, recast_toward, k.toward]
  simp only [Signer.step, running_of h e, Option.elim, Front.step, e, asks]
  rw [lawWith_seq, eu, PMF.pure_bind, lawWith_call_seq, watched, rhost_verdict (G := κ.setting C) a3, PMF.pure_map, PMF.pure_bind,
    lawWith_call_seq, watched, rhost_result, PMF.pure_map, PMF.pure_bind]
  by_cases lt : ((st i).view n).len < last (G := κ.own) (κ.lay L)
  · rw [if_neg fun c => c.1 lt, if_pos (by exact lt), show r.runs i (s.nonce i n) = _ from a3]
    exact roots_real h e h.streams h.tabs rfl (fun _ _ _ => rfl) (fun _ => id) nofun
  · rw [if_neg (c := View.len _ < _) (by exact lt), own, tw]
    by_cases c : y = toward (κ.lay L) ((st i).view n) u j j
    · rw [if_pos ⟨lt, c⟩, if_pos c, recast_coins, recast_now]
      exact set _ _ fun _ => ⟨_, congrArg (Run.passed · _) a4⟩
    · rw [if_neg fun z => c z.2, if_neg c]
      exact set _ _ nofun

theorem step_real (h : Core T S hid st t s b) (hi : i ∉ C) (x) :
    Coupled (fun r r' => Good T S hid st i r r' ∨ r'.2.1.bad) 1 0 (lawWith (loc i (mixed T S hid)) ((st i).step i n x) t)
      (lawWith (watched rhost) (s.step C T i n x) b) := by
  have plain := fun {x} (hx : ¬ Special (s.state i) i n x) => cmono (plain_real h hx none)
    (Rel' := fun r r' => Good T S hid st i r r' ∨ r'.2.1.bad) fun _ _ k => .inl k.1
  rcases x with c | y
  · cases c with
    | other a =>
      cases a with
      | none => exact plain id
      | some L =>
        by_cases k : Opens i L
        · exact name_real h hi k
        · simp only [Front.step, dif_neg k]; exact plain k
    | _ => exact plain id
  by_cases h1 : ∃ list L j ν, y = .old (.coins list) ∧ (s.state i).desk.pool n = some ⟨L, j, .named ν⟩
  · obtain ⟨list, L, j, ν, rfl, e⟩ := h1; exact coins_real h e list
  by_cases h2 : ∃ L j p, (s.state i).desk.pool n = some ⟨L, j, .started p⟩ ∧ y.plain = .roots
  · obtain ⟨L, j, p, e, k⟩ := h2
    cases y with
    | reply m => exact cmono (reply_real h e m) fun _ _ => .inl
    | verdict y => exact cmono (verdict_real h e y) fun _ _ => .inl
    | old x =>
      cases k
      simp only [Front.step, e]
      exact cmono (roots_real h e h.streams h.tabs rfl (fun _ _ _ => rfl) (fun _ => id) nofun) fun _ _ => .inl
  have ns : ¬ Special (s.state i) i n (.inr y.plain) := fun k => by
    cases y with
    | old x => cases x <;> first
      | exact k
      | exact h1 (let ⟨L, j, ν, e⟩ := k; ⟨_, L, j, ν, rfl, e⟩)
      | exact h2 (let ⟨L, j, ν, e⟩ := k; ⟨L, j, ν, e, rfl⟩)
    | _ => exact h2 (let ⟨L, j, ν, e⟩ := k; ⟨L, j, ν, e, rfl⟩)
  have fr : s.step C T i n (.inr y) = s.old C T i n (.inr y.plain) none := by
    simp only [Front.step]
    split
    · next e => exact (h1 ⟨_, _, _, _, rfl, e⟩).elim
    · next e => exact (h2 ⟨_, _, _, e, rfl⟩).elim
    · next e => exact (h2 ⟨_, _, _, e, rfl⟩).elim
    · rfl
  have idle : y.plain = .roots → (st i).running n = none := fun k => by
    simp only [Signer.running, h.state]
    split
    · next e => exact (h2 ⟨_, _, _, e, k⟩).elim
    · rfl
  rw [fr]
  cases y with
  | reply | verdict => simp only [Signer.step, idle rfl, Option.elim_none]; exact plain ns
  | old x =>
    cases x with
    | coins list =>
      simp only [Signer.step]
      rw [lawWith_seq, ← PMF.bind_pure (lawWith (watched rhost) _ b)]
      refine cbind (plain_real h ns none) fun r r' ⟨k, ha⟩ => ?_
      have : r.1.2.running n = none := by
        simp only [Signer.running]
        split
        · next L j p e =>
          cases e' : (s.state i).desk.pool n with
          | none => cases (ha.empty e').symm.trans e
          | some u =>
            obtain ⟨z, c, c'⟩ := ha.stage _ _ _ e'
            cases c.symm.trans e
            rw [if_pos (c := ∃ _, _) ⟨_, rfl, rfl⟩] at c'
            by_cases d : held u.stage = none
            · rw [if_pos d] at c'; cases c'
            · rw [if_neg d] at c'; rcases c' with c' | c'; exacts [(nomatch c'), (d c'.symm).elim]
        · rfl
      rw [this]
      exact .pure (.inl k)
    | _ => exact plain ns
end Pingo.Game.Engine
