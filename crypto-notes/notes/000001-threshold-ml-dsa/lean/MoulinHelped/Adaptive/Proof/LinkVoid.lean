import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # The first commits as means, and the states that pay nothing -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {h h' : Held G} {n : Notes G} {l : List KeyState} {a : PrepRun G} {κ : PrepResult G}

theorem left_plain : (leftMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem free_plain : (freeMode (G := G) g 0).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem left_first_state (w : World G) (a κ) (h : Held G) : ∀ r ∈ ((leftMode g).firstCommit w a κ h).support,
    r.2 = if w.Sound Task.plan a.transcript then h else { h with lost := true } := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (heldOn G g midWide State.ideal) _) h).support at h1
  by_cases sd : w.Sound Task.plan a.transcript
  · rw [if_neg fun c => c.2 sd] at h1
    rw [if_pos sd]
    split_ifs at h1
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h1; exact (congrArg Prod.snd e).symm
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
  · rw [if_pos ⟨rfl, sd⟩] at h1
    rw [if_neg sd]
    exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
theorem left_first (sd : w.Sound Task.plan a.transcript) (ix : ∃ n ∈ w.index a.transcript, n < G.maxRuns) (h : Held G)
    (F : (Party G → OutputShares) → ℝ≥0∞) : avg ((leftMode g).firstCommit w a κ h) (fun r => F r.1) = midMean w a κ F := by
  have e : (mode' Task.plan (heldOn G g midWide State.ideal) true heldAim G.maxRuns).firstCommit w a κ h =
      ((heldAim w a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w.added a κ aim π)).map (·, h) := by
    show (if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (heldOn G g midWide State.ideal) _) h = _
    rw [if_neg fun c => c.2 sd, if_pos ix]; rfl
  refine (Up.mean_bind ..).trans ((congrArg (avg · _) e).trans ((Up.mean_map ..).trans ((Up.mean_bind ..).trans ?_)))
  refine congrArg _ (funext fun aim => (Up.mean_bind ..).trans (congrArg _ (funext fun π => (Up.mean_pure ..).trans ?_)))
  exact (Up.mean_bind ..).trans ((Up.mean_map ..).trans (congrArg _ (funext fun u => Up.mean_pure ..)))
theorem free_first (sd : w.Sound Task.plan a.transcript) (F : (Party G → OutputShares) × Held G × Notes G × List KeyState → ℝ≥0∞) :
    avg (freeFirst g 0 w a κ (h', n, l)) F = freeMean g w n l a κ fun x n l => F (x, h', n, l) := by
  unfold freeFirst freeMean
  rw [if_neg (not_not_intro sd)]
  refine (Up.mean_bind ..).trans (congrArg _ (funext fun r => ?_))
  by_cases c : a.transcript.task.receivers ≠ ∅
  · rw [if_pos c, if_pos ⟨c, by simp⟩]
    refine (Up.mean_bind ..).trans ((Up.mean_bind ..).trans (congrArg _ (funext fun aim => (Up.mean_bind ..).trans ?_)))
    exact congrArg _ (funext fun π => (Up.mean_pure ..).trans (Up.mean_pure ..))
  · rw [if_neg c, if_neg fun x => c x.1]
    exact (Up.mean_bind ..).trans ((Up.mean_pure ..).trans (Up.mean_pure ..))

section
variable {s s' s'' : State G} {b b' : OnlineRun G} {c : ℕ}
/-- The run b' has gone on from b. -/
structure Onto (b b' : OnlineRun G) : Prop where
  seat : b'.party = b.party ∧ b'.own.1 = b.own.1 ∧ b'.transcript.task = b.transcript.task
  log : b.log ⊆ b'.log
  own : ∀ x ≠ Output.part, b'.own.2 x = b.own.2 x
omit [Bad] in
theorem Onto.refl : Onto b b := ⟨⟨rfl, rfl, rfl⟩, fun _ => id, fun _ _ => rfl⟩
/-- Stored shares stay, and each run goes on in its place. -/
structure Lasting (s s' : State G) : Prop where
  stored : s.stored ⊆ s'.stored
  runs : ∀ (c : ℕ) b, s.runs[c]? = some b → ∃ b', s'.runs[c]? = some b' ∧ Onto b b'
omit [Bad] in
theorem Lasting.of (r : s.stored ⊆ s'.stored) {u} (e : s'.runs = s.runs ++ u) : Lasting s s' :=
  ⟨r, fun _ b hb => ⟨b, e ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1).trans hb, .refl⟩⟩
omit [Bad] in
theorem Lasting.refl : Lasting s s := .of (fun _ => id) (List.append_nil _).symm
omit [Bad] in
theorem Lasting.trans (h : Lasting s s') (h' : Lasting s' s'') : Lasting s s'' := ⟨List.Subset.trans h.stored h'.stored, fun c b hb =>
  let ⟨b', e, o⟩ := h.runs c b hb; let ⟨b'', e', o'⟩ := h'.runs c b' e
  ⟨b'', e', ⟨o'.seat.1.trans o.seat.1, o'.seat.2.1.trans o.seat.2.1, o'.seat.2.2.trans o.seat.2.2⟩, List.Subset.trans o.log o'.log,
    fun x hx => (o'.own x hx).trans (o.own x hx)⟩⟩
omit [Bad] in
theorem Lasting.set (h : s.runs[c]? = some b) (e : s'.runs = s.runs.set c b') (r : s.stored ⊆ s'.stored) (o : Onto b b') : Lasting s s' := by
  refine ⟨r, fun n x hn => ?_⟩
  rw [e]
  by_cases e : c = n
  · subst e; obtain rfl := Option.some.inj (h.symm.trans hn)
    exact ⟨b', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, o⟩
  · exact ⟨x, (List.getElem?_set_ne e).trans hn, .refl⟩
omit [Bad] in
theorem Lasting.mem (h : Lasting s s') (hb : b ∈ s.runs) : ∃ b' ∈ s'.runs, Onto b b' :=
  let ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb; let ⟨b', e, o⟩ := h.runs c b hc; ⟨b', List.mem_of_getElem? e, o⟩
theorem Lasting.holds (h : Lasting s s') : s.Holds s' := ⟨h.stored, fun _ hb => let ⟨b', m, o⟩ := h.mem hb
  ⟨b', m, o.seat.1, o.seat.2.1, o.seat.2.2, by rw [keyWithMasks, keyWithMasks, o.own .key nofun, o.own .tieMask nofun, o.own .macKeys nofun]⟩⟩
omit [Bad] in
theorem Lasting.find (h : Lasting s s') {p : OnlineRun G → Bool} (hp : ∀ b b', Onto b b' → p b' = p b) (hb : ∃ b ∈ s.runs, p b = true)
    {x : Output} (hx : x ≠ .part) : (s'.runs.find? p).elim 0 (·.own.2) x = (s.runs.find? p).elim 0 (·.own.2) x := by
  rcases e : s.runs.find? p with _ | b
  · obtain ⟨b, m, hb⟩ := hb
    exact absurd hb (List.find?_eq_none.1 e b m)
  obtain ⟨q, i, hi, rfl, lo⟩ := List.find?_eq_some_iff_getElem.1 e
  obtain ⟨b', e', o⟩ := h.runs i _ (List.getElem?_eq_getElem hi)
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  rw [List.find?_eq_some_iff_getElem.2 ⟨(hp _ _ o).trans q, i, hi', rfl, fun k hk => ?_⟩]
  · exact o.own x hx
  · obtain ⟨b', e', o⟩ := h.runs k _ (List.getElem?_eq_getElem (hk.trans hi))
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e'
    rw [hp _ _ o]; exact lo k hk
omit [Bad] in
theorem Lasting.tested (h : Lasting s s') {no : ℕ} {j : Party G} (hb : ∃ b ∈ s.runs, ¬ b.transcript.task matches .batch .. ∧ b.party = j ∧ b.own.1 = no)
    {x : Output} (hx : x ≠ .part) : s'.tested no j x = s.tested no j x :=
  h.find (fun _ _ o => by rw [o.seat.1, o.seat.2.1, o.seat.2.2]) (hb.imp fun _ m => ⟨m.1, decide_eq_true m.2⟩) hx
theorem Lasting.present (h : Lasting s s') (o : Onto b b') (p : s.Present b) : s'.Present b' := fun j hj => by
  obtain ⟨x, hx, h1, h2, h3⟩ := p j (o.seat.2.2 ▸ hj)
  obtain ⟨x', hx', o'⟩ := h.mem hx
  exact ⟨x', hx', o'.seat.2.2 ▸ h1, o'.seat.1.trans h2, o'.seat.2.1.trans (h3.trans o.seat.2.1.symm)⟩
theorem Lasting.guessed (h : Lasting s s') (d : s.Guessed) : s'.Guessed := by
  obtain ⟨a, ha, hc, ht, pa, y, hy, of, x, u, st, H⟩ := d
  obtain ⟨a', ha', o⟩ := h.mem ha
  refine ⟨a', ha', o.seat.1 ▸ hc, o.seat.2.2 ▸ ht, h.present o pa, y, o.log hy, of, x, u, st, ?_⟩
  rw [o.seat.2.1, o.seat.2.2]
  have same (j) (hj : j ∈ a.transcript.task.receivers \ G.corrupt) {x : Output} (hx : x ≠ .part) : s'.tested a.own.1 j x = s.tested a.own.1 j x :=
    h.tested (pa j (by rwa [Task.testers_new (ne_empty_of_mem (mem_sdiff.1 hj).1)])) hx
  refine H.imp (mt fun ⟨c, hc⟩ => ⟨c, fun j hj => same j hj (x := .tagTest) nofun ▸ hc j hj⟩) fun ⟨b, hb, h1, h2, pb, ⟨z, hz, z1, z2, z3⟩, H⟩ => ?_
  obtain ⟨b', hb', o'⟩ := h.mem hb
  refine ⟨b', hb', o'.seat.1 ▸ h1, o'.seat.2.2 ▸ h2, h.present o' pb, ⟨z, h.stored hz, z1.trans o'.seat.1.symm, z2, z3.trans o'.seat.2.1.symm⟩, ?_⟩
  have made {x : Output} (hx : x ≠ .part) : secretOf b.transcript.task.parties b.transcript.task.f (s'.tested b.own.1) x =
      secretOf b.transcript.task.parties b.transcript.task.f (s.tested b.own.1) x := total_congr fun j hj =>
    h.tested (pb j (by rwa [Task.testers_old (by revert h2; cases b.transcript.task <;> simp [Task.receivers])])) hx
  have tot {x : Output} (hx : x ≠ .part) : secretOf a.transcript.task.receivers (a.transcript.task.degree true) (s'.tested a.own.1) x =
      secretOf a.transcript.task.receivers (a.transcript.task.degree true) (s.tested a.own.1) x := total_congr fun j hj => same j hj hx
  rw [o'.seat.2.1, o'.seat.2.2]
  dsimp only at H ⊢
  rw [made (x := .key) nofun, made (x := .macKeys) nofun, tot (x := .tagTest) nofun, tot (x := .keyMask) nofun]
  exact H
theorem lasting_called {β : Type} (P : PostCommit G β) : Lasting s (s.called g b P) :=
  .of (foldl_did_recs g b _ s) (by rw [called_runs, List.append_nil])
theorem lasting_ends (h : s.runs[c]? = some b) (P : PostCommit G (Option ReadyBatch)) : Lasting s (s.ends g c b P).2 := by
  have h' : (s.called g b P).runs[c]? = some b := by rwa [called_runs]
  refine (lasting_called (g := g) (b := b) P).trans ?_
  unfold State.ends; dsimp only; split
  · exact .set h' rfl (fun _ => id) ⟨⟨rfl, rfl, rfl⟩, List.subset_cons_self .., fun _ _ => rfl⟩
  · rename_i p _
    refine .set h' (b' := b.ready p) (List.modify_eq_set_getElem? .. |>.trans (by rw [h']; rfl)) (fun _ => id) ⟨⟨rfl, rfl, rfl⟩, fun _ => id, fun x hx => ?_⟩
    cases p
    exacts [rfl, update_of_ne hx ..]
  · exact .refl
variable (wide : Bool → X Vals)
theorem lasting_brief (h : s.runs[c]? = some b) (x : Vals) (P : PostCommit G Unit) :
    ∀ r ∈ (fixed g (State.fastSettle (plainHooks wide State.ideal) c x P s)).support, Lasting s r.2 := by
  intro r hr
  replace hr := briefly_of g wide (fits_ideal g) h x P r hr
  refine (lasting_called (g := g) (b := b) P).trans ?_
  have h' : (s.called g b P).runs[c]? = some b := by rwa [called_runs]
  unfold State.Briefly at hr
  split at hr
  · obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := hr
    exact .set h' rfl (fun _ => id) ⟨⟨rfl, rfl, rfl⟩, List.subset_cons_self .., fun _ _ => rfl⟩
  · exact hr ▸ .refl
theorem lasting_enter (e : Entry G) : ∀ r ∈ (fixed g (State.enter (plainHooks wide State.ideal) e s)).support, Lasting s r.2 := by
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  exact hr ▸ (Lasting.of (s := s) (s' := s.add (e.run s u)) (fun _ => id) rfl).trans (lasting_ends (add_get ..) _)
theorem lasting_answer (x : OnlineMove G) : ∀ r ∈ (fixed g (State.answer (plainHooks wide State.ideal) x s)).support, Lasting s r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Lasting s s') : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Lasting s r.2 :=
    fun r hr => by rw [fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  have goes {c b p} {s' : State G} (h : Lasting s s') (ha : s'.runs[c]? = some b) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide State.ideal) c p s')).support, Lasting s r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.trans (lasting_ends ha p)
  have opens {c a pool ts} (ha : s.runs[c]? = some a) {s' : State G} {b} (e : s'.runs = s.runs.set c (a.left pool ts) ++ [b])
      (r : s'.stored = s.stored) : Lasting s s' := (Lasting.set (s' := s.put c (a.left pool ts)) ha rfl (fun _ => id)
    ⟨⟨rfl, rfl, rfl⟩, fun _ => id, fun _ _ => rfl⟩).trans (.of (r ▸ fun _ => id) e)
  cases x with
  | ora z => exact same .refl
  | look => exact same .refl
  | peek c r => rw [fixed_peek]; exact same .refl
  | next c r p =>
    rw [answer_next]; split
    · exact same .refl
    · rename_i a ha
      have put : Lasting s (s.put c (a.took r)) := .set ha rfl (fun _ => id) ⟨⟨rfl, rfl, rfl⟩, fun _ => id, fun _ _ => rfl⟩
      split
      exacts [same .refl, same put, goes put (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [goes (opens (s' := s.waved ..) ha rfl rfl) (waved_get ..), same .refl]
      · exact same .refl
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same .refl
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => (opens (s' := s.briefed ..) ha rfl rfl).trans (lasting_brief wide (briefed_get ..) _ _ y hy), same .refl]
      · exact same .refl
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => (Lasting.set (s' := s.onward c a r) ha rfl (fun _ => id) ⟨⟨rfl, rfl, rfl⟩, fun _ => id, fun _ _ => rfl⟩).trans
        (lasting_brief wide (onward_get ha r) _ _ y hy)
    · exact same .refl
end
theorem answer_keeps (x : OnlineMove G) (h : Held G) : ∀ r ∈ (fixed g (Held.answer (plainHooks midWide State.ideal) pure x h)).support,
    r.2.lost = h.lost ∧ Lasting h.s r.2.s := by
  have same {β : Type} {y : β} : ∀ r ∈ (fixed g (pure (y, h) : X _)).support, r.2.lost = h.lost ∧ Lasting h.s r.2.s := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact ⟨rfl, .refl⟩
  have plain (x : OnlineMove G) : ∀ r ∈ (fixed g ((fun y => (y.1, ({ h with s := y.2 } : Held G))) <$> State.answer (plainHooks midWide State.ideal) x h.s)).support,
      r.2.lost = h.lost ∧ Lasting h.s r.2.s := fun r hr => by
    rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr; exact ⟨rfl, lasting_answer _ x y hy⟩
  have shadow {p put} {u} (hp : ∀ y ∈ (fixed g p).support, Lasting { h.s with runs := h.s.runs ++ u } y.2) :
      ∀ r ∈ (fixed g (h.shadow p put)).support, r.2.lost = h.lost ∧ Lasting h.s r.2.s := fun r hr => by
    rw [Held.shadow, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    refine ⟨rfl, fun _ => id, fun c b hb => ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 hb).1
    obtain ⟨b', e, o⟩ := (hp y hy).runs c b ((List.getElem?_append_left lt).trans hb)
    exact ⟨b', (List.getElem?_take_of_lt lt).trans e, o⟩
  have elim {α : Type} (o : Option α) {f : α → X (Response G × Held G)}
      (hf : ∀ a, ∀ r ∈ (fixed g (f a)).support, r.2.lost = h.lost ∧ Lasting h.s r.2.s) :
      ∀ r ∈ (fixed g (o.elim (pure (.quiet, h)) f)).support, r.2.lost = h.lost ∧ Lasting h.s r.2.s := by
    cases o
    exacts [same, hf _]
  cases x with
  | ora z => exact plain _
  | look => exact plain _
  | peek => exact plain _
  | fastSign => exact plain _
  | fastNext => exact plain _
  | next c r o =>
    simp only [Held.answer]
    split_ifs
    · exact plain (.next (c / 4) r o)
    · exact same
    · refine elim _ fun e y hy => ?_
      rw [pure_bind, bind_pure_comp, fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨y, hy, rfl⟩ := hy; exact ⟨rfl, lasting_enter _ _ y hy⟩
    · exact elim _ fun e => elim _ fun j => shadow (u := []) fun y hy => by
        rw [List.append_nil]; exact lasting_enter (fun _ => pure 0) _ y hy
    · exact elim _ fun a => shadow (u := [Held.fitted a r o]) (lasting_answer _ (.next _ r o))
  | sign c ts msg =>
    simp only [Held.answer]
    split_ifs
    exacts [plain (.sign (c / 2) ts msg), elim _ fun a => shadow (u := [a]) (lasting_answer _ (.sign _ ts msg))]
theorem voids : Voids := by
  intro G g x z d r hr
  obtain ⟨w, z⟩ := z
  replace hr := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (leftMode g) x w z left_plain ▸ hr)
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨e1, e2⟩ := answer_keeps y z r h1
    exact d.imp e1.trans (Or.imp e2.holds.torn e2.guessed)
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      obtain rfl := (PMF.mem_support_pure_iff ..).1 h3
      show Void (w, z₁.2)
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ d
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        have := left_first_state w' a κ z y hy
        split_ifs at this
        · exact this ▸ d
        · exact .inl (congrArg Held.lost this)
end MoulinHelped.Adaptive.Link
