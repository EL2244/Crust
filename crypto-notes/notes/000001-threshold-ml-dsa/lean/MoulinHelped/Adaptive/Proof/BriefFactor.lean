import MoulinHelped.Adaptive.Proof.BriefPlan
/-! # The game with a buffer is a program over the box -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinHelped.Adaptive.Brief (Caller Hosts)
open MoulinHelped.Adaptive.Gap
open scoped ENNReal
variable {G : Setup} {g : Oracles} {wide : Bool → X Vals} {pad : Pad G} {s : State G} {c n : ℕ} {a : OnlineRun G} {h : Held G}

/-! ## Shadows move no other run -/
theorem take_ends (ha : s.runs[c]? = some a) (hn : n ≤ c) (p : PostCommit G (Option ReadyBatch)) :
    (s.ends g c a p).2.runs.take n = s.runs.take n := by
  have r := called_runs g s a p
  unfold State.ends; dsimp only; split
  · show List.take n (List.set _ c _) = _
    rw [List.take_set_of_le hn, r]
  · show List.take n (List.modify _ c _) = _
    rw [r, modify_set ha, List.take_set_of_le hn]
  · rw [r]
theorem take_settle (ha : s.runs[c]? = some a) (hn : n ≤ c) (p : PostCommit G (Option ReadyBatch)) :
    ∀ y ∈ (fixed g (State.settle (plainHooks wide pad) c p s)).support, y.2.runs.take n = s.runs.take n := fun y hy => by
  rw [fixed_settle g _ _ _ ha, PMF.mem_support_pure_iff] at hy; exact hy ▸ take_ends ha hn p
omit [Bad] in
theorem take_pure {β : Type} {v : β} {l : List (OnlineRun G)} (e : s.runs.take n = l) :
    ∀ y ∈ (fixed g (pure (v, s) : X _)).support, y.2.runs.take n = l := fun y hy => by
  rw [fixed_pure, PMF.mem_support_pure_iff] at hy; exact hy ▸ e
theorem take_enter (e : Entry G) : ∀ y ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, y.2.runs.take s.runs.length = s.runs := by
  intro y hy
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨u, -, hy⟩ := hy
  exact (take_settle (add_get ..) le_rfl _ y hy).trans List.take_left
theorem take_next (hn : n ≤ c) (r p) :
    ∀ y ∈ (fixed g (State.answer (plainHooks wide pad) (.next c r p) s)).support, y.2.runs.take n = s.runs.take n := by
  rw [answer_next]; split
  · exact take_pure rfl
  · rename_i a ha
    have e : (s.put c (a.took r)).runs.take n = s.runs.take n := List.take_set_of_le hn
    split
    exacts [take_pure rfl, take_pure e, fun y hy => (take_settle (put_get ha _) hn _ y hy).trans e]
theorem take_wave (hn : n ≤ c) (ts msg) :
    ∀ y ∈ (fixed g (State.answer (plainHooks wide pad) (.sign c ts msg) s)).support, y.2.runs.take n = s.runs.take n := by
  rw [answer_wave]; split
  · exact take_pure rfl
  · rename_i a ha
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    split
    · split_ifs
      · refine fun y hy => (take_settle (waved_get ..) (by omega) _ y hy).trans ?_
        show List.take n (List.set _ c _ ++ _) = _
        rw [List.take_append_of_le_length (by rw [List.length_set]; omega), List.take_set_of_le hn]
      · exact take_pure rfl
    · exact take_pure rfl
/-- Each outcome is the reply r with other shadows. -/
def Idle {β : Type} (h : Held G) (r : β) (p : PMF (β × Held G)) : Prop := ∀ v ∈ p.support, ∃ u, v = (r, { h with ghosts := u })
omit [Bad] in
theorem idle_pure {β : Type} (r : β) : Idle h r (fixed g (pure (r, h) : X _)) := fun _ hv =>
  ⟨h.ghosts, (PMF.mem_support_pure_iff ..).1 hv⟩
omit [Bad] in
theorem idle_shadow {p : X (Response G × State G)} {put} (e : ∀ y ∈ (fixed g p).support, y.2.runs.take h.s.runs.length = h.s.runs) :
    Idle h .quiet (fixed g (h.shadow p put)) := fun v hv => by
  rw [Held.shadow, fixed_map, PMF.mem_support_map_iff] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  exact ⟨_, by rw [e y hy]⟩
omit [Bad] in
theorem idle_elim {β : Type} (o : Option β) {f : β → X (Response G × Held G)} (e : ∀ b, Idle h .quiet (fixed g (f b))) :
    Idle h .quiet (fixed g (o.elim (pure (.quiet, h)) f)) := by
  cases o
  exacts [idle_pure _, e _]

variable (g wide pad h) in
/-- What the law p of a move is, by its kind. -/
def Does {x : OnlineMove G} (p : PMF (x.Reply × Held G)) : Kind x → Prop
  | .plain y f => p = (fixed g (State.answer (plainHooks wide pad) y h.s)).map fun r => (f r.1, { h with s := r.2 })
  | .frees i r f => p = (due h i).elim (.pure (f .quiet, h)) fun e =>
      (fixed g (State.enter (plainHooks wide pad) (e.rehead r) h.s)).map fun y => (f y.1, freed h i y.2)
  | .idle r => Idle h r p
theorem answer_does (x : OnlineMove G) : Does g wide pad h (fixed g (Held.answer (plainHooks wide pad) pure x h)) (kind x) := by
  cases x with
  | next c r p =>
    simp only [kind, Held.answer]
    by_cases c0 : c % 4 = 0
    · rw [if_pos c0, if_pos c0]; exact fixed_map ..
    rw [if_neg c0, if_neg c0]
    by_cases c1 : c % 4 = 1
    · rw [if_pos c1, if_pos c1]
      show fixed g ((due h (c / 4)).elim _ _) = _
      cases due h (c / 4) with
      | none => rfl
      | some e => simp only [Option.elim, pure_bind, bind_pure_comp, fixed_map]; rfl
    rw [if_neg c1, if_neg c1]
    split_ifs
    · exact idle_elim _ fun e => idle_elim _ fun j => idle_shadow (take_enter (wide := fun _ => pure 0) _)
    · exact idle_elim _ fun a => idle_shadow fun y hy => (take_next le_rfl _ _ y hy).trans List.take_left
  | sign c ts msg =>
    simp only [kind, Held.answer]
    split_ifs
    · exact fixed_map ..
    · exact idle_elim _ fun a => idle_shadow fun y hy => (take_wave le_rfl _ _ y hy).trans List.take_left
  | _ => exact fixed_map ..

/-! ## The steps of the game -/
variable (g wide pad) in
abbrev heldWith (aim : Aim G) : Mode G (Laws (heldOn G g wide pad)) := mode' Task.plan (heldOn G g wide pad) true aim G.maxRuns
theorem first_held (aim : Aim G) (w : World G) (a κ) (h : Held G) : (heldWith g wide pad aim).firstCommit w a κ h =
    if w.Sound Task.plan a.transcript then (adds aim w a κ).map (·, h) else .pure (0, { h with lost := true }) := by
  show (if true = true ∧ ¬ w.Sound Task.plan a.transcript then _ else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then _ else _ :
    Laws (heldOn G g wide pad) (Party G → OutputShares)) h = _
  simp only [true_and, adds]
  split_ifs
  exacts [rfl, (PMF.pure_map (·, h) 0).symm, rfl]
variable (g wide pad) in
def restAt (aim : Aim G) (w : World G) (h : Held G) {x : Move G} : MoveOutcome x → PMF (x.Reply × Stage G)
  | .said r w' => .pure (r, w', h)
  | .late y f => (fixed g (Held.answer (plainHooks wide pad) pure y h)).map fun r => (f r.1, w, r.2)
  | .pass w' a κ f => a.transcript.sid.elim (.pure (f .quiet, w', h)) fun I =>
      if (w'.committed.lookup I).isSome then .pure (f .quiet, w', queue h (w'.entryAt I a κ))
      else if w'.Sound Task.plan a.transcript then (adds aim w' a κ).map fun v => (f .quiet, w'.with I v, queue h ((w'.with I v).entryAt I a κ))
      else .pure (f .quiet, w'.with I 0, queue { h with lost := true } ((w'.with I 0).entryAt I a κ))
variable (g wide pad) in
def stepAt (aim : Aim G) (x : Move G) (y : Stage G) : PMF (x.Reply × Stage G) := step Task.plan (heldWith g wide pad aim) x y
theorem stepAt_eq (aim : Aim G) (x : Move G) (w : World G) (h : Held G) :
    stepAt g wide pad aim x (w, h) = (w.ahead h.s.takes x).bind (restAt g wide pad aim w h) := by
  refine ((parts G).1 (heldOn G g wide pad) (heldWith g wide pad aim) x w h ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩).trans
    (congrArg (w.ahead h.s.takes x).bind (funext fun y => ?_))
  cases y with
  | said r w' => rfl
  | late y f => rfl
  | pass w' a κ f =>
    refine congrArg (a.transcript.sid.elim _) (funext fun I => ?_)
    have enter (w₁ : World G) (h₁ : Held G) : ((heldOn G g wide pad).enter (w₁.entryAt I a κ) h₁).map (fun r => (f r.1, w₁, r.2)) =
      .pure (f .quiet, w₁, queue h₁ (w₁.entryAt I a κ)) := PMF.pure_map ..
    split_ifs with c sd
    · exact (PMF.pure_bind ..).trans (enter ..)
    · rw [first_held, if_pos sd]
      refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun v => enter ..)))
    · rw [first_held, if_neg sd]
      exact (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans (enter ..))
theorem stepAt_lost (aim : Aim G) (x : Move G) (y : Stage G) (d : y.2.lost = true) :
    ∀ r ∈ (stepAt g wide pad aim x y).support, r.2.2.lost = true := by
  obtain ⟨w, h⟩ := y
  intro r hr
  rw [stepAt_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (held_after g wide pad y h v hv).2.trans d
  | pass w' a κ f =>
    unfold restAt at hr
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    split_ifs at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact d
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ rfl
/-- A lost game stays lost, over any box. -/
theorem kernel_lost {σ : Type} (z : Bool) (aim : Aim G) (H : Hosts G σ) (x : Move G) (y : Stage G × σ) (d : y.1.2.lost = true) :
    ∀ r ∈ (kernel g z aim H x y).support, r.2.1.2.lost = true := by
  obtain ⟨⟨w, h⟩, b⟩ := y
  intro r hr
  rw [kernel_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  replace d : h.lost = true := d
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 m ▸ d
  | late y f =>
    simp only [rest, d, if_true] at m
    obtain ⟨_, m1, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 m1
    exact (held_after g _ _ y h v hv).2.trans d
  | pass w' a κ f =>
    simp only [rest, d, true_or, if_true] at m
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    split_ifs at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ rfl

/-- The state with its pads and formed messages taken out, and any shadows. -/
def bleached (h : Held G) (u : List (OnlineRun G)) : Held G := { h with s := blank h.s, ghosts := u }
theorem after_eq {z : Bool} {H : Brief.Host G} (acts : Acts g z pad H) (x : OnlineMove G) (u v)
    (F : x.Reply × Held G → ℝ≥0∞) (F' : (x.Reply × Held G) × Brief.Box G → ℝ≥0∞)
    (rel : ∀ r (h₁ : Held G), h₁.lost = h.lost → F (r, h₁) = F' ((r, bleached h₁ v), boxOf h₁.s u)) :
    avg (fixed g (Held.answer (plainHooks (fun _ => drawWideMask) pad) pure x h)) F =
      avg (lawWith H (after g z (bleached h v) (kind x)) (boxOf h.s u)) F' := by
  have D := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := pad) (h := h) x
  generalize kind x = k at D
  cases k with
  | plain y f =>
    rw [show fixed g (Held.answer _ pure x h) = _ from D, after, lawWith_map, show (bleached h v).s = blank h.s from rfl, late_eq acts,
      Up.mean_map, Up.mean_map, Up.mean_map]
    exact congrArg _ (funext fun r => rel _ _ rfl)
  | frees i r f =>
    rw [show fixed g (Held.answer _ pure x h) = _ from D, after, show due (bleached h v) i = due h i from rfl]
    cases due h i with
    | none => exact (Up.mean_pure ..).trans ((rel _ _ rfl).trans (ret_mean ..).symm)
    | some e =>
      have t := still_enter (g := g) pad (e.rehead r) h.s
      simp only [Option.elim]
      rw [lawWith_sample, show (bleached h v).s = blank h.s from rfl, t.1, Up.mean_map, Up.mean_map, Up.mean_map, Up.mean_map]
      exact Up.mean_congr _ fun y hy => (rel _ (freed h i y.2) rfl).trans (by rw [← boxOf_eq (t.2 y hy) u]; rfl)
  | idle r =>
    refine ((Up.mean_congr _ fun y hy => ?_).trans (Up.mean_const ..)).trans (ret_mean ..).symm
    obtain ⟨u', rfl⟩ := D y hy
    exact rel _ _ rfl

theorem factor : Factor := by
  intro G g z pad H aim pay A acts opens blind
  refine Eq.trans ?_ (val_caller g z aim H (fun a _ => payAt pay a) A {}).symm
  refine val_eq_live (h := stepAt g (fun _ => drawWideMask) pad aim)
    (fun (y : Stage G) (y' : Stage G × Brief.Box G) => y.2.lost = false ∧ ∃ u v, y' = ((y.1, bleached y.2 v), boxOf y.2.s u))
    (·.2.lost = true) (·.1.2.lost = true) (val_dead _ (fun a y d => blind.void a _ d) (stepAt_lost aim))
    (val_dead _ (fun a y d => blind.void a _ d) (kernel_lost z aim H)) ?_ ?_ A _ _ ⟨rfl, 0, [], rfl⟩
  · rintro a ⟨w, h⟩ _ ⟨-, u, v, rfl⟩
    exact (blind.seen a h v).symm
  rintro x ⟨w, h⟩ _ F F' ⟨l, u, v, rfl⟩ dead dead' rel
  replace l : h.lost = false := l
  have l' : (bleached h v).lost = false := l
  rw [stepAt_eq, kernel_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [restOn, Up.mean_map]
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel r (w', h) _ ⟨l, u, v, rfl⟩).symm))
  | late y f =>
    simp only [rest, restAt, l', Bool.false_eq_true, if_false]
    rw [lawWith_map, Up.mean_map, Up.mean_map]
    exact after_eq acts y u v _ _ fun r h₁ e => rel _ (w, h₁) _ ⟨e.trans l, u, v, rfl⟩
  | pass w' a κ f =>
    simp only [rest, restAt, l']
    rcases a.transcript.sid with _ | I
    · exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', h) _ ⟨l, u, v, rfl⟩).symm))
    simp only [Option.elim, Bool.false_eq_true, false_or]
    by_cases c : (w'.committed.lookup I).isSome
    · rw [if_pos c, if_pos c]
      exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', queue h _) _ ⟨l, u, v, rfl⟩).symm))
    rw [if_neg c, if_neg c]
    by_cases sd : w'.Sound Task.plan a.transcript
    · rw [if_pos sd, if_neg (not_not.2 sd)]
      refine Eq.symm ((Up.mean_bind ..).trans ((Up.mean_congr _ fun e he => ?_).trans (Up.mean_const ..)))
      obtain ⟨u', rfl⟩ := opens _ _ e he
      rw [lawWith_sample, Up.mean_map, Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun o => (rel _ (w'.with I o, queue h _) _ ⟨l, u', v, rfl⟩).symm)
    · rw [if_neg sd, if_pos sd]
      exact (Up.mean_pure ..).trans ((dead _ _ rfl).trans ((ret_mean ..).trans (dead' _ _ rfl)).symm)
end MoulinHelped.Adaptive.Queue
