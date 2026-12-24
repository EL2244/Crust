-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapFactor`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Fast.GapPlan
open Common.Hop Moulin.Proof.Box MoulinHelped.Adaptive.Brief
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.Brief (Caller Box)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

section
variable {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (Dead : σ → Prop) (zero : ∀ a s, Dead s → fin a s = 0) (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = 0 := by
  induction p with
  | ret a => intro s d; rw [val_ret, zero a s d]
  | draw q k ih => intro s d; rw [val_draw]; exact le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b s d).le)
  | ask x k ih => intro s d; rw [val_ask]; exact le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x s d r hr)).le)
theorem val_eq_live (Rel : σ → τ → Prop) (Dead : σ → Prop) (Dead' : τ → Prop) (dead : ∀ p s, Dead s → Hop.val h fin p s = 0)
    (dead' : ∀ p t, Dead' t → Hop.val h' fin' p t = 0) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s', Dead s' → F (r, s') = 0) → (∀ r t', Dead' t' → F' (r, t') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) → avg (h x s) F = avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s = Hop.val h' fin' p t := by
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s t r)
  | ask x k ih =>
    intro s t r
    rw [val_ask, val_ask]
    exact step x s t _ _ r (fun r s' d => dead _ s' d) (fun r t' d => dead' _ t' d) fun r s' t' => ih r s' t'
end

def sided (σ : FastState G) (s : State G) : State G := { s with fast := σ }
theorem called_sided (σ : FastState G) (a : OnlineRun G) (p : PostCommit G β) (s : State G) : (sided σ s).called g a p = sided σ (s.called g a p) := by
  unfold State.called
  induction p.asks g generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ← ih]; congr 1; cases x <;> rfl
theorem side_called (a : OnlineRun G) (p : PostCommit G β) (s : State G) : (s.called g a p).fast = s.fast :=
  (congrArg State.fast (called_sided s.fast a p s)).trans rfl
theorem ends_sided (σ : FastState G) (s : State G) (c a p) : (sided σ s).ends g c a p = ((s.ends g c a p).1, sided σ (s.ends g c a p).2) := by
  unfold State.ends
  rw [called_sided]
  cases p.head g <;> rfl
theorem ends_side (s : State G) (c a p) : (s.ends g c a p).2.fast = s.fast :=
  congrArg (·.2.fast) (ends_sided s.fast s c a p)
theorem blank_eq {s s' : State G} (h : s'.fast = s.fast) : blank s' = sided (blank s).fast s' := by rw [blank, blank, h]; rfl
theorem boxOf_eq {s s' : State G} (h : s'.fast = s.fast) (u) : boxOf s' u = boxOf s u := by rw [boxOf, boxOf, h]
def Still (s : State G) (p q : PMF (β × State G)) : Prop :=
  q = p.map (fun r => (r.1, blank r.2)) ∧ ∀ r ∈ p.support, r.2.fast = s.fast
theorem still_pure {s s' : State G} (r : β) (h : s'.fast = s.fast) : Still s (.pure (r, s')) (.pure (r, blank s')) :=
  ⟨by rw [PMF.pure_map], fun _ e => (PMF.mem_support_pure_iff ..).1 e ▸ h⟩
variable (pad : Pad G)
theorem still_settle {s s' : State G} {c a} (p) (h : s'.fast = s.fast) (ha : s'.runs[c]? = some a) : Still s
    (fixed g (State.settle (plainHooks (fun _ => drawWideMask) pad) c p s')) (fixed g (State.settle mute c p (blank s'))) := by
  rw [fixed_settle g _ p _ ha, fixed_settle g _ p (blank s') ha, blank_eq rfl, ends_sided, ← blank_eq (ends_side ..)]
  exact still_pure _ ((ends_side ..).trans h)
theorem still_enter (e : Entry G) (s : State G) : Still s
    (fixed g (State.enter (plainHooks (fun _ => drawWideMask) pad) e s)) (fixed g (State.enter mute e (blank s))) := by
  rw [enter_eq, enter_eq, Up.fixed_bind, Up.fixed_bind]
  have h (u) := still_settle (g := g) pad (s := s) (s' := s.add (e.run s u)) e.flow rfl (add_get ..)
  refine ⟨(congrArg₂ PMF.bind (by unfold Entry.draw; split <;> rfl) (funext fun u => (h u).1)).trans (PMF.map_bind ..).symm, fun r hr => ?_⟩
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact (h u).2 r hr
theorem still_next (s : State G) (c r p) : Still s (fixed g (State.answer (plainHooks (fun _ => drawWideMask) pad) (.next c r p) s))
    (fixed g (State.answer mute (.next c r p) (blank s))) := by
  rw [answer_next, answer_next, show (blank s).runs = s.runs from rfl, show (blank s).tags = s.tags from rfl]
  rcases h : s.runs[c]? with _ | a
  · exact still_pure _ rfl
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [still_pure _ rfl, still_pure _ rfl, still_settle pad P rfl (put_get h _)]
theorem still_wave (s : State G) (c ts msg) : Still s (fixed g (State.answer (plainHooks (fun _ => drawWideMask) pad) (.sign c ts msg) s))
    (fixed g (State.answer mute (.sign c ts msg) (blank s))) := by
  rw [answer_wave, answer_wave, show (blank s).runs = s.runs from rfl]
  rcases s.runs[c]? with _ | a
  · exact still_pure _ rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · exact still_pure _ rfl
  · exact still_pure _ rfl
  dsimp only
  by_cases o : s.Opens a pool ts
  · rw [if_pos o, if_pos (show (blank s).Opens a pool ts from o)]; exact still_settle pad _ rfl (waved_get ..)
  · rw [if_neg o, if_neg (show ¬ (blank s).Opens a pool ts from o)]; exact still_pure _ rfl

def Twins (s : State G) (y y' : Flying G ⊕ State G) : Prop := y' = y.map (fun F => { F with s := blank F.s }) blank ∧
  ∀ u, boxOf (y.elim (·.s) id) u = boxOf s u
theorem twins_flying {s s' : State G} (c a x p) (h : ∀ u, boxOf s' u = boxOf s u) :
    Twins s (flying g c a x p s') (flying g c a x p (blank s')) := by
  have e : (blank s').called g a p = blank (s'.called g a p) := by rw [blank_eq rfl, called_sided, ← blank_eq (side_called ..)]
  unfold flying
  rw [e]
  cases p.head g <;> exact ⟨rfl, fun u => (boxOf_eq (side_called ..) u).trans (h u)⟩
theorem twins_brief (s : State G) (c ts msg x) : Twins s (briefOf g s c ts msg x) (briefOf g (blank s) c ts msg x) := by
  rw [briefOf, briefOf, show (blank s).runs = s.runs from rfl]
  rcases s.runs[c]? with _ | a
  · exact ⟨rfl, fun _ => rfl⟩
  dsimp only
  rcases a.result with _ | _ | pool
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  dsimp only
  by_cases o : s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers
  · rw [if_pos o, if_pos (show (blank s).Opens a pool ts ∧ _ from o)]; exact twins_flying _ _ _ _ fun _ => rfl
  · rw [if_neg o, if_neg (show ¬ ((blank s).Opens a pool ts ∧ _) from o)]; exact ⟨rfl, fun _ => rfl⟩
theorem twins_onward (s : State G) (c r x) : Twins s (onwardOf g s c r x) (onwardOf g (blank s) c r x) := by
  rw [onwardOf, onwardOf, show (blank s).runs = s.runs from rfl, show (blank s).fast.waits = s.fast.waits from rfl]
  rcases s.runs[c]? with _ | a
  · exact ⟨rfl, fun _ => rfl⟩
  rcases s.fast.waits.lookup c with _ | k
  · exact ⟨rfl, fun _ => rfl⟩
  exact twins_flying _ _ _ _ fun _ => rfl
variable {pad} {z : Bool} {h : Brief.Host G}
theorem lands_eq (acts : Acts g z pad h) {s : State G} {y y'} (t : Twins s y y') (u) :
    lawWith h (lands z y') (boxOf s u) = (landing g pad y).map fun r => ((r.1, blank r.2), boxOf r.2 u) := by
  obtain ⟨rfl, t⟩ := t
  rw [← t u]
  cases y with
  | inr s' => rw [landing, PMF.pure_map]; rfl
  | inl F =>
    have := congrArg (PMF.map fun r : MoulinMajority.Vals × State G × Brief.Box G => (r.2.1.flew F.c F.a F.f F.k r.1, r.2.2)) (acts F.a F.f F.x F.s u)
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [landing, PMF.map_comp]
    exact Eq.trans rfl this.symm
theorem still_eq {s : State G} {p q : PMF (β × State G)} (t : Still s p q) (u) :
    q.map (·, boxOf s u) = p.map fun r => ((r.1, blank r.2), boxOf r.2 u) := by
  rw [t.1, PMF.map_comp]
  exact Up.map_congr fun r hr => by rw [boxOf_eq (t.2 r hr)]; rfl
theorem late_eq (acts : Acts g z pad h) (s : State G) (y : OnlineMove G) (u) : lawWith h (late g z (blank s) y) (boxOf s u) =
    (fixed g (State.answer (plainHooks (fun _ => drawWideMask) pad) y s)).map fun r => ((r.1, blank r.2), boxOf r.2 u) := by
  cases y with
  | fastSign c ts msg x => rw [brief_lands]; exact lands_eq acts (twins_brief ..) u
  | fastNext c r x => rw [onward_lands]; exact lands_eq acts (twins_onward ..) u
  | next c r p => exact still_eq (still_next pad ..) u
  | sign c ts msg => exact still_eq (still_wave pad ..) u
  | ora x => exact still_eq (still_pure (g x) rfl) u
  | look => exact still_eq (still_pure _ rfl) u
  | peek c r =>
    refine Eq.trans (b := (fixed g (State.answer mute (.peek c r) (blank s))).map (·, boxOf s u)) rfl ?_
    rw [fixed_peek, fixed_peek]; exact still_eq (still_pure (s.peeked g c r) rfl) u

def adds (aim : Aim G) (w : World G) (a : PrepRun G) (κ : PrepResult G) : PMF (Party G → OutputShares) :=
  if ∃ n ∈ w.index a.transcript, n < G.maxRuns then (aim w a κ).bind fun o => (unif (Table G)).bind fun π => .pure (w.added a κ o π) else .pure 0
theorem first_eq (η : Hooks G Box.X) (aim : Aim G) (w : World G) (a κ) (s : State G × Bool) : (modeOn g η aim).firstCommit w a κ s =
    if w.Sound Task.plan a.transcript then (adds aim w a κ).map (·, s) else .pure (0, s.1, true) := by
  show (if true = true ∧ ¬ w.Sound Task.plan a.transcript then _ else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then _ else _ :
    Laws (laterOn G g η) (Party G → OutputShares)) s = _
  simp only [true_and, adds]
  split_ifs
  exacts [rfl, (PMF.pure_map (·, s) 0).symm, rfl]
theorem modeOn_plain (η : Hooks G Box.X) (aim : Aim G) : (modeOn g η aim).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
def firstAt (aim : Aim G) (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (s : State G × Bool) : PMF (St G) :=
  if w.Sound Task.plan a.transcript then (adds aim w a κ).map fun v => (w.with I v, s) else .pure (w.with I 0, s.1, true)
variable (g) in
def entersAt (η : Hooks G Box.X) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (f : Response G → β) (y : St G) : PMF (β × St G) :=
  (fixed g (State.enter η (y.1.entryAt I a κ) y.2.1)).map fun r => (f r.1, y.1, r.2, y.2.2)
theorem firstLaw_eq (aim : Aim G) (w a κ I) (s : State G × Bool) : firstLaw g aim w a κ I s = firstAt aim w a κ I s := by
  rw [firstLaw, first_eq, firstAt]
  split_ifs
  exacts [PMF.map_comp .., PMF.pure_map ..]
theorem enters_eq (a κ I) (f : Response G → β) : enters g a κ I f = entersAt g mute a κ I f := funext fun _ => PMF.map_comp ..
variable (g) in
def stepAt (η : Hooks G Box.X) (aim : Aim G) (x : Move G) (y : St G) : PMF (x.Reply × St G) := step Task.plan (modeOn g η aim) x y
variable (g) in
def restAt (η : Hooks G Box.X) (aim : Aim G) (w : World G) (s : State G × Bool) {x : Move G} : MoveOutcome x → PMF (x.Reply × St G)
  | .said r w' => .pure (r, w', s)
  | .late y f => (fixed g (State.answer η y s.1)).map fun r => (f r.1, w, r.2, s.2)
  | .pass w' a κ f => a.transcript.sid.elim (.pure (f .quiet, w', s)) fun I =>
      (if (w'.committed.lookup I).isSome then .pure (w', s) else firstAt aim w' a κ I s).bind (entersAt g η a κ I f)
theorem stepAt_eq (parts : Parts) (η : Hooks G Box.X) (aim : Aim G) (x : Move G) (w : World G) (s : State G × Bool) :
    stepAt g η aim x (w, s) = (w.ahead s.1.takes x).bind (restAt g η aim w s) := by
  refine ((parts G).1 (laterOn G g η) _ x w s (modeOn_plain η aim)).trans (congrArg (w.ahead s.1.takes x).bind (funext fun y => ?_))
  cases y with
  | said r w' => rfl
  | late y f => exact PMF.map_comp ..
  | pass w' a κ f =>
    refine congrArg (a.transcript.sid.elim _) (funext fun I => congrArg₂ PMF.bind ?_ (funext fun y => PMF.map_comp ..))
    split_ifs
    · rfl
    · rw [first_eq, firstAt]; split_ifs
      exacts [PMF.map_comp .., PMF.pure_map ..]
theorem entersAt_lost {η : Hooks G Box.X} {a κ I} {f : Response G → β} {y : St G} : ∀ r ∈ (entersAt g η a κ I f y).support, r.2.2.2 = y.2.2 :=
  fun r hr => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
theorem passes_lost {η : Hooks G Box.X} {aim : Aim G} {w a κ I} {s : State G × Bool} {f : Response G → β} (h : s.2 ∨ ¬ w.Sound Task.plan a.transcript) :
    ∀ r ∈ ((firstAt aim w a κ I s).bind (entersAt g η a κ I f)).support, r.2.2.2 = true := fun r hr => by
  obtain ⟨y, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
  refine (entersAt_lost r h2).trans ?_
  unfold firstAt at h1
  split_ifs at h1 with c
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1; exact h.resolve_right (not_not.2 c)
  · rw [(PMF.mem_support_pure_iff ..).1 h1]
theorem stepAt_lost (parts : Parts) (η : Hooks G Box.X) (aim : Aim G) (x : Move G) (y : St G) (d : y.2.2 = true) :
    ∀ r ∈ (stepAt g η aim x y).support, r.2.2.2 = true := by
  obtain ⟨w, s⟩ := y
  intro r hr
  rw [stepAt_eq parts, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact d
  | pass w' a κ f =>
    unfold restAt at hr
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    split_ifs at hr
    · rw [PMF.pure_bind] at hr; exact (entersAt_lost r hr).trans d
    · exact passes_lost (.inl d) r hr
theorem kernel_lost (parts : Parts) (aim : Aim G) (x : Move G) (y : St G × Brief.Box G) (d : y.1.2.2 = true) :
    kernel g z aim h x y = (stepAt g mute aim x y.1).map fun r => (r.1, r.2, y.2) := by
  obtain ⟨⟨w, s, _⟩, b⟩ := y
  obtain rfl : _ = true := d
  rw [kernel_eq, stepAt_eq parts, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have e (p : PMF (x.Reply × St G)) : (lawWith h (sample p : Brief.Caller G _) b).map (fun r => (r.1.1, r.1.2, r.2)) =
    p.map fun r => (r.1, r.2, b) := PMF.map_comp ..
  unfold restOn
  cases y with
  | said r w' => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : x.Reply × St G => (r.1, r.2, b)) (r, w', s, true)).symm
  | late y f => exact (e _).trans (congrArg _ (PMF.map_comp ..))
  | pass w' a κ f =>
    simp only [rest, restAt, true_or, if_true, firstLaw_eq, enters_eq]
    rcases a.transcript.sid with _ | I
    · exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : x.Reply × St G => (r.1, r.2, b)) (f .quiet, w', s, true)).symm
    simp only [Option.elim]
    split_ifs
    · rw [PMF.pure_bind]; exact e _
    · exact e _
theorem kernel_stays (parts : Parts) (aim : Aim G) (x : Move G) (y : St G × Brief.Box G) (d : y.1.2.2 = true) :
    ∀ r ∈ (kernel g z aim h x y).support, r.2.1.2.2 = true := fun r hr => by
  rw [kernel_lost parts aim x y d] at hr
  obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact stepAt_lost parts _ aim x _ d r h1
theorem ret_mean (r : β) (b : Brief.Box G) (F : β × Brief.Box G → ℝ≥0∞) : avg (lawWith h (.ret r : Brief.Caller G β) b) F = F (r, b) := Up.mean_pure ..
theorem seen_blank (s : State G) : (blank s).seen = s.seen := by simp only [State.seen, blank, List.map_map]; rfl

theorem factor_of (parts : Parts) : Factor := by
  intro G α g z pad h aim pay A acts opens fair
  rw [worth_caller, hooksOf_plain]
  let η : Hooks G Box.X := plainHooks (fun _ => drawWideMask) pad
  refine val_eq_live (h := stepAt g η aim)
    (fun (y : St G) (y' : St G × Brief.Box G) => y.2.2 = false ∧ ∃ u, y' = ((y.1, blank y.2.1, false), boxOf y.2.1 u))
    (·.2.2 = true) (·.1.2.2 = true) (val_dead _ (fun a y d => fair.void a _ (.inl d)) (stepAt_lost parts η aim))
    (val_dead _ (fun a y d => fair.void a _ (.inl d)) (kernel_stays parts aim)) ?_ ?_ A _ _ ⟨rfl, 0, rfl⟩
  · rintro a ⟨w, s, _⟩ _ ⟨rfl, u, rfl⟩
    exact (fair.seen a _ _ _ (seen_blank s)).symm
  rintro x ⟨w, s, _⟩ _ F F' ⟨rfl, u, rfl⟩ dead dead' rel
  have enter {a κ I} (f : Response G → x.Reply) (w₁ : World G) (u) : avg (entersAt g η a κ I f (w₁, s, false)) F =
      avg (entersAt g mute a κ I f (w₁, blank s, false)) fun r => F' (r.1, r.2, boxOf s u) := by
    have t := still_enter (g := g) pad (w₁.entryAt I a κ) s
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map, t.1, Up.mean_map]
    exact Up.mean_congr _ fun r hr => rel _ (w₁, r.2, false) _ ⟨rfl, u, by rw [boxOf_eq (t.2 r hr)]⟩
  rw [stepAt_eq parts, kernel_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [restOn, Up.mean_map]
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel r (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
  | late y f =>
    simp only [rest, restAt, Bool.false_eq_true, if_false]
    rw [lawWith_map, late_eq acts, Up.mean_map, Up.mean_map, Up.mean_map]
    exact congrArg _ (funext fun r => rel _ (w, r.2, false) _ ⟨rfl, u, rfl⟩)
  | pass w' a κ f =>
    simp only [rest, restAt, firstLaw_eq, enters_eq]
    rcases a.transcript.sid with _ | I
    · exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
    simp only [Option.elim, Bool.false_eq_true, false_or]
    by_cases c : (w'.committed.lookup I).isSome
    · rw [if_pos c, if_pos c, lawWith_sample, Up.mean_map, PMF.pure_bind]
      exact enter f w' u
    rw [if_neg c, if_neg c]
    by_cases sd : w'.Sound Task.plan a.transcript
    · rw [if_neg (not_not.2 sd)]
      refine Eq.symm ((Up.mean_bind ..).trans ((Up.mean_congr _ fun e he => ?_).trans (Up.mean_const ..)))
      obtain ⟨u', rfl⟩ := opens _ _ e he
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, Up.mean_bind, firstAt, firstAt, if_pos sd, if_pos sd, Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun v => (enter f _ u').symm)
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact ((Up.mean_congr _ fun r hr => dead r.1 r.2 (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).trans
        ((Up.mean_congr _ fun r hr => dead' _ _ (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).symm
end MoulinHelped.Adaptive.Gap
