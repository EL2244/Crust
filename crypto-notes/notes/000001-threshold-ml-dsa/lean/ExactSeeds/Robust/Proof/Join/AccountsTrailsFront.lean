import ExactSeeds.Robust.Proof.Join.AccountsTrailsGood
/-! The order of acts of runs keeps the invariant of one party. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc.One
open Classical Finset Function Common Engine
open ExactSeeds.Robust.Proof ExactSeeds.Robust.Proof.Setup ExactSeeds.Robust.Proof.Acc
open RobustTools (Committing)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

variable {X : Robust.Proof.Setup} {Q τ : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans)
  (rule : Robust.Ask X.Γ X.ρ → τ → Prog Q R (Robust.Answer X.ρ × τ)) (i : X.G.H) (h : X.G.Store)
/-- What one party computes from its store, over any rules. -/
def lone : X.G.Side X.ρ Q R (τ × X.G.tallies.State) :=
  let code {α : Type} (p : X.G.tallies.Code α) : Prog Q R α := p.via fun z => oracle (.tally z)
  { rules y x := (fun r => (r.1, r.2, x.2)) <$> rule y x.1
    sends _ _ u _ x := pure (u.message X.A X.t i h, x)
    commits _ _ u y x := if x.2.Open u.g i (u.frame y) then
      (fun r => (r.1, x.1, r.2)) <$> code (x.2.commitTo u.g i (u.frame y) (u.entry X.A y i h)) else pure (none, x)
    reveals _ g root x := pure ((x.2.reveal g i root).1, x.1, (x.2.reveal g i root).2)
    passes _ g E x := (fun r => (r.1, x.1, r.2)) <$> code (x.2.test g False i E)
    proves _ _ _ _ x := pure (none, x)
    answers _ _ _ _ x := pure (0, x) }
variable {oracle rule i h} {ok : ℕ → Prop} {ok' : X.G.Dg → Prop} {fine bad : Prop} {P : τ → Prop} {m : X.Mem} {p : τ}
  {tl tl₀ : X.G.tallies.State} {n : ℕ} {u v : X.G.Sight}
variable (ok ok' fine bad P i h) in
/-- The state of the rules meets P, seats last, and the invariant holds unless bad does. -/
def At (tl₀ : X.G.tallies.State) (m : X.Mem) (p : τ) (tl : X.G.tallies.State) : Prop :=
  P p ∧ Lasts tl₀ tl ∧ (bad ∨ Good ok ok' fine i h m tl)
variable (ok ok' fine bad P i h) in
abbrev Done (tl₀ : X.G.tallies.State) {α : Type} (r : α × X.Mem × τ × X.G.tallies.State) : Prop :=
  At i h ok ok' fine bad P tl₀ r.2.1 r.2.2.1 r.2.2.2
theorem lasts_trans {a b c : X.G.tallies.State} (k : Lasts a b) (k' : Lasts b c) : Lasts a c := fun g j s e =>
  let ⟨s', x, y⟩ := k g j s e; let ⟨s'', x', y'⟩ := k' g j s' x; ⟨s'', x', y'.trans y⟩
theorem At.tally (k : At i h ok ok' fine bad P tl₀ m p tl) {tl'} (l : Lasts tl tl') : At i h ok ok' fine bad P tl₀ m p tl' :=
  ⟨k.1, lasts_trans k.2.1 l, k.2.2.imp_right (·.tally l)⟩
theorem At.mem (k : At i h ok ok' fine bad P tl₀ m p tl) {m'} (f : ¬ bad → Good ok ok' fine i h m tl → Good ok ok' fine i h m' tl) :
    At i h ok ok' fine bad P tl₀ m' p tl := ⟨k.1, k.2.1, Classical.by_cases .inl fun b => .inr (f b (k.2.2.resolve_left b))⟩
theorem commits (x : X.G.Test) : Leaves (fun r => r.2.1 = p ∧ Lasts tl r.2.2 ∧
    (r.1 ≠ none → ∃ s, r.2.2.seat v.g i = some s ∧ s.m = v.entry X.A x i h)) ((lone oracle rule i h).commits m i v x (p, tl)) := by
  refine leaves_when (fun c => leaves_map (P := fun r => Lasts tl r.2 ∧ ∃ s, r.2.seat v.g i = some s ∧ s.m = v.entry X.A x i h)
    (leaves_via ?_ _) fun _ d => ⟨rfl, d.1, fun _ => d.2⟩) fun _ => ⟨rfl, .refl, fun c => (c rfl).elim⟩
  exact fun _ _ => ⟨lasts_put fun s hs => (nomatch c.2.1.symm.trans hs), _, seat_put .., rfl⟩
theorem passes (g E) : Leaves (fun r => r.2.1 = p ∧ Lasts tl r.2.2) ((lone oracle rule i h).passes i g E (p, tl)) := by
  refine leaves_map (P := fun r => Lasts tl r.2) (leaves_via ?_ _) fun _ d => ⟨rfl, d⟩
  unfold Committing.State.test
  split
  · rename_i x e
    split
    · exact leaves_when (fun _ => leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
        lasts_put fun s hs => by rw [e] at hs; cases hs; rfl) fun _ => Lasts.refl
    · exact Lasts.refl
  · exact Lasts.refl

variable (keep : ∀ y, Soft y → ∀ p, P p → Leaves (fun r => P r.2) (rule y p))
include keep
theorem At.ruled (k : At i h ok ok' fine bad P tl₀ m p tl) {y} (q : Soft y) :
    Leaves (fun r => At i h ok ok' fine bad P tl₀ m r.2.1 r.2.2 ∧ r.2.2 = tl) ((lone oracle rule i h).rules y (p, tl)) :=
  leaves_map (keep y q p k.1) fun _ c => ⟨⟨c, k.2⟩, rfl⟩
theorem At.closes (k : At i h ok ok' fine bad P tl₀ m p tl) (au n) :
    Leaves (Done i h ok ok' fine bad P tl₀) (Engine.closes (lone oracle rule i h) m i au n (p, tl)) := by
  refine leaves_map (P := fun y => At i h ok ok' fine bad P tl₀ m y.1 y.2) ?_ fun _ c => c.mem fun _ g => g.shut _ _
  cases au
  · exact leaves_map (k.ruled keep (y := .closeRun i n) trivial) fun _ c => c.1
  · exact k
theorem At.speaks (k : At i h ok ok' fine bad P tl₀ m p tl) (d : ¬ bad → Pend ok ok' fine i h m tl n v) (last root) :
    Leaves (Done i h ok ok' fine bad P tl₀) (Engine.speaks X.pk (lone oracle rule i h) m i n v last root (p, tl)) := by
  refine leaves_when (c := v.Reveals X.t) (fun q => ?_) fun q => ?_
  · obtain ⟨L, E⟩ := lasts_reveal (tl := tl) (j := i) v.prev root
    refine leaves_bind (P := fun r => r.2.1 = p ∧ Lasts tl r.2.2 ∧ ∀ z, r.1 = some z → ∃ s, tl.seat v.prev i = some s ∧ z.1 = s.m)
      ⟨rfl, L, E⟩ ?_
    rintro ⟨_ | z, p, tl'⟩ ⟨rfl, L, E⟩
    · exact (k.tally L).closes keep _ _
    refine (k.tally L).mem fun b g => g.note ((d b).tally L) (fun u hu => ?_) fun w' hw' => ?_
    · split at hu
      · rename_i c
        cases hu
        exact ⟨rfl, c.1, fun x hx => by rw [check_of_reveals q] at hx; cases hx⟩
      · cases hu
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have c := (g.trail w hw).2.2.2
      split
      · rename_i o
        refine ⟨⟨c.1, fun y hy x hx => ?_⟩, w, hw, rfl, rfl⟩
        obtain ⟨e, s⟩ := ((d b).line w hw o.1 o.2.1).2 o.2.2
        obtain ⟨s₁, a, b⟩ := s x hx
        obtain ⟨s₂, a', b'⟩ := E z rfl
        rw [e, a'] at a
        cases hy; cases a
        exact b'.trans b
      · exact ⟨c, w, hw, rfl, rfl⟩
  · refine leaves_bind (P := fun r => r.2.1 = p ∧ Lasts tl r.2.2 ∧ ((v.check X.t ≠ none → r.1 ≠ none) → Seats r.2.2 i h v)) ?_ ?_
    · rcases c : v.check X.t with _ | x
      · exact ⟨rfl, .refl, fun _ x hx => by rw [c] at hx; cases hx⟩
      · refine leaves_mono (commits x) fun r d => ⟨d.1, d.2.1, fun o x' hx => ?_⟩
        rw [c] at hx; cases hx
        exact d.2.2 (o nofun)
    rintro ⟨y, p, tl'⟩ ⟨rfl, L, E⟩
    refine (k.tally L).mem fun b g => g.note ((d b).tally L) (fun u hu => ?_) fun w hw => ⟨(g.trail w hw).2.2.2, w, hw, rfl, rfl⟩
    split at hu
    · rename_i c
      cases hu
      exact ⟨rfl, c.1, E c.2⟩
    · cases hu
theorem At.replies (k : At i h ok ok' fine bad P tl₀ m p tl) (l : List Reply) (a) :
    Leaves (fun r => At i h ok ok' fine bad P tl₀ m r.2.1 r.2.2 ∧ r.2.2 = tl)
      (l.foldlM (fun s z => (lone oracle rule i h).rules (.reply i n z) s.2) (a, p, tl)) := by
  induction l generalizing a p with
  | nil => exact ⟨k, rfl⟩
  | cons z l ih =>
    rw [List.foldlM_cons]
    refine leaves_bind (k.ruled keep (y := .reply i n z) trivial) ?_
    rintro ⟨a, p', tl'⟩ ⟨k', e''⟩
    obtain rfl : tl = tl' := e''.symm
    exact ih (p := p') k' a
theorem At.takes (k : At i h ok ok' fine bad P tl₀ m p tl) {au} (q : (m.tasks au i)[n]? = some (some u)) (y root) :
    Leaves (Done i h ok ok' fine bad P tl₀) (Engine.takes oracle (fun y => pure (X.H y)) X.pk (lone oracle rule i h) m i n u y root (p, tl)) := by
  refine leaves_then fun g => leaves_when (fun _ => k.closes keep _ _) fun s => ?_
  have t (b : ¬ bad) : X.Takes u (u.keep X.t y) g := ⟨((k.2.2.resolve_left b).tasks au n u q).2.2.2.2.1, keep_keep y, s⟩
  have d (b : ¬ bad) := (k.2.2.resolve_left b).pend q (t b)
  have c (b : ¬ bad) := ((k.2.2.resolve_left b).tasks au n u q).2.1
  obtain ⟨task, view, sub, round, g₀, prev, last, seen⟩ := u
  cases task with
  | audit l => exact leaves_when (fun _ => k.closes keep _ _) fun _ => k.speaks keep d _ _
  | run r l =>
    simp only [challenges_eq X.pk (fun _ => rfl), pure_bind]
    refine leaves_when (fun _ => k.closes keep _ _) fun _ => leaves_bind (k.replies keep _ _) ?_
    rintro ⟨z, p', _⟩ ⟨k', rfl⟩
    have k'' := k'.mem fun b o => o.refuses (d b).fine (c b) rfl (t b) (d b).names
    exact leaves_when (fun _ => k''.mem fun _ o => o.shut _ _) fun _ =>
      k''.speaks keep (fun b => ⟨(d b).fine, (d b).grown, (d b).names, (d b).count, (d b).line⟩) _ _
variable {Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
theorem At.starts (k : At i h ok ok' fine bad P tl₀ m p tl) (r l)
    (f : Leaves (fun z => z.1 = .done → ¬ bad → fine ∧ r.attempts.Nodup ∧ ∀ g, Names ok ok' (m.first r l g)) (rule (.start i r) p)) :
    Leaves (Done i h ok ok' fine bad P tl₀)
      (Engine.front up oracle (fun y => pure (X.H y)) X.pk (lone oracle rule i h) (.inr (.start i r l)) (m, p, tl)) := by
  refine leaves_when (fun c => leaves_bind (leaves_both (k.ruled keep (y := .start i r) trivial)
    (leaves_map (P' := fun z => z.1 = .done → ¬ bad → fine ∧ r.attempts.Nodup ∧ ∀ g, Names ok ok' (m.first r l g)) f fun _ d => d)) ?_)
    fun _ => k
  clear k
  rintro ⟨z, p', tl'⟩ ⟨⟨k, -⟩, d⟩
  cases z
  case done =>
    exact leaves_then fun g => (k.mem fun _ o => o.add false).speaks keep (fun b => (k.2.2.resolve_left b).fresh (Sched.run_au rfl)
      (d rfl b).1 (.inl ⟨m, r, l, c.1, (d rfl b).2.1, rfl⟩) ((d rfl b).2.2 g)) _ _
  all_goals exact k
theorem At.audits (k : At i h ok ok' fine bad P tl₀ m p tl) (l)
    (f : ∀ l', Leaves (fun z => z.1 = .done → ∃ x : Local X.Γ, x.MayAudit l') (rule (.audit i l') p)) :
    Leaves (Done i h ok ok' fine bad P tl₀)
      (Engine.front up oracle (fun y => pure (X.H y)) X.pk (lone oracle rule i h) (.inr (.audit i l)) (m, p, tl)) := by
  simp only [Engine.front]
  generalize c : List.mapM (m := Option) _ l = found
  rcases found with _ | _ | ⟨y, ys⟩
  · exact k
  · exact k
  have mem (w) (hw : w ∈ y :: ys) : w ∈ m.ended i := let ⟨_, _, ha⟩ := mem_of_mapM c w hw; List.mem_of_find?_eq_some ha
  refine leaves_bind (leaves_both (k.ruled keep (y := .audit i _) trivial)
    (leaves_map (P' := fun z => z.1 = .done → ∃ x : Local X.Γ, x.MayAudit ((y :: ys).map (·.1))) (f _) fun _ d => d)) ?_
  clear k
  rintro ⟨z, p', tl'⟩ ⟨⟨k, -⟩, d⟩
  cases z
  case done =>
    obtain ⟨_, -, d₂, d₃, d₄⟩ := d rfl
    refine leaves_then fun g => (k.mem fun _ o => o.add true).speaks keep (fun b => ?_) _ _
    have o := k.2.2.resolve_left b
    refine o.fresh rfl (o.ended y (mem y List.mem_cons_self)).1
      (.inr ⟨y, ys, g, rfl, ⟨by simpa using d₂, by rwa [List.map_map] at d₃, fun z hz z' hz' => ?_⟩, fun w hw => (o.ended w (mem w hw)).2.2⟩)
      (names_audit fun w hw => (o.ended w (mem w hw)).2.1)
    exact (d₄ _ (List.mem_map_of_mem hz)).2.1 _ (List.mem_map_of_mem hz')
  all_goals exact k
theorem At.reply (k : At i h ok ok' fine bad P tl₀ m p tl) (au n e root list) : Leaves (Done i h ok ok' fine bad P tl₀)
    (Engine.front up oracle (fun y => pure (X.H y)) X.pk (lone oracle rule i h) (.inr (.reply i au n e root list)) (m, p, tl)) := by
  simp only [Engine.front]
  rcases c : (m.tasks au i)[n]? with _ | _ | u
  · exact k
  · exact k
  refine leaves_when (fun _ => leaves_bind (P := fun r => r.2.1 = p ∧ Lasts tl r.2.2) ?_ ?_) fun _ => k.takes keep c _ _
  · cases list
    exacts [⟨rfl, .refl⟩, passes _ _]
  rintro ⟨z, p, tl'⟩ ⟨rfl, L⟩
  have k := k.tally L
  exact leaves_when (fun _ => k.closes keep _ _) fun _ =>
    leaves_when (fun _ => k.mem fun _ o => o.shut _ _) fun _ => k.takes keep c _ _
/-- The plain asks of one party. -/
def Plain (i : X.G.H) : Robust.Ask X.Γ X.ρ → Prop
  | .approve .. | .closeAttempt .. | .drop .. => True
  | .closeRun j _ | .restart j => j = i
  | _ => False
theorem At.plain (k : At i h ok ok' fine bad P tl₀ m p tl) {y} (q : Plain i y) : Leaves (Done i h ok ok' fine bad P tl₀)
    (Engine.front up oracle (fun y => pure (X.H y)) X.pk (lone oracle rule i h) (.inr (.plain y)) (m, p, tl)) := by
  cases y <;> try exact q.elim
  case closeRun j n => subst q; exact leaves_map ((k.mem fun _ o => o.shut false n).ruled keep (y := .closeRun _ n) trivial) fun _ d => d.1
  case restart j => subst q; exact leaves_map ((k.mem fun _ _ => .restart m).ruled keep (y := .restart _) trivial) fun _ d => d.1
  all_goals exact leaves_map (k.ruled keep (by trivial)) fun _ d => d.1
end ExactSeeds.Robust.Join.Proof.Acc.One
