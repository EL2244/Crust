import MoulinHelped.Sealed.OnBytes.Ids.Proof.Still
/-! # A step of the books starts the runs of one new identifier at most -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Spend
open MoulinHelped.Sessions (leads types)
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.Core (Under)
variable {G : Setup} {V α β γ : Type} {D : Form G V}

theorem lvia {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact lbind (lany (r x)) fun y _ => ih y (h y)
theorem padded_keeps (a : OnlineRun G) (f x) (s : State G) : Leaves (fun y => y.2.runs = s.runs ∧ y.2.attemptsSpent = s.attemptsSpent) (State.padded a f x s) := by
  unfold State.padded; dsimp only; split
  exacts [lbind (lany _) fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
theorem plain_real : Plain (G := G) realHooks (modeProbed realHooks fun _ _ _ => pure 0) :=
  ⟨⟨id, fun _ _ _ => rfl, padded_keeps⟩, rfl, rfl, fun _ _ => lall _ fun _ => rfl, fun _ _ _ => lall _ fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem plain_fed (u : Shelf G) (o) : Plain (lowHooks G) (fed false u o) := by
  refine ⟨⟨fun h => lvia h _, fun _ _ _ => rfl, fun a f x s => lvia (padded_keeps a f x s) _⟩, rfl, rfl, fun w s => ?_, fun w a s => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · show Leaves _ (o.elim _ _)
    cases o <;> exact lall _ fun _ => rfl
  · show Leaves _ (Option.elim (o.filter _) _ _)
    cases o.filter _ <;> exact lall _ fun _ => rfl
/-- Each end of the calls p over the game meets P. -/
def Over (p : Calls G α) (σ : Under G) (P : α → Under G → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p.serve (lazyHost false) σ)
theorem Over.bind {p : Calls G α} {f : α → Calls G β} {σ P P'} (h : Over p σ P) (hf : ∀ a σ, P a σ → Over (f a) σ P') : Over (p >>= f) σ P' := by
  unfold Over; rw [Sessions.serve_bind']; exact lbind h fun r u => hf r.1 r.2 u
theorem Over.mono {p : Calls G α} {σ} {P P' : α → Under G → Prop} (h : Over p σ P) (u : ∀ a σ, P a σ → P' a σ) : Over p σ P' := lmono h fun r => u r.1 r.2
variable (hG : G.Ok)
include hG
theorem over_ask (x : Call G) (σ : Under G) (h : Within σ.1) : Leaves (fun r => Within r.2.1 ∧
    (seats r.2.1.1 = seats σ.1.1 ∨ ∃ j t o, x = .inl (.start j t, o) ∧ seats r.2.1.1 = seats σ.1.1 ++ [(j, t)])) (lazyHost false x σ) := by
  rcases x with ⟨x, o⟩ | x
  · exact lmap (host_within hG (plain_fed σ.2 o) x σ.1 h) fun r u => ⟨u.1, u.2.imp_right fun ⟨j, t, e, v⟩ => ⟨j, t, o, by rw [← e], v⟩⟩
  · exact lall _ fun _ => ⟨h, .inl rfl⟩
theorem Calm.over {P : α → Prop} {p : Calls G α} (h : Calm P p) : ∀ σ : Under G, Within σ.1 → Over p σ fun a σ' => P a ∧ Within σ'.1 ∧ seats σ'.1.1 = seats σ.1.1 := by
  induction h with
  | ret h => exact fun σ u => ⟨h, u, rfl⟩
  | draw _ ih => exact fun σ u b => ih b σ u
  | ask n _ ih =>
    refine fun σ u => lbind (over_ask hG _ σ u) fun r v => lmono (ih r.1 r.2 v.1) fun _ y => ⟨y.1, y.2.1, y.2.2.trans ?_⟩
    exact v.2.resolve_right fun ⟨_, _, _, e, _⟩ => n (e ▸ trivial)
/-- The starts for one identifier add a run for some of the listed parties. -/
theorem over_starts (t : Task G) (b : Books D) : ∀ (l : List (Party G)) (σ : Under G), Within σ.1 →
    Over ((l.mapM fun j => (liftM (do
      let c ← move .look; let _ ← move (.start j t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G (Party G × (ℕ ⊕ ℕ))) : Act D _)).run b) σ
      fun r σ' => r.2 = b ∧ Within σ'.1 ∧ ∃ new : List (Party G), new.Sublist l ∧ seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t)
  | [], σ, h => ⟨rfl, h, [], .slnil, by simp⟩
  | j :: l, σ, h => by
    rw [List.mapM_cons, StateT.run_bind]
    have look (σ : Under G) (h : Within σ.1) := (show Calm (fun _ => True) (move (G := G) .look) from .ask id fun _ => .ret trivial).over hG σ h
    refine Over.bind (P := fun r σ' => r.2 = b ∧ Within σ'.1 ∧ ∃ new : List (Party G), new.Sublist [j] ∧ seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t)) ?_
      fun r σ₁ ⟨e, u, n₁, s₁, e₁⟩ => ?_
    · refine Over.bind (P := fun _ σ' => Within σ'.1 ∧ ∃ new : List (Party G), new.Sublist [j] ∧ seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t)) ?_
        fun _ _ u => ⟨rfl, u⟩
      refine Over.bind (look σ h) fun _ σ₁ u₁ => ?_
      refine Over.bind (P := fun _ σ' => Within σ'.1 ∧ ∃ new : List (Party G), new.Sublist [j] ∧ seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t)) ?_ fun _ σ₂ u₂ => ?_
      · refine lbind (over_ask hG _ σ₁ u₁.2.1) fun r v => ⟨v.1, ?_⟩
        rcases v.2 with v | ⟨_, _, _, ⟨⟩, v⟩
        exacts [⟨[], List.nil_sublist _, by simp [v, u₁.2.2]⟩, ⟨[j], .refl _, by simp [v, u₁.2.2]⟩]
      · exact Over.bind (look σ₂ u₂.1) fun _ σ₃ u₃ => ⟨u₃.2.1, u₃.2.2 ▸ u₂.2⟩
    · rw [StateT.run_bind, e]
      exact Over.bind (over_starts t b l σ₁ u) fun r σ₂ ⟨e, u, n₂, s₂, e₂⟩ => ⟨e, u, n₁ ++ n₂, s₁.append s₂, by rw [e₂, e₁]; simp⟩
omit hG in
theorem grew {w w' : World G} {t : Task G} {s : Finset (Party G)} {new : List (Party G)} (h : new.Sublist (honest s)) (e : seats w' = seats w ++ new.map (·, t)) :
    leads w' ≤ leads w + 1 ∧ signerRuns w' ≤ signerRuns w + 1 ∧ w'.runs.length ≤ w.runs.length + G.n := by
  have nd : new.Nodup := (sort_nodup ..).sublist h
  refine ⟨?_, ?_, ?_⟩
  · rw [leads_seats, leads_seats, e, List.countP_append, List.countP_map, List.countP_eq_length_filter (l := new), ← List.toFinset_card_of_nodup (nd.filter _)]
    refine Nat.add_le_add_left (card_le_one.2 fun a ha b hb => ?_) _
    have lead {a} (h : a ∈ (new.filter ((fun x : Party G × Task G => decide (x.2.IsLeader x.1 ∧ x.2.cap.1 = 1)) ∘ (·, t))).toFinset) : t.IsLeader a :=
      (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 h)).2).1
    exact Option.some.inj ((lead ha).symm.trans (lead hb))
  · rw [signerRuns, signerRuns, e, List.countP_append, List.countP_map, List.countP_eq_length_filter (l := new), ← List.toFinset_card_of_nodup (nd.filter _)]
    refine Nat.add_le_add_left (card_le_one.2 fun a ha b hb => ?_) _
    have lead {a} (h : a ∈ (new.filter ((fun x : Party G × Task G => decide (Lead x)) ∘ (·, t))).toFinset) : t.afterCommit.IsSpender a :=
      (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 h)).2).1
    exact Option.some.inj ((lead ha).symm.trans (lead hb))
  · have := congrArg List.length e
    have := nd.length_le_card
    simp only [seats, List.length_map, List.length_append, Fintype.card_fin] at *; omega
/-- The identifiers and the runs stay, or the identifier o is new, with one more batch at most. -/
def Next (o : Option Dig) (b : Books D) (σ : Under G) (b' : Books D) (σ' : Under G) : Prop := Within σ'.1 ∧
  (b'.roots = b.roots ∧ seats σ'.1.1 = seats σ.1.1 ∨ ∃ rid ∈ o, b.roots.lookup rid = none ∧ (∃ x, b'.roots = (rid, x) :: b.roots) ∧
    leads σ'.1.1 ≤ leads σ.1.1 + 1 ∧ signerRuns σ'.1.1 ≤ signerRuns σ.1.1 + 1 ∧ σ'.1.1.runs.length ≤ σ.1.1.runs.length + G.n)
omit hG in
theorem Next.after {o} {b b₁ b₂ : Books D} {σ σ₁ σ₂ : Under G} (h : Next o b₁ σ₁ b₂ σ₂) (hb : b₁.roots = b.roots) (e : seats σ₁.1.1 = seats σ.1.1) : Next o b σ b₂ σ₂ := by
  have l : σ₁.1.1.runs.length = σ.1.1.runs.length := by simpa only [seats, List.length_map] using congrArg List.length e
  unfold Next at h ⊢
  rwa [leads_seats σ.1.1, signerRuns.eq_1 σ.1.1, ← e, ← leads_seats, ← signerRuns.eq_1, ← hb, ← l]
theorem Still.over {p : Act D α} {b : Books D} (h : Still b.roots p) (σ : Under G) (u : Within σ.1) (o) : Over (p.run b) σ fun r σ' => Next o b σ r.2 σ' :=
  ((h.1 b rfl).over hG σ u).mono fun _ _ v => ⟨v.2.1, .inl ⟨v.1, v.2.2⟩⟩
/-- A step that is still keeps what the step before it gave. -/
theorem Next.still {o} {b b' : Books D} {σ σ' : Under G} (h : Next o b σ b' σ') {p : Act D α} (s : Still b'.roots p) :
    Over (p.run b') σ' fun r σ'' => Next o b σ r.2 σ'' :=
  ((s.1 b' rfl).over hG σ' h.1).mono fun _ σ'' v => ⟨v.2.1, h.2.imp (fun u => ⟨v.1.trans u.1, v.2.2.trans u.2⟩) fun ⟨rid, m, a, x, l, l', n⟩ =>
    ⟨rid, m, a, v.1 ▸ x, by rwa [leads_seats σ''.1.1, v.2.2, ← leads_seats], by rwa [signerRuns.eq_1 σ''.1.1, v.2.2], by
      have := congrArg List.length v.2.2; simp only [seats, List.length_map] at this; omega⟩⟩
theorem over_dealing (i) (a : Proc G) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((dealing i a).run b) σ fun r σ' => Next (some a.rid) b σ r.2 σ' := by
  unfold dealing
  change Over (StateT.run (if (b.roots.lookup a.rid).isNone then _ else _) b) σ _
  split
  on_goal 1 =>
    rename_i c
    rw [StateT.run_bind]
    refine Over.bind (over_starts hG a.t b _ σ h) fun r σ₁ ⟨e, u, new, s, e₁⟩ => ?_
    rw [e]
    refine Next.still hG (b' := { b with roots := _ :: b.roots }) ⟨u, .inr ⟨_, rfl, Option.isNone_iff_eq_none.1 c, ⟨_, rfl⟩, grew s e₁⟩⟩ ?_
  on_goal 2 => refine Still.over hG ?_ σ h _
  all_goals repeat' first
    | with_reducible exact Still.pure _ | with_reducible exact still_setBase _ _ _
    | with_reducible refine Still.get fun _ _ => ?_ | (with_reducible refine Still.set ?_; assumption) | (with_reducible refine Still.modify fun _ => ?_; rfl)
    | with_reducible refine Still.lift ?_ | with_reducible refine Still.bind ?_ fun _ => ?_ | with_reducible refine Still.map _ ?_
    | with_reducible refine Still.elim _ ?_ fun _ => ?_ | with_reducible refine Still.mapM (fun _ => ?_) _ | with_reducible refine Still.loop (fun _ _ => ?_) _ _
    | with_reducible exact Free.pure _ | with_reducible exact free_aid _ | with_reducible exact free_cell _ | with_reducible exact free_online _ _
    | with_reducible exact free_reply _ _ _ _ | with_reducible exact free_abort _ _ | with_reducible exact free_late
    | with_reducible exact free_mark _ _ _ _ _ | with_reducible exact free_echo _ _ _ _ _ | with_reducible exact free_runKey _ _ _ _
    | with_reducible exact free_sum _ _ _ _ _ | with_reducible exact free_pad _ _ _ _ _ | with_reducible exact free_known _ _ _ _ | with_reducible exact free_owed _ _ _
    | with_reducible refine Free.bind ?_ fun _ => ?_ | with_reducible refine Free.map _ ?_ | with_reducible refine Free.elim _ ?_ fun _ => ?_
    | with_reducible refine Free.each fun _ => ?_ | with_reducible refine Free.mapM (fun _ => ?_) _
    | split | dsimp only
omit hG in
theorem give_names (d : Desk G V) (i l p nonces list) : Leaves (fun r => ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.1 = .deal b u v) → r.1.2.map (·.2.1) = some a'.rid)
    (d.give i D l p (.first nonces list)) := by
  unfold Desk.give
  split
  swap; · exact fun _ _ => nofun
  next a _ =>
  refine lbind (P := fun y => ∀ z ∈ y, (∃ b u v, z.1 = .deal b u v) → z.2.depth ≠ 0) ?_ fun y u => ?_
  · unfold Proc.take
    split
    · exact nofun
    dsimp only; split
    swap; · exact nofun
    refine lbind (lany _) fun _ _ => ?_
    split
    · rintro _ ⟨⟩; exact nofun
    refine lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => lbind (P := fun y => (∃ b, y.1.1 = .sent b) → y.2.batch.isSome) ?_ fun y v =>
      lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => ?_
    · refine lbind (P := fun y => (∃ b, y.1.1 = .sent b) → y.2.batch.isSome) (lvia ?_ _) fun y v => ?_
      · show Leaves _ (Sessions.begin ..)
        unfold Sessions.begin; split_ifs
        · refine lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => ?_
          exact fun _ => rfl
        · exact nofun
      · dsimp only
        repeat' split
        all_goals exact lbind (lany _) fun _ _ => v
    · rintro _ ⟨⟩ c
      have : y.2.batch.isSome := v (by revert c; rcases y.1.1 with _ | b | _ | _ <;> first | exact fun _ => ⟨b, rfl⟩ | exact nofun)
      simp [Proc.depth, this]
  · split
    swap; · exact fun _ _ => nofun
    next w b =>
    intro a' m c
    have := u _ rfl c
    simp only [update_self, Option.mem_def, Option.some.injEq] at m
    simp [this, ← m]
theorem over_giving (i x) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((giving i x).run b) σ fun r σ' => Next (r.1.2.map (·.2.1)) b σ r.2 σ' := by
  rw [giving_run]
  have named : Leaves (fun r => ∀ p u v, x = .inr (.give p (.first u v)) → ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.1 = .deal b u v) → r.1.2.map (·.2.1) = some a'.rid)
      ((mendedDesk b i).step i D (b.kept.map fun z => (z.1, z.2, 0)) x) := by
    by_cases c : ∃ p u v, x = .inr (.give p (.first u v))
    · obtain ⟨p, u, v, rfl⟩ := c
      exact lmono (give_names _ i _ p u v) fun _ y _ _ _ e => by cases e; exact y
    · exact lmono (lany _) fun _ _ p u v e => (c ⟨p, u, v, e⟩).elim
  refine Over.bind ((Calm.via named (free_mock b i)).over hG σ h) fun y σ₁ ⟨n, u, e⟩ => ?_
  have base (o) : Next o b σ { b with desk := update b.desk i y.2 } σ₁ := ⟨u, .inl ⟨rfl, e⟩⟩
  unfold afterShadow
  split
  swap; · exact base _
  split
  swap; · exact base _
  next a a' _ ha' =>
  rw [StateT.run_map, map_eq_pure_bind]
  refine Over.bind (P := fun r σ' => Next (y.1.2.map (·.2.1)) b σ r.2 σ') ?_ fun _ _ v => by exact v
  obtain ⟨⟨w, o⟩, d⟩ := y
  dsimp only at n ⊢
  unfold truly; split
  · rw [n _ _ _ rfl a' ha' ⟨_, _, _, rfl⟩, StateT.run_bind]
    refine Over.bind (over_dealing hG i a' _ σ₁ u) fun r σ₂ v => Next.still hG (v.after rfl e) ?_
    exact .bind (.modify fun _ => rfl) fun _ => .pure _
  · exact Next.still hG (base _) (still_sealing ..)
  · exact Next.still hG (base _) (still_stopping ..)
  · exact Next.still hG (base _) (.map _ (still_tagged ..))
  · exact Next.still hG (base _) (still_speaking ..)
  · exact Next.still hG (base _) (still_summing ..)
  · exact Next.still hG (base _) (still_summing ..)
  · exact base _
theorem over_stepping (i x) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((stepping i x).run b) σ fun r σ' => Next (r.1.2.map (·.2.1)) b σ r.2 σ' := by
  rcases step_cases' (D := D) i x with ⟨p, y, rfl⟩ | ⟨-, e⟩
  swap; · exact e ▸ over_giving hG i x b σ h
  rw [feed_run]
  refine Over.bind ((Calm.via (lany _) (free_mock b i)).over hG σ h) fun x σ₁ ⟨_, u, e⟩ => ?_
  rw [map_eq_pure_bind]
  refine Over.bind (over_giving hG i _ b σ₁ u) fun r σ₂ v => ?_
  show Next _ b σ (if _ then _ else _) σ₂
  split <;> exact v.after rfl e
end MoulinHelped.Sealed.OnBytes.Ids
