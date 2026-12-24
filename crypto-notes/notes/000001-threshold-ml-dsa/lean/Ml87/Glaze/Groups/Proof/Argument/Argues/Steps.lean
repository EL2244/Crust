import Ml87.Glaze.Groups.Proof.Argument.Argues.Shapes
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Steps` for keys on small groups.
/-! # Each step makes allowed uses alone, and keeps the invariants -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {o : Own} {n : Noted Γ} {id : Sid} {run : ℕ}
  {C : Finset (Party Γ.ρ)} {cap : ℕ} {f : S.State → Sid → Option (Order Γ)} {z : S.State} {strict : Prop}
attribute [local irreducible] owed

/-- What is fixed for a run. -/
structure Base (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (f : S.State → Sid → Option (Order Γ)) : Prop where
  (tame : g.Tame) (low : ∀ B : Order Γ, 2 ≤ B.K) (high : ∀ B : Order Γ, B.K ≤ 306) (few : Γ.ρ.N ≤ 25) (orders : Orders C f)
variable (g C cap i f k run strict) in
/-- The claim on a step: all calls are ready, and the invariants hold at the end unless Link failed. -/
def Steps (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (G : Ghost S) (p : Asks Γ (Said₂ Γ × State₂ Γ)) (G₀ : Ghost S) : Prop :=
  Wp (Ready C cap i) (Goes C i strict) p G₀ fun r G' => After g cap i f k run x s G.2.2 r G' ∨ ¬ strict ∧ Failed g x s r.1
theorem After.same {x r} (h : Sound i k r.2 o n) (sz : Sized f z n) (pays : owed r.2.2 ≤ owed s.2)
    (sh : ∀ t, Shadow s t → Shadow r.2 (track g i S k run x r.1 t)) (al : ¬ Failed g x s r.1) : After g cap i f k run x s n r (z, o, n) :=
  ⟨h, sz, .refl _, .inl rfl, by dsimp only; omega, sh, al⟩
theorem alive {x y} (h : ∀ id secrets, x ≠ .inr (.link id secrets)) : ¬ Failed g x s y := fun ⟨_, _, _, e, _⟩ => h _ _ e
theorem wp_ses {α : Type} (base : Base g C f) (sz : Sized f z n) {x : Run Γ} (hx : ∀ r, sized o.1 x r = o.1) {F : x.Ans → α} {P}
    (h : ∀ r z', Sized f z' n → P (F r) (z', o, n)) : Wp (Ready C cap i) (Goes C i strict) (F <$> ses x) (z, o, n) P :=
  ⟨trivial, fun r ⟨z', _⟩ ⟨m, e⟩ => by
    obtain rfl : _ = _ := e
    rw [hx]; exact h r z' (sz.move (base.orders.own i x z _ m))⟩
theorem owed_le {p q : Round Γ} (e : s.2 id = some p) (h : q.step ≠ 1 ∨ due (some q) = due (some p)) : owed (update s.2 id (some q)) ≤ owed s.2 := by
  have := owed_update (id := id) s.2 (some q)
  obtain h | h := h
  · rw [show due (some q) = 0 from if_neg h] at this; omega
  · rw [e, h] at this; omega
/-- The inputs on which a step may call session or board. -/
def Special : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inl _ | .inr (.commit ..) | .inr (.reveal ..) | .inr (.score ..) => False
  | _ => True
theorem calm (h : Sound i k s o n) (sz : Sized f z n) {x} (hx : ¬ Special x) : Quiet (fun r => After g cap i f k run x s n r (z, o, n)) (stepAt g i run x s) := by
  rw [step_eq]
  rcases x with t | x
  · exact (plain_command h t).map fun r hr => .same hr.1 sz (by rw [hr.2.1]) hr.2.2 (alive nofun)
  cases x <;> try exact (hx trivial).elim
  · exact (plain_commit h _).map fun r hr => .same hr.1 sz (by rw [hr.2.1]) hr.2.2 (alive nofun)
  · exact (plain_reveal h _ _).map fun r hr => .same hr.1 sz (by rw [hr.2.1]) hr.2.2 (alive nofun)
  · exact (plain_score h _ _).map fun r hr => .same hr.1 sz (by rw [hr.2.1]) hr.2.2 (alive nofun)

theorem entries_shape {v : Vault Γ} {T B} {d : Draws Γ B} (hd : d ∈ (entries i v T B).support) (pos : 0 < B.size) :
    d.kappa = Γ.Δ.shape B.row (Γ.Δ.rest v.key T i) := by
  have : d ⟨0, pos⟩ ∈ (listed (Γ.Δ.shape B.row (Γ.Δ.rest v.key T i))).support := by
    rw [PMF.mem_support_iff, entries, each_apply] at hd
    exact prod_ne_zero_iff.1 hd _ (mem_univ _)
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
  obtain ⟨j, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  simp only [Draws.kappa, Draws.at, padWith, dif_pos pos, (PMF.mem_support_pure_iff ..).1 h, Option.map_some, Option.elim_some]
theorem track_refused {T B} (ht : Shadow s t) : track g i S k run (.inr (.list id T B)) (.inner .refused) t = t := by
  have : ledgerAt g i S k run (.inr (.join id T B)) (.inner .refused) t = t.1.2.1 := by
    rw [ht.ledgerAt, control, ht.ledger]; split <;> rfl
  exact congrArg (fun l => ((t.1.1, l, t.1.2.2), t.2)) this
theorem Sound.join {o' n' p T B} {v : Vault Γ} (h : Sound i k s o n) (new : s.1.2.1.pools id = none) (none : s.2 id = none)
    (ho : ∀ id' ≠ id, o'.1 id' = o.1 id' ∧ o'.2 id' = o.2 id') (a : Rises n n') (hc : n'.committed = insert (id, i) n.committed) (hp : n'.proved = n.proved)
    (hv : v.key = s.1.2.2.key) (pl : Placed i id p o' n') (set : T = p.set) (order : B = p.order) :
    Sound i k ((Arguing.holds s id { set := T, order := B } v).1, update s.2 id (some p)) o' n' := by
  refine ⟨h.key, hv ▸ h.short, fun id' q e => ?_, fun id' y e => ?_, fun id' c => ?_, fun id' j c => ?_, fun id' c => ?_⟩ <;> by_cases e' : id' = id
  · subst e'; exact Option.some_inj.1 ((update_self id' _ s.2).symm.trans e) ▸ pl
  · have b := (h.round id' q ((update_of_ne e' ..).symm.trans e)).grow a
    exact ⟨b.1, (ho _ e').1.trans b.2, ⟨(ho _ e').2.trans b.3.1, b.3.2⟩, b.4, b.5, b.6, b.7, b.8⟩
  · subst e'; obtain rfl := Option.some_inj.1 ((update_self id' _ s.1.2.1.pools).symm.trans e)
    exact ⟨p, update_self .., set, order, fun x => (x rfl).elim, fun _ x => (x rfl).elim, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun⟩
  · simpa [update_of_ne e'] using h.held id' y ((update_of_ne e' ..).symm.trans e)
  · subst e'; simp [Arguing.holds]
  · simpa [Arguing.holds, update_of_ne e'] using h.committed id' ((hc ▸ c :).resolve_left fun e => e' (Prod.mk.inj e).1)
  · subst e'; obtain ⟨y, e, -⟩ := h.proved id' j (hp ▸ c); cases new.symm.trans e
  · simpa [Arguing.holds, update_of_ne e'] using h.proved id' j (hp ▸ c)
  · subst e'; obtain ⟨y, e, -⟩ := h.tied id' (hp ▸ c); cases none.symm.trans e
  · simpa [update_of_ne e'] using h.tied id' (hp ▸ c)
theorem step_join (base : Base g C f) (hi : i ∉ C) (h : Sound i k s o n) (sz : Sized f z n) {T B} (room : Room cap i (.inr (.list id T B)) s n) :
    Steps g k i run C cap f strict (.inr (.list id T B)) s (z, o, n) (stepAt g i run (.inr (.list id T B)) s) (z, o, n) := by
  have still {z' o'} (h : Sound i k s o' n) (sz : Sized f z' n) : After g cap i f k run (.inr (.list id T B)) s n (.inner .refused, s) (z', o', n) :=
    .same h sz le_rfl (fun t ht => (track_refused ht).symm ▸ ht) (alive nofun)
  by_cases m : Joins i s id T B
  swap; · rw [join_still m]; exact .inl (still h sz)
  rw [join_form m]
  refine ⟨trivial, fun c ⟨z', _⟩ ⟨hc, e⟩ => ?_⟩
  obtain rfl : _ = _ := e
  have sz' : Sized f z' n := sz.move (base.orders.own i _ z _ hc)
  rcases c with _ | c
  · exact .inl (still h sz')
  have tk : f z' id = some B.bare := base.orders.take i id T _ z hi _ hc nofun
  have fresh : (id, i) ∉ n.committed := fun x => h.committed id x m.2.1
  have none : s.2 id = none := Option.eq_none_iff_forall_ne_some.2 fun p e => fresh (h.round id p e).committed
  have one : ∀ K ∈ n.size id, K = B.K := fun K e => by
    obtain ⟨B', e₁, rfl⟩ := sz' id K e; rw [Option.some_inj.1 (e₁.symm.trans tk)]; rfl
  have le : B.blocks + 1 ≤ B.size := by
    have := base.low B; have : B.blocks ≠ 0 := fun e => m.1 (.inl e)
    calc B.blocks + 1 ≤ B.blocks * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (base.low B)
  have cap' := room.1 _ _ _ rfl fresh
  intro d hd ν _
  have κ : Short d.kappa := entries_shape hd (by omega) ▸ h.short T B.row (not_not.1 fun c => m.1 (.inr (.inl c))) m.2.2.2 m.2.2.1
  have K : sized o.1 (.take id T B.bare) (some c) = update o.1 id B.K := rfl
  have lo := base.low B; have hi' := base.high B
  refine ⟨?_, fun x G' e a _ => .inl ?_⟩
  · simp only [Ready, K, update_self]; exact ⟨hi, fresh, by omega, by omega, by omega, one, κ⟩
  subst e
  simp only [K, update_self, Noted.after]
  have keep (id' K') (e : n.size id' = some K') : update n.size id (some B.K) id' = some K' := by
    by_cases e' : id' = id
    · subst e'; rw [update_self, one K' e]
    · rwa [update_of_ne e']
  refine ⟨h.join m.2.1 none (fun _ e => ⟨update_of_ne e .., update_of_ne e ..⟩) ⟨keep, Set.subset_insert .., subset_rfl⟩ rfl rfl rfl
      ⟨rfl, update_self .., ⟨update_self .., κ⟩, update_self .., Set.mem_insert .., m.2.2.1, le_rfl, nofun⟩ rfl rfl, fun id' K' e => ?_,
    ⟨⟨keep, Set.subset_insert .., subset_rfl⟩, fun l hl => ⟨fun id' x => x.resolve_left fun e => hl (Prod.mk.inj e).2, fun _ _ _ h => h⟩⟩,
    .inr ⟨id, T, B, rfl, fresh, Set.mem_insert .., by dsimp only; omega, by dsimp only; omega⟩, ?_, fun t ht => ?_, alive nofun⟩
  · by_cases e' : id' = id
    · subst e'; exact ⟨_, tk, Option.some_inj.1 ((update_self id' _ n.size).symm.trans e)⟩
    · exact sz' id' K' ((update_of_ne e' ..).symm.trans e)
  · have : owed (update s.2 id _) + due (s.2 id) = owed s.2 + (B.blocks + 1) :=
      owed_update s.2 (some (entered g i id (opened g i s.1.2.2.pair id T B c) d.kappa ν x a))
    rw [none] at this
    simp only [joined, due, Option.elim_none] at this ⊢; omega
  · have l (y) : ledgerAt g i S k run (.inr (.join id T B)) (.listed y) t = (holds s id { set := T, order := B } s.1.2.2).1.2.1 := by
      rw [ht.ledgerAt, control, if_pos m.2]; rfl
    refine ⟨ht.key, l _, (Shadow.turn (r := update t.2 id (some _)) ht (fun id' n => update_of_ne n ..) (by rw [update_self]; rfl)).rounds⟩
theorem step_toss (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) {lines} (room : Room cap i (.inr (.toss id lines)) s n) :
    Steps g k i run C cap f strict (.inr (.toss id lines)) s (z, o, n) (stepAt g i run (.inr (.toss id lines)) s) (z, o, n) := by
  by_cases m : ∃ p, s.2 id = some p ∧ Tosses i p lines
  swap; · rw [toss_still fun p e c => m ⟨p, e, c⟩]; exact .inl (.same h sz le_rfl (fun t ht => ht) (alive nofun))
  obtain ⟨p, e, m⟩ := m
  have pl := h.round id p e
  have dues : due (s.2 id) = p.order.blocks + 1 := by rw [e]; exact if_pos m.1
  have ow := due_le (id := id) s.2
  have few := base.few; have lo := base.low p.order; have hi := base.high p.order; have rm := room.2
  rw [toss_form e m]
  refine (Wp.each (I := fun j G' => ∃ n', G' = (z, o, n') ∧ n'.size = n.size ∧ n.accepted ⊆ n'.accepted ∧ n'.committed = n.committed ∧
    n'.proved = n.proved ∧ n'.count = n.count ∧ n'.seen ≤ n.seen + j * (p.order.blocks + 1) ∧ ∀ l ∈ p.set, l.val < j → (id, l, lines l) ∈ n'.accepted) ?loop
    ⟨n, rfl, rfl, subset_rfl, rfl, rfl, rfl, by simp, nofun⟩).bind ?rest
  case loop =>
    rintro l _ ⟨n', rfl, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
    have step : (l.val + 1) * (p.order.blocks + 1) ≤ 25 * (p.order.blocks + 1) := Nat.mul_le_mul_right _ (by have := l.2; omega)
    rw [add_mul] at step
    split
    · have len := m.2.2 l ‹_›
      refine ⟨?_, fun _ G'' e' => ?_⟩
      · simp only [Ready, pl.length]
        exact ⟨by omega, by omega, by omega, fun K e => Option.some_inj.1 ((a₃ ▸ e :).symm.trans pl.size)⟩
      subst e'
      refine ⟨_, rfl, ?_, a₄.trans (Set.subset_insert ..), a₅, a₆, a₇, ?_, fun l' hl lt => ?_⟩
      · simp only [Noted.after, a₃, pl.length, ← pl.size, update_eq_self]
      · simp only [Noted.after, add_mul]; omega
      · by_cases e' : l' = l
        · exact .inl (by rw [e'])
        · exact .inr (a₉ l' hl (by have := Fin.val_ne_of_ne e'; omega))
    · refine ⟨_, rfl, a₃, a₄, a₅, a₆, a₇, by simp only [add_mul]; omega, fun l' hl lt => a₉ l' hl ?_⟩
      have : l'.val ≠ l.val := Fin.val_ne_of_ne fun e' => ‹¬ _› (e' ▸ hl)
      omega
  case rest =>
    rintro _ _ ⟨n', rfl, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
    have up : Rises n n' := ⟨fun _ _ e => a₃ ▸ e, a₅.ge, a₄⟩
    have pl' := pl.grow up
    refine wp_ses base (n := n') (fun id K e => sz id K (a₃ ▸ e)) (fun _ => rfl) fun _ z' sz' => .inl ⟨h.turn e up a₅ (.inl a₆)
      ⟨pl.early, pl.length, pl.key, pl'.size, pl'.committed, pl.member, by simp, fun _ => ⟨m.2.1, fun l hl => ⟨a₉ l hl l.2, m.2.2 l hl⟩⟩⟩ rfl rfl
      (by simp [m.1]) (by simp [m.1]), sz', ⟨up, fun _ _ => ⟨fun _ c => a₅ ▸ c, fun _ _ _ c => a₆ ▸ c⟩⟩, .inl a₇, ?_, fun t ht => ?_, alive nofun⟩
    · have : owed (update s.2 id (some { p with step := 2, lines })) + due (s.2 id) = owed s.2 + 0 := owed_update ..
      have := Nat.mul_le_mul_right (p.order.blocks + 1) few
      dsimp only; omega
    · obtain ⟨q, e', f⟩ := ht.of e
      refine ht.turn (fun id' n => update_of_ne n ..) ?_
      show (update t.2 id _ id).map face = _
      simp [e', face, face_eq f]
theorem Placed.later {p q : Round Γ} (h : Placed i id p o n) (two : 2 ≤ p.step) (up : p.step ≤ q.step)
    (e : (q.late, q.order, q.κ, q.ν, q.set, q.lines, q.own) = (p.late, p.order, p.κ, p.ν, p.set, p.lines, p.own)) : Placed i id q o n := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
  exact ⟨e₁ ▸ h.early, e₂ ▸ h.length, e₃ ▸ e₄ ▸ h.key, e₂ ▸ h.size, h.committed, e₅ ▸ h.member, by omega, fun _ => e₂ ▸ e₅ ▸ e₆ ▸ e₇ ▸ h.lines two⟩
theorem step_link (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) {secrets} :
    Steps g k i run C cap f strict (.inr (.link id secrets)) s (z, o, n) (stepAt g i run (.inr (.link id secrets)) s) (z, o, n) := by
  by_cases m : ∃ p, s.2 id = some p ∧ Opens g id p secrets
  swap
  · rw [link_still fun p e c => m ⟨p, e, c⟩]
    exact .inl (.same h sz le_rfl (fun t ht => ht) fun ⟨_, _, p, e, a, b, _⟩ => by cases e; exact m ⟨p, a, b⟩)
  obtain ⟨p, e, m⟩ := m
  have pl := h.round id p e
  have two := m.1
  rw [link_form e m]
  refine ⟨⟨⟨pl.committed, fun c => ?_⟩, _, pl.key.1, pl.key.2, rfl⟩, fun ok G' ⟨a, e'⟩ => ?_⟩
  · obtain ⟨q, e', l⟩ := h.tied id c
    obtain rfl := Option.some_inj.1 (e.symm.trans e'); omega
  subst e'
  cases ok
  · exact .inr ⟨fun c => Bool.noConfusion (a c), id, secrets, p, rfl, e, m, rfl⟩
  have up : Rises n { n with proved := insert (.key, id, i, 0) n.proved } := ⟨fun _ _ h => h, subset_rfl, subset_rfl⟩
  refine wp_ses base (n := { n with proved := insert (.key, id, i, 0) n.proved }) sz (fun _ => rfl) fun _ z' sz' => .inl ⟨h.turn e up rfl (.inr ⟨le_rfl, rfl⟩)
    ((pl.grow up).later two.ge (by simp [linked, two]) rfl) rfl rfl (by simp [linked, two]) (by omega), sz',
    ⟨up, fun l hl => ⟨fun _ c => c, fun _ _ _ c => c.resolve_left fun e => hl (congrArg (·.2.2.1) e)⟩⟩, .inl rfl, ?_, fun t ht => ?_, fun ⟨_, _, _, _, _, _, e⟩ => nomatch e⟩
  · have := owed_le (q := linked g s.1.1 i id p secrets) e (.inl (by simp [linked]))
    dsimp only; omega
  · obtain ⟨q, e', f⟩ := ht.of e
    simp only [track, In₂.inner, Option.elim_none, follow, e', Option.elim_some, eval_bind, move₂, onPool, eval_call, asMoves, eval_pure, Option.map_some]
    refine ht.turn (fun id' n => update_of_ne n ..) ?_
    obtain ⟨f₁, f₂, f₃, f₄, -, -, -, f₈, -⟩ := face_eq f
    simp only [update_self, Option.map_some, face, linked, f₃, f₈]; rw [f₁, f₂, f₄, h.key]
theorem mem_before {T : Finset (Party Γ.ρ)} {l} (h : l ∈ before T i) : l ∈ T := (mem_filter.1 h).1
theorem wp_asking {T marked} {G : Ghost S} {q : Party Γ.ρ → Asks Γ Bool}
    (h : ∀ l ∈ T, Wp (Ready C cap i) (Goes C i strict) (q l) G fun _ G' => G' = G) :
    Wp (Ready C cap i) (Goes C i strict) (asking T q marked) G fun _ G' => G' = G :=
  Wp.each (I := fun _ G' => G' = G) (fun l G' e => by
    subst e; split
    · dsimp only; split; exacts [rfl, h l ‹_›]
    · rfl) rfl
theorem step_check (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) {links ties marked} :
    Steps g k i run C cap f strict (.inr (.check id links ties marked)) s (z, o, n) (stepAt g i run (.inr (.check id links ties marked)) s) (z, o, n) := by
  have still : After g cap i f k run (.inr (.check id links ties marked)) s n (.inner .refused, s) (z, o, n) := .same h sz le_rfl (fun t ht => ht) (alive nofun)
  by_cases m : ∃ p, s.2 id = some p ∧ Checks i p links ties
  swap; · rw [check_still fun p e c => m ⟨p, e, c⟩]; exact .inl still
  obtain ⟨p, e, m⟩ := m
  have pl := h.round id p e
  have three := m.1
  rw [check_form e m]
  refine Wp.bind (wp_asking fun l hl => ?_) fun ok G' e' => ?_
  · exact ⟨fun _ => ⟨_, ((pl.lines (by omega)).2 l (mem_before hl)).1, rfl⟩, fun _ _ e => e⟩
  subst e'
  split
  swap; · exact .inl still
  refine wp_ses base sz (fun _ => rfl) fun _ z' sz' => .inl (.same (h.turn e (.refl n) rfl (.inl rfl) (pl.later (by omega) (by simp [three]) rfl) rfl rfl
    (by simp [three]) (by omega)) sz' (owed_le e (.inl (by simp))) (fun t ht => ?_) (alive nofun))
  obtain ⟨q, e', f⟩ := ht.of e
  refine ht.turn (fun id' n => update_of_ne n ..) ?_
  show (update t.2 id _ id).map face = _
  simp [e', face, face_eq f]
theorem ready_tail {s' : State₂ Γ} (h : Sound i k s' o n) (sz : Sized f z n) (pays : owed s'.2 ≤ owed s.2) (sh : ∀ t, Shadow s t → Shadow s' t) :
    Quiet (fun r => After g cap i f k run (.inr (.ready id)) s n r (z, o, n)) (plainAt g i run (.inr (.ready id)) s') :=
  (plain_ready h).map fun r hr => .same hr.1 sz ((congrArg owed hr.2.1).trans_le pays) (fun t ht => hr.2.2 t (sh t ht)) (alive nofun)
theorem step_ready (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) :
    Steps g k i run C cap f strict (.inr (.ready id)) s (z, o, n) (stepAt g i run (.inr (.ready id)) s) (z, o, n) := by
  rw [step_eq]; dsimp only
  by_cases m : ∃ p, s.2 id = some p ∧ p.step = 4
  swap; · rw [ready_still fun p e c => m ⟨p, e, c⟩, pure_bind]; exact Wp.quiet (ready_tail h sz le_rfl fun _ h => h) fun _ => .inl
  obtain ⟨p, e, m⟩ := m
  rw [ready_form e m]
  refine Wp.bind (P := fun r G' => G'.2 = (o, n) ∧ Sized f G'.1 n ∧ Sound i k r.2 o n ∧ owed r.2.2 ≤ owed s.2 ∧ ∀ t, Shadow s t → Shadow r.2 t)
    (wp_ses base sz (fun _ => rfl) fun u z' sz' => ⟨rfl, sz', ?_⟩) ?_
  swap; · rintro r ⟨z', _⟩ ⟨rfl, a₁, a₂, a₃, a₄⟩; exact Wp.quiet (ready_tail a₂ a₁ a₃ a₄) fun _ => .inl
  cases u <;> dsimp only [Option.elim]
  · exact ⟨h, le_rfl, fun _ h => h⟩
  refine ⟨h.turn e (.refl n) rfl (.inl rfl) ((h.round id p e).later (by omega) (by simp [m]) rfl) rfl rfl (by simp [m]) fun _ => rfl,
    owed_le e (.inl (by simp)), fun t ht => ?_⟩
  obtain ⟨q, e', f⟩ := ht.of e
  exact ht.turn (r := t.2) (fun _ _ => rfl) (by rw [e', Option.map_some, f]; simp [face, m])
theorem step_prove (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) {b m sum path seeds os} :
    Steps g k i run C cap f strict (.inr (.prove id b m sum path seeds os)) s (z, o, n) (stepAt g i run (.inr (.prove id b m sum path seeds os)) s) (z, o, n) := by
  obtain ⟨x, p, ct, c, a⟩ | ⟨s', e, a⟩ := prove_cases (g := g) (S := S) (run := run) (id := id) h b m sum path seeds os
  swap; · rw [e]; exact .inl (.same a.1 sz (by rw [a.2.1]) a.2.2 (alive nofun))
  have pl := h.round id p a.round
  rw [prove_form a pl.early]
  obtain ⟨v, kept, u, st, pk⟩ := a.stage
  obtain ⟨q, e₁, fit⟩ := h.held id x a.held
  obtain rfl := Option.some_inj.1 (a.round.symm.trans e₁)
  have nd : x.order.number b m / (n.size id).getD 0 = b := by rw [pl.size, ← fit.order]; exact number_div b a.place
  refine ⟨⟨pl.committed, fun y => ?_, base.tame _ _ _, fit.scored b v kept u st m c pk⟩, fun τ G' e => .inl ?_⟩
  · obtain ⟨x', e', sp⟩ := h.proved id (x.order.number b m / (n.size id).getD 0) y
    obtain rfl := Option.some_inj.1 (a.held.symm.trans e')
    rw [nd, st] at sp; exact sp
  subst e
  have up : Rises n { n with proved := insert (.block, id, i, x.order.number b m / (n.size id).getD 0) n.proved } := ⟨fun _ _ h => h, subset_rfl, subset_rfl⟩
  have fin (y r τ) (hy : Spent y) (hy' : ∀ ct m c os ℓ, y = .proved ct m c os ℓ → m < x.order.K)
      (l : ∀ t, Shadow s t → ledgerAt g i S k run (.inr (.prove id b m sum path seeds os)) r t = s.1.2.1.staged id x b y)
      (fo : ∀ t : State₂ Γ, Hop.eval (asMoves g S) (follow k t.2 (.prove id b m sum path seeds os) r) = t.2) :
      After g cap i f k run (.inr (.prove id b m sum path seeds os)) s n (r, tried s id x b y p τ)
        (z, o, { n with proved := insert (.block, id, i, x.order.number b m / (n.size id).getD 0) n.proved }) := by
    have h₁ := h.turn (p' := { p with trial := τ }) e₁ (.refl n) rfl (.inl rfl) ⟨pl.1, pl.2, pl.3, pl.4, pl.5, pl.6, pl.7, pl.8⟩ rfl rfl le_rfl fun c => c
    refine ⟨h₁.staged (b := b) (y := y) a.held up rfl rfl (.inl (by simp [st])) (fun _ _ _ e => (e ▸ hy).elim) hy' (.inr ⟨hy, by rw [nd]⟩), sz,
      ⟨up, fun l hl => ⟨fun _ c => c, fun _ _ _ c => c.resolve_left fun e => hl (congrArg (·.2.2.1) e)⟩⟩, .inl rfl, ?_, fun t ht => ?_, alive nofun⟩
    · have := owed_le (q := { p with trial := τ }) e₁ (.inr rfl)
      simp only [tried]; omega
    · obtain ⟨q, e', f⟩ := ht.of e₁
      exact ⟨ht.key, l t ht, fo t ▸ (ht.turn (p' := { p with trial := τ }) (r := t.2) (fun _ _ => rfl) (by rw [e', Option.map_some, f]; rfl)).rounds⟩
  cases τ
  · exact fin _ _ _ trivial nofun (fun t ht => by rw [ht.ledgerAt, ← h.key, a.code.2]; rfl) fun _ => rfl
  · exact fin _ _ _ trivial (fun _ _ _ _ _ e => by cases e; exact a.place) (fun t ht => by rw [ht.ledgerAt, ← h.key, a.code.2]; rfl) fun _ => rfl
theorem Placed.node {p} (pl : Placed i id p o n) (two : 2 ≤ p.step) {l b m} (hl : l ∈ p.set) (hb : b < p.order.blocks) (hm : m < p.order.K) :
    (p.lines l).nodes[(p.node id l (p.order.number b m)).2.2.1]? = some (p.node id l (p.order.number b m)).2.2.2 := by
  have := ((pl.lines two).2 l hl).2
  simp only [Round.node, number_div b hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show b < (p.lines l).nodes.length by omega), Option.getD_some]
theorem step_answer (base : Base g C f) (h : Sound i k s o n) (sz : Sized f z n) {b ls marked} :
    Steps g k i run C cap f strict (.inr (.answer id b ls marked)) s (z, o, n) (stepAt g i run (.inr (.answer id b ls marked)) s) (z, o, n) := by
  by_cases m : ∃ x ct n c os ℓ, s.1.2.1.pools id = some x ∧ x.stage b = .proved ct n c os ℓ
  swap
  · have m' := fun x ct n c os ℓ e st => m ⟨x, ct, n, c, os, ℓ, e, st⟩
    rw [answer_still m']; exact .inl (.same h sz le_rfl (plain_still h (answer_code m' _)).2.2 (alive nofun))
  obtain ⟨x, ct, m, c, os, ℓ, e, st⟩ := m
  obtain ⟨p, e₁, fit⟩ := h.held id x e
  obtain ⟨y, hy⟩ := answer_form (g := g) (i := i) (run := run) (ls := ls) e e₁ fit st
  have pl := h.round id p e₁
  have bg := fit.begun b (by simp [st])
  have two : 2 ≤ p.step := by rw [fit.tag bg.1]; norm_num
  rw [hy]
  refine Wp.bind (wp_asking fun l hl => ?_) fun ok G' e' => ?_
  · exact ⟨⟨pl.size.trans (congrArg some pl.length.symm), fun _ => ⟨⟨_, ((pl.lines two).2 l (mem_before hl)).1,
      pl.node two (mem_before hl) (fit.order ▸ bg.2) (fit.order ▸ fit.proved _ _ _ _ _ _ st)⟩, base.tame _ _ _⟩⟩, fun _ _ e => e⟩
  subst e'
  refine .inl (.same (h.staged e (.refl n) rfl rfl (.inl (by simp [st])) nofun nofun (.inr ⟨trivial, Set.subset_insert ..⟩)) sz le_rfl (fun t ht => ?_) (alive nofun))
  have l (y) : ledgerAt g i S k run (.inr (.answer id b ls)) y t = s.1.2.1.staged id x b .used := by
    simp only [ht.ledgerAt, control, e, st, eval_bind]; split <;> rfl
  exact ⟨ht.key, l _, ht.rounds⟩
/-- **Each step makes allowed uses alone, and keeps the invariants.** -/
theorem steps (base : Base g C f) (hi : i ∉ C) (h : Sound i k s o n) (sz : Sized f z n) {x} (room : Room cap i x s n) :
    Steps g k i run C cap f strict x s (z, o, n) (stepAt g i run x s) (z, o, n) := by
  by_cases hx : Special x
  swap; · exact Wp.quiet (calm h sz hx) fun _ => .inl
  rcases x with t | x; · exact hx.elim
  cases x <;> try exact hx.elim
  exacts [step_join base hi h sz room, step_toss base h sz room, step_link base h sz, step_check base h sz, step_ready base h sz, step_prove base h sz,
    step_answer base h sz]

end Glaze.Game.Joined.Arguing
