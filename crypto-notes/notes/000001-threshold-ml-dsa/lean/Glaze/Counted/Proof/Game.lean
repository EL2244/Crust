import Glaze.Counted.Proof.Invariant
/-! # Each move of the game keeps the invariant -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {i : Party Γ.ρ} {bad : Party Γ.ρ → Prop} {w : Party Γ.ρ → Side Γ} {z z' : Pools Γ} {run : ℕ} {s s' : State Γ} {y : Said Γ}

theorem via_go {x} {f : (Said Γ × Ledger Γ) × Vault Γ × Mark → Said Γ × State Γ} {r} (h : Via (link i) (f <$> below i run x s) z r z') :
    ∃ y l v n, Does s.1.1 i (control s.1.1 i run x s.1.2.1) ((s.1.2.2, none), z) (y, l) ((v, n), z') ∧ f ((y, l), v, n) = r :=
  have ⟨a, u, e⟩ := via_map.1 h; ⟨a.1.1, a.1.2, a.2.1, a.2.2, via_both u, e⟩
/-- The step binds the block. -/
def Binds (x : Command (types Γ) ⊕ In Γ) (y : Said Γ) (id : Sid) (b : ℕ) : Prop := ∃ e sd, x = .inr (.step (.reveal id b e)) ∧ y = .seed sd
/-- A block that is used up stays so, with its note. -/
def Stays (a a' : Side Γ) : Prop := ∀ id b, a.Spent id b → a'.Spent id b ∧ a'.tally.answered id b = a.tally.answered id b
def Keeps (z z' : Pools Γ) : Prop := ∀ id p, z id = some p → ∃ p', z' id = some p' ∧ p'.set = p.set ∧ p'.order = p.order
theorem not_binds {x : Command (types Γ) ⊕ In Γ} (id b) : ¬ Binds x .refused id b := fun ⟨_, _, _, e⟩ => nomatch e
def spent (p : Held Γ) (P : ℕ → Stage Γ → Prop) : Held Γ := { p with stage b := if P b (p.stage b) then .used else p.stage b }
theorem spend_some {l : Ledger Γ} {id p} (h : l.pools id = some p) (P) : (spend l id P).pools = update l.pools id (some (spent p P)) := by rw [spend, h]; rfl
theorem step_inv {x} (h : Inv κ bad w z) (hi : ¬ bad i) (books : (w i).books = s.1.2.1.pools) (tally : (w i).tally = s.2) (v : Via (link i) (step κ i run x s) z (y, s') z') :
    let a : Side Γ := ⟨fun id b => (w i).bound id b ∨ Binds x y id b, s'.1.2.1.pools, s'.2⟩
    Inv κ bad (update w i a) z' ∧ Keeps z z' ∧ Stays (w i) a := by
  intro a
  have o := h.own i hi
  have soft (n : ∀ id b, ¬ Binds x y id b) (l : Softly s.1.2.1.pools s'.1.2.1.pools) (t : s'.2.marks = s.2.marks ∧ s'.2.flags = s.2.flags ∧ s'.2.answered = s.2.answered ∧ s.2.sums ≤ s'.2.sums)
      (c : Change (some i) (fun _ => False) (Provable s.1.2.1.pools) z z') : Inv κ bad (update w i a) z' ∧ Keeps z z' ∧ Stays (w i) a := by
    have e : Eases (w i) a := ⟨funext₂ fun id b => propext (or_iff_left (n id b)), books ▸ l, tally ▸ t⟩
    exact ⟨(h.change c nofun fun j _ e _ _ p => by cases e; exact books ▸ p).eases hi e, c.keep, fun id b p => ⟨e.books.spent p, congrFun₂ e.tally.2.2.1 id b⟩⟩
  have same {y'} (n : ∀ id b, ¬ Binds x y' id b) (u : Via (link i) (pure (y', s)) z (y, s') z') : Inv κ bad (update w i a) z' ∧ Keeps z z' ∧ Stays (w i) a := by
    obtain ⟨e, rfl⟩ := via_pure.1 u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact soft n (.refl _) ⟨rfl, rfl, rfl, le_rfl⟩ (.refl _)
  have plain {x'} (px : Plain x') (n : ∀ y id b, ¬ Binds x y id b) (u : Via (link i) ((fun r => (r.1.1, (s.1.1, r.1.2, r.2.1), s.2)) <$> below i run x' s) z (y, s') z') :
      Inv κ bad (update w i a) z' ∧ Keeps z z' ∧ Stays (w i) a := by
    obtain ⟨_, _, _, _, d, e⟩ := via_go u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact soft (n _) (does_plain px d).1 ⟨rfl, rfl, rfl, le_rfl⟩ (does_plain px d).2
  rcases x with c | (⟨id, S, B⟩ | _ | _ | ⟨id, b, e⟩ | _ | _ | ⟨id, b, ls⟩) | ⟨id, b⟩ <;> try exact plain (by trivial) nofun v
  · simp only [step] at v
    split_ifs at v with c
    swap; · exact same nofun v
    obtain ⟨_, _, _, _, d₀, e⟩ := via_go v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl, d⟩ | ⟨rfl, new, mem, l, d, q⟩ := does_join d₀
    · exact soft nofun (.refl _) (by simp) d.to
    have := h.join hi (books ▸ new) mem c.1 c.2.2.1 (tally ▸ c.2.2.2) d q
    refine ⟨by convert this using 3 <;> simp [Binds, books, tally, l], d.keep, fun id' b ⟨p, f, g⟩ => ⟨⟨p, ?_, g⟩, ?_⟩⟩
    · show _ = _
      rw [books] at f
      simp only [a, l]
      rwa [update_of_ne (by rintro rfl; rw [new] at f; cases f)]
    · simp only [a, tally]; split_ifs <;> rfl
  · simp only [step] at v
    cases hp : s.1.2.1.pools id <;> simp only [hp] at v
    · exact same not_binds v
    rename_i p
    by_cases c : s.1.2.1.approved run ≠ none ∧ p.stage b = .committed
    swap; · rw [if_neg c] at v; exact same not_binds v
    rw [if_pos c] at v
    by_cases r : id ∈ s.2.flags ∨ ¬ κ.early ∧ κ.Room (s.2.marks p.set)
    swap
    · rw [if_neg r] at v
      obtain ⟨e, rfl⟩ := via_pure.1 v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine soft not_binds ?_ ⟨rfl, rfl, rfl, le_rfl⟩ (.refl _)
      dsimp only; split_ifs
      exacts [.refl _, softly_spend _ _ _]
    rw [if_pos r] at v
    obtain ⟨_, _, _, _, d₀, e⟩ := via_go v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨sd, u, rfl, rfl⟩, d⟩ := does_reveal hp c.1 c.2 d₀
    let P (b' : ℕ) (x : Stage Γ) : Prop := κ.drops ∧ b' ≠ b ∧ b' % κ.lanes = b % κ.lanes ∧ Pending x
    let p₁ : Held Γ := spent p P
    let a₁ : Side Γ := ⟨(w i).bound, (spend s.1.2.1 id P).pools, (w i).tally⟩
    have e₁ : Eases (w i) a₁ := ⟨rfl, books ▸ softly_spend _ _ _, rfl, rfl, rfl, le_rfl⟩
    have hp₁ : a₁.books id = some p₁ := (congrFun (spend_some hp P) id).trans (update_self ..)
    have st : p₁.stage b = .committed := (if_neg fun q => q.2.1 rfl).trans c.2
    have := ((h.change (pr := fun _ _ => False) (en := fun _ => False) d nofun nofun).eases hi e₁).bind (v := u) hi (by rwa [update_self]) st
      (by rw [update_self]; exact r.imp (tally ▸ ·) fun r => tally ▸ r.2) fun dr b' q l => by
        by_cases n : b' = b
        · rw [n, st] at q; exact q
        · by_cases m : P b' (p.stage b')
          · rw [show p₁.stage b' = .used from if_pos m] at q; exact q
          · rw [show p₁.stage b' = p.stage b' from if_neg m] at q; exact m ⟨dr, n, l, q⟩
    rw [update_idem, update_self] at this
    have eb : a.books = update a₁.books id (some { p₁ with stage := update p₁.stage b (.bound u) }) := by
      refine (spend_some (l := s.1.2.1.staged id p b (.bound u)) (update_self ..) P).trans ?_
      simp only [a₁, spend_some hp, Ledger.staged, update_idem, p₁, spent]
      congr 3
      funext b'
      by_cases n : b' = b
      · subst n; simp [P]
      · simp only [update_of_ne n]; congr
    refine ⟨by convert this using 3 <;> simp [Binds, tally, a₁, eq_comm, p₁, spent], d.keep, fun id' b' q => ⟨?_, ?_⟩⟩
    · obtain ⟨q, f, g⟩ := e₁.books.spent q
      rw [Side.Spent, eb]
      by_cases n : id' = id
      · subst n; cases hp₁.symm.trans f
        exact ⟨_, update_self .., (update_of_ne (by rintro rfl; rw [st] at g; cases g) ..).trans g⟩
      · exact ⟨q, by rwa [update_of_ne n], g⟩
    · simp only [a, tally]; split_ifs <;> rfl
  · simp only [step] at v
    cases hp : s.1.2.1.pools id <;> simp only [hp, Option.map_none, Option.map_some] at v
    · exact same nofun v
    rename_i p
    cases st : p.stage b <;> simp only [st] at v <;> try exact same nofun v
    rename_i ct n x os ℓ
    have fit : Fit x.2 := (st ▸ ((o.pool id p (books ▸ hp)).2.2.2.2 b).1 : Sound _ _ (.proved ..)).2
    have more : s.2.sums ≤ update s.2.sums id (s.2.sums id + charge x.2) := fun id' => by
      by_cases c : id' = id
      · subst c; rw [update_self]; exact fun y => le_add_of_nonneg_right (charge_nonneg fit y)
      · rw [update_of_ne c]
    split_ifs at v with c
    swap
    · obtain ⟨e, rfl⟩ := via_pure.1 v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact soft nofun (softly_spend _ _ _) ⟨rfl, rfl, rfl, more⟩ (.refl _)
    obtain ⟨_, _, _, _, d₀, e⟩ := via_go v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have none' : s.2.answered id b = none := Option.eq_none_iff_forall_ne_some.2 fun y c => by
      obtain ⟨-, -, q, d, f⟩ := o.answered id b y (tally ▸ c)
      cases (books ▸ hp).symm.trans d; rw [st] at f; cases f
    obtain ⟨rfl, d, ⟨rfl, e'⟩ | ⟨label, e', all⟩⟩ := does_answer hp st d₀ <;> cases e'
    · exact soft nofun (softly_staged hp (.inr (.inl rfl))) ⟨rfl, rfl, by dsimp only; rw [← none', update_eq_self, update_eq_self], more⟩ d.to
    have := (h.answer (label := label) hi (books ▸ hp) st (fun t y => by simpa only [update_self, tally] using c t y) all).change (pr := fun _ _ => False) (en := fun _ => False) d nofun nofun
    refine ⟨by convert this using 3 <;> simp [Binds, books, tally, Ledger.staged], d.keep, fun id' b' q => ⟨Softly.spent (s' := a) (books ▸ softly_staged hp (.inr (.inl rfl))) q, ?_⟩⟩
    obtain ⟨q, f, g⟩ := q
    simp only [a, tally]
    by_cases n : id' = id
    · subst n; cases (books ▸ hp).symm.trans f
      rw [update_self, update_of_ne (by rintro rfl; rw [st] at g; cases g)]
    · rw [update_of_ne n]
  · obtain ⟨e, rfl⟩ := via_pure.1 v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact soft nofun (softly_spend _ _ _) ⟨rfl, rfl, rfl, le_rfl⟩ (.refl _)

/-- What the rules read of a party in a state of the game. -/
def side (g : Config (counted Γ κ)) (i : Party Γ.ρ) : Side Γ := ⟨fun id b => Bound g id b i, (g.state i).1.2.1.pools, (g.state i).2⟩
def Good (g : Config (counted Γ κ)) : Prop := Inv κ g.log.Corrupt (side g) g.shared
/-- A later state. -/
def Later (g g' : Config (counted Γ κ)) : Prop := g'.log.Corrupt = g.log.Corrupt ∧ Keeps g.shared g'.shared ∧ ∀ i, Stays (side g i) (side g' i)
variable {g g' : Config (counted Γ κ)}
theorem Later.refl (g : Config (counted Γ κ)) : Later g g := ⟨rfl, (Change.refl (c := none) (en := fun _ => False) (pr := fun _ _ => False) _).keep, fun _ _ _ p => ⟨p, rfl⟩⟩
theorem Later.trans {g''} (a : Later g g') (b : Later g' g'') : Later g g'' :=
  ⟨b.1.trans a.1, fun id p h => have ⟨p', h', s, o⟩ := a.2.1 id p h; have ⟨q, h'', s', o'⟩ := b.2.1 id p' h'; ⟨q, h'', s'.trans s, o'.trans o⟩,
    fun i id n p => have ⟨u, v⟩ := a.2.2 i id n p; have ⟨u', v'⟩ := b.2.2 i id n u; ⟨u', v'.trans v⟩⟩
/-- The paths of a step that the game admits. -/
theorem reach_step {x r} (u : Reach (r, g') ((model Γ κ).answer (.step i run x) g)) : r = none ∧ g' = g ∧ (g.log.Corrupt i ∨ x.isLeft ∧ ∃ t, g.log.Started i run t) ∨
    ¬ g.log.Corrupt i ∧ ∃ y s z, Via (link i) (step κ i run x (g.state i)) g.shared (y, s) z ∧ r = some (y, []) ∧ g' = ⟨g.log.add (.step i run x y []), update g.state i s, z⟩ := by
  rw [Model.answer] at u
  split_ifs at u with c
  · obtain ⟨_, -, u⟩ := reach_bind.1 u
    obtain ⟨⟨⟨_, _⟩, z⟩, v, u⟩ := reach_bind.1 u
    rw [show (counted Γ κ).link g.log.Corrupt i = link i from funext fun x => funext fun z => by cases x <;> rfl] at v
    obtain ⟨⟨y, s⟩, v', ⟨⟩⟩ := via_map.1 v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reach_pure.1 u)
    exact .inr ⟨c.1, y, s, z, v', rfl, by congr; exact Subsingleton.elim _ _⟩
  · cases reach_pure.1 u
    refine .inl ⟨rfl, rfl, by_contra fun n => c ⟨fun a => n (.inl a), trivial, fun a t b => n (.inr ⟨a, t, b⟩)⟩⟩
theorem answer_good {x r} (h : Good g) (u : Reach (r, g') ((model Γ κ).answer x g)) : Good g' ∧ Later g g' := by
  cases x with
  | oracle x => obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 u; exact ⟨h, .refl _⟩
  | corrupt i =>
    have := reach_pure.1 u
    rw [if_neg fun c => c.1] at this
    cases this; exact ⟨h, .refl _⟩
  | ideal c x =>
    rw [Model.answer] at u
    split_ifs at u with e
    · obtain ⟨⟨_, z⟩, v, ⟨⟩⟩ := reach_map.1 u
      have d := check_change v
      exact ⟨h.change d (fun i a b => (a (e i b)).elim) fun i a b => (a (e i b)).elim, rfl, d.keep, fun _ _ _ p => ⟨p, rfl⟩⟩
    · cases reach_pure.1 u; exact ⟨h, .refl _⟩
  | step i run x =>
    obtain ⟨-, rfl, -⟩ | ⟨hi, y, s, z, v, -, rfl⟩ := reach_step u
    · exact ⟨h, .refl _⟩
    obtain ⟨a, b, c⟩ := step_inv h hi rfl rfl v
    have bad : (g.log.add (.step i run x y [])).Corrupt = g.log.Corrupt := funext fun j => by simp [Log.Corrupt, Log.add]
    have e : side ⟨g.log.add (.step i run x y []), update g.state i s, z⟩ = update (side g) i ⟨fun id b => (side g i).bound id b ∨ Binds x y id b, s.1.2.1.pools, s.2⟩ := funext fun j => by
      by_cases n : j = i
      · subst n
        simp only [side, update_self, Side.mk.injEq, and_true]
        funext id b
        simp only [Bound, Log.add, List.mem_cons, exists_or, Binds, Event.step.injEq, true_and, and_true, eq_iff_iff]
        exact or_comm.trans (or_congr_right ⟨fun ⟨_, e, sd, _, a, b⟩ => ⟨e, sd, a.symm, b.symm⟩, fun ⟨e, sd, a, b⟩ => ⟨_, e, sd, rfl, a.symm, b.symm⟩⟩)
      · simp only [side, update_of_ne n, Side.mk.injEq, and_true]
        funext id b
        simp [Bound, Log.add, n]
    refine ⟨by rw [Good, e]; exact bad ▸ a, bad, b, fun j => ?_⟩
    rw [e]
    by_cases n : j = i
    · subst n; rwa [update_self]
    · rw [update_of_ne n]; exact fun _ _ p => ⟨p, rfl⟩
theorem via_good {α : Type} {A : Prog (Move (counted Γ κ)) Move.Reply α} {a} (h : Good g) (u : Via (model Γ κ).answer A g a g') : Good g' ∧ Later g g' :=
  ((calm_all A).via (E := fun g g' => Good g → Good g' ∧ Later g g') (fun g h => ⟨h, .refl g⟩) (fun a b h => ⟨(b (a h).1).1, (a h).2.trans (b (a h).1).2⟩)
    (fun _ _ _ _ _ u h => answer_good h u) u).2 h
/-- The state after the deal. -/
def first (κ : Count) (C : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : Config (counted Γ κ) :=
  ⟨⟨(k, d.estimate ∅), C.toList.map .corrupt⟩, fun i => (dealt k d K i, {}), fun _ => none⟩
theorem first_corrupt {C k d K} : (first κ C k d K).log.Corrupt i ↔ i ∈ C := by simp [first, Log.Corrupt]
theorem first_good {C : Finset (Party Γ.ρ)} {k d K} : Good (first κ C k d K) := by
  have n (i id b) : ¬ (side (first κ C k d K) i).bound id b := by simp [side, first, Bound]
  refine ⟨fun i _ => ⟨nofun, by simp [side, first], fun S => ⟨(card_filter_le ..).trans (Nat.le_refl 0), fun _ => Nat.zero_le _⟩, fun _ _ c => (n _ _ _ c).elim, nofun, fun id F c d z => ?_, fun _ _ _ _ ⟨_, c, _⟩ => nomatch c⟩, fun _ _ => nofun, fun _ _ => nofun, nofun,
    nofun, fun _ _ => nofun, fun _ _ _ _ _ _ _ _ _ _ ⟨_, c, _⟩ => nomatch c⟩
  obtain rfl : F = ∅ := eq_empty_of_forall_notMem fun b hb => by obtain ⟨_, c⟩ := d b hb; cases c
  exact ⟨le_rfl, fun _ => by rw [sum_empty]; positivity⟩
theorem reach_play {α : Type} {C} {A : Adversary (counted Γ κ) α} {a} (u : Reach (a, g) ((model Γ κ).play C A)) :
    ∃ k d K, Via (model Γ κ).answer (A ((k, d.estimate ∅), fun i => if i ∈ C then some (dealt k d K i, {}) else none)) (first κ C k d K) a g := by
  obtain ⟨_, v, u⟩ := reach_bind.1 u
  obtain ⟨r, v', rfl⟩ := reach_map.1 v
  obtain ⟨m, d, K, e⟩ := v'
  obtain rfl : _ = r := e
  refine ⟨(m, image m.2 d.secret), d, K, ?_⟩
  unfold Via first
  convert u
theorem play_good {α : Type} {C} {A : Adversary (counted Γ κ) α} {a} (u : Reach (a, g) ((model Γ κ).play C A)) : Good g ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C :=
  have ⟨_, _, _, v⟩ := reach_play u; have ⟨a, b⟩ := via_good first_good v; ⟨a, fun _ => b.1 ▸ first_corrupt⟩

end Glaze.Game.Joined.Counted
