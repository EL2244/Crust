import LargeTables.Proof.Engine.Ends.Tools

/-! Invariants of the public state that hold with or without a clash. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common SeedEngine Setting
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}

structure Base (z : Pub G) : Prop where
  inj : Inj z.tab z.clash
  newest : ∀ i, (z.salts.newest i).isSome → z.known.isSome ∧ z.runs i (z.salts.count i) = none ∧ z.salts.count i ≠ 0
  above : ∀ i n, z.salts.count i < n ∨ n = 0 → z.runs i n = none
  known : ∀ i n, (z.runs i n).isSome → z.known.isSome
  results : ∀ i n, (z.results i n).isSome → ∃ p, z.runs i n = some (p, .passed)
  made : ∀ g, (z.made g).isSome → ∃ j n p, z.runs j n = some (p, .passed) ∧ p.L.now = g
  first : ∀ rid g, z.first rid = some g → ∃ j n p, z.runs j n = some (p, .passed) ∧ p.L.rid = rid ∧ p.L.now = g
  passed : ∀ j n p, z.runs j n = some (p, .passed) → (z.first p.L.rid).isSome

theorem inj_hashed {s : Pub G} {z a} (h : s.Agrees z a) (i : Inj s.tab s.clash) : Inj (s.hashed X z a).tab (s.hashed X z a).clash := by
  intro n y b y' b' g e e' k k'
  simp only [Pub.hashed] at n e e'
  have old (y b) (q : y ≠ z) (e : update s.tab z (some a) y = some b) : s.tab y = some b := by rwa [update_of_ne q] at e
  have one (y b) (q : y ≠ z) (e : s.tab y = some b) (k : gives y b = some g) (k' : gives z a = some g) : y = z := by
    cases t : s.tab z with
    | none => exact absurd (.inr ⟨t, g, k', .inl ⟨_, _, e, k⟩⟩) n
    | some v => exact i (fun h => n (.inl h)) _ _ _ _ _ e t k (h v t ▸ k')
  by_cases q : y = z <;> by_cases q' : y' = z
  · exact q.trans q'.symm
  · subst q; simp only [update_self, Option.some.injEq] at e; subst e; exact (one _ _ q' (old _ _ q' e') k' k).symm
  · subst q'; simp only [update_self, Option.some.injEq] at e'; subst e'; exact one _ _ q (old _ _ q e) k k'
  · exact i (fun h => n (.inl h)) _ _ _ _ _ (old _ _ q e) (old _ _ q' e') k k'

/-- A live run is replaced, and tables that Base does not read may change. -/
theorem Base.replace {s s' : Pub G} (h : Base s) {i n p p' a} (hp : s.runs i n = some (p, .live)) (inj : Inj s'.tab s'.clash) (hs : s'.salts = s.salts)
    (hk : s'.known = s.known) (hr : s'.runs = put s.runs i n (some (p', a)))
    (res : ∀ j m, (s'.results j m).isSome → (s.results j m).isSome ∨ (j = i ∧ m = n ∧ a = .passed))
    (made : ∀ g, (s'.made g).isSome → (s.made g).isSome ∨ (a = .passed ∧ p'.L.now = g))
    (first : ∀ rid g, s'.first rid = some g → s.first rid = some g ∨ (a = .passed ∧ p'.L.rid = rid ∧ p'.L.now = g))
    (keep : ∀ rid, (s.first rid).isSome → (s'.first rid).isSome) (own : a = .passed → (s'.first p'.L.rid).isSome) : Base s' := by
  have stay {j m q} (e : s.runs j m = some (q, .passed)) : s'.runs j m = some (q, .passed) := by
    rw [hr, put_ne _ _ fun x => by rw [x.1, x.2, hp] at e; cases e]; exact e
  have blank {j m} (e : s.runs j m = none) : s'.runs j m = none := by
    rw [hr, put_ne _ _ fun x => by rw [x.1, x.2, hp] at e; cases e]; exact e
  have new : s'.runs i n = some (p', a) := by rw [hr, put_self]
  refine ⟨inj, fun j e => ?_, fun j m e => blank (h.above j m (hs ▸ e)), fun _ _ _ => hk ▸ h.known i n (by simp [hp]), fun j m e => ?_, fun g e => ?_,
    fun rid g e => ?_, fun j m q e => ?_⟩
  · rw [hs] at e ⊢; exact ⟨hk ▸ (h.newest j e).1, blank (h.newest j e).2.1, (h.newest j e).2.2⟩
  · rcases res j m e with e | ⟨rfl, rfl, rfl⟩
    exacts [(h.results j m e).imp fun _ => stay, ⟨_, new⟩]
  · rcases made g e with e | ⟨rfl, rfl⟩
    · obtain ⟨j, m, q, x, y⟩ := h.made g e; exact ⟨j, m, q, stay x, y⟩
    · exact ⟨i, n, p', new, rfl⟩
  · rcases first rid g e with e | ⟨rfl, rfl, rfl⟩
    · obtain ⟨j, m, q, x, y⟩ := h.first rid g e; exact ⟨j, m, q, stay x, y⟩
    · exact ⟨i, n, p', new, rfl, rfl⟩
  · rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [hr, x] at e
    · cases e; exact own rfl
    · exact keep _ (h.passed j m q e)

theorem Took.inj {L e o} {s s' : Pub G} (h : Took X L s e o s') (i : Inj s.tab s.clash) : Inj s'.tab s'.clash := by
  rcases h.state with rfl | ⟨z, a, k, rfl⟩; exacts [i, inj_hashed k i]

theorem base {z : Pub G} {τ : Log G} (h : Reach C C' X z τ) : Base z := by
  refine Reach.steps (I := fun z _ => Base z) ⟨fun _ _ _ _ _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ => rfl, fun _ _ e => (by cases e),
    fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩ (fun s τ c r s' τ' _ b st => ?_) h
  cases st with
  | hash z a x => exact { b with inj := inj_hashed x b.inj }
  | fix k => exact { b with newest := fun i e => ⟨rfl, (b.newest i e).2⟩, known := fun _ _ _ => rfl }
  | store => exact { b with }
  | draw i a _ k =>
    refine { b with inj := fun n => b.inj fun e => n (.inl e), newest := fun j e => ⟨k, ?_⟩, above := fun j m e => b.above j m ?_ }
    · by_cases q : j = i
      · subst q; simp only [Pub.drew, Salts.draw, update_self]; exact ⟨b.above _ _ (.inl (Nat.lt_succ_self _)), Nat.succ_ne_zero _⟩
      · simp only [Pub.drew, Salts.draw, update_of_ne q] at e ⊢; exact (b.newest j e).2
    · by_cases q : j = i
      · subst q; simp only [Pub.drew, Salts.draw, update_self] at e; omega
      · simpa only [Pub.drew, Salts.draw, update_of_ne q] using e
  | start i x priv y rid m p s₁ _ hn _ a _ e =>
    subst e
    obtain ⟨k, blank, pos⟩ := b.newest i (by simp [hn])
    have stay {j m q} (e : s.runs j m = some q) : put s.runs i (s.salts.count i) (some (p, .live)) j m = some q := by
      rw [put_ne _ _ fun x => by rw [x.1, x.2, blank] at e; cases e]; exact e
    refine ⟨inj_hashed a b.inj, fun j e => ?_, fun j m e => ?_, fun _ _ _ => k, fun j m e => (b.results j m e).imp fun _ => stay, fun g e => ?_,
      fun rid g e => ?_, fun j m q e => ?_⟩
    · have q : j ≠ i := fun q => by subst q; simp [Pub.say, Pub.begun, Salts.spend] at e
      replace e : (s.salts.newest j).isSome := by simpa [Pub.say, Pub.begun, Salts.spend, Pub.hashed, update_of_ne q] using e
      exact ⟨k, (put_ne _ _ fun x => q x.1).trans (b.newest j e).2.1, (b.newest j e).2.2⟩
    · exact (put_ne _ _ fun x => by obtain ⟨rfl, rfl⟩ := x; exact e.elim (lt_irrefl _) pos).trans (b.above j m e)
    · obtain ⟨j, m, q, x, y⟩ := b.made g e; exact ⟨j, m, q, stay x, y⟩
    · obtain ⟨j, m, q, x, y⟩ := b.first rid g e; exact ⟨j, m, q, stay x, y⟩
    · rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j m with ⟨-, -, x⟩ | ⟨-, x⟩
      · cases x.symm.trans e
      · exact b.passed j m q (x.symm.trans e)
  | undue i n e p hp | failed i n e p _ hp =>
    exact b.replace hp b.inj rfl rfl rfl (fun _ _ => .inl) (fun _ => .inl) (fun _ _ => .inl) (fun _ => id) fun e => by cases e
  | stopped i n e p _ s₁ hp _ _ k =>
    have i' := Took.inj k b.inj; rw [k.frame] at i' ⊢
    exact b.replace hp i' rfl rfl rfl (fun _ _ => .inl) (fun _ => .inl) (fun _ _ => .inl) (fun _ => id) fun e => by cases e
  | sent i n e p _ L s₁ m s₂ hp _ _ k _ e' =>
    subst e'; have i' := Took.inj k b.inj; rw [k.frame] at i' ⊢
    exact b.replace hp i' rfl rfl rfl (fun _ _ => .inl) (fun _ => .inl) (fun _ _ => .inl) (fun _ => id) fun e => by cases e
  | first i n e p _ L s₁ s₂ m r hp _ _ k _ e' f =>
    subst e'; have i' := Took.inj k b.inj; rw [k.frame] at i' ⊢
    refine b.replace (a := .passed) (p' := p.next L) hp i' rfl rfl rfl (fun j m e => ?_) (fun g e => ?_) (fun rid g e => ?_) (fun rid e => ?_) fun _ => ?_
    · rcases put_cases s.results i n (some (L.now, r)) j m with ⟨x, y, -⟩ | ⟨-, x⟩
      exacts [.inr ⟨x, y, rfl⟩, .inl (x ▸ e)]
    · by_cases q : g = L.now
      exacts [.inr ⟨rfl, q.symm⟩, .inl (by rwa [← update_of_ne q _ s.made])]
    · change update s.first L.rid (some L.now) rid = some g at e
      by_cases q : rid = L.rid
      · subst q; rw [update_self] at e; exact .inr ⟨rfl, rfl, Option.some.inj e⟩
      · rw [update_of_ne q] at e; exact .inl e
    · by_cases q : rid = L.rid
      · subst q; exact (congrArg Option.isSome (update_self L.rid (some L.now) s.first)).trans rfl
      · exact (congrArg Option.isSome (update_of_ne q (some L.now) s.first)).trans e
    · exact (congrArg Option.isSome (update_self L.rid (some L.now) s.first)).trans rfl
  | later i n e p _ L s₁ s₂ r hp _ _ k _ e' f =>
    subst e'; have i' := Took.inj k b.inj; rw [k.frame] at i' f ⊢
    refine b.replace (a := .passed) (p' := p.next L) hp i' rfl rfl rfl (fun j m e => ?_) (fun _ => .inl) (fun _ _ => .inl) (fun _ => id)
      fun _ => Option.isSome_iff_ne_none.2 f
    rcases put_cases s.results i n (some (L.now, r)) j m with ⟨x, y, -⟩ | ⟨-, x⟩
    exacts [.inr ⟨x, y, rfl⟩, .inl (x ▸ e)]
  | _ => exact b

end LargeTables.Engine.Ends
