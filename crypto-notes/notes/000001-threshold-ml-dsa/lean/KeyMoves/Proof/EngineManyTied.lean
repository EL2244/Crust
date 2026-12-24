import KeyMoves.Proof.EngineManyHosts

/-! # One move under one working key, on both sides -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps coupled_seq)
open MoulinTables (Book Vault Call KeyTest)
variable {T : Sorts} {D : Design T} {g : ℕ} {π : Plan D g} {Q : ℕ} {key : KeyOnly.Key} {H : Bytes → Out}
open Plan (got)

theorem upd_ne {α : Type} {β : α → Type} {_ : DecidableEq α} {a b : α} (h : a ≠ b) (v : β b) (f : (a : α) → β a) : update f b v a = f a := update_of_ne h ..
theorem next_tries {p : MoulinTables.Profile} (C : Finset p.Party) (N : ℕ) (c : Core) (k) (y : Call p) :
    c.tries ≤ (c.next C N k y).tries := by
  cases y <;> simp only [Core.next, Core.make] <;> first | exact le_rfl | (split <;> first | exact le_rfl | exact Nat.le_succ _)

/-- The two sides hold the same, and the count of attempts is within the set `U`. -/
structure Tied (U : Finset (Serving D g × ℕ)) (l : π.LeftLow Q key H) (bl : (w : Serving D g) → (π.at' w).Below) (r : π.RightLow) : Prop where
  pos : ∀ z, l.1 z = r.1 (.inl z)
  below : ∀ w, (got l.2 w).1.1 = bl w
  book : ∀ w, (got l.2 w).1.2.1 = r.2.1.1 (some w)
  vault : ∀ w, (got l.2 w).1.2.2 = r.2.2 (some w)
  own : ∀ w z, (got l.2 w).2 z = r.1 (.inr ⟨w, z⟩)
  twin : ∀ w, core (bl w).2.1.book = core (r.2.1.1 (some w)) ∧ (core (r.2.1.1 (some w))).Fine
  idle : (r.2.1.1 none).key ≠ none ∧ (r.2.1.1 none).signed = []
  total : r.2.1.2 ≤ #U
  tries : ∀ w, (r.2.1.1 (some w)).tries ≤ r.2.1.2
  used : ∀ x ∈ U, x.2 ∈ (r.2.1.1 (some x.1)).committed

variable (π) in
def lift (w : Serving D g) : (c : (π.at' w).DownCall) → π.Up ((π.at' w).DownReply c)
  | .inl (.inl z) => π.ask (.inl (.inl z)) | .inl (.inr y) => π.ask (.inl (.inr ⟨some w, y⟩)) | .inr z => π.ask (.inr (.inr ⟨w, z⟩))
theorem down_lift (w x) (s : π.Front) : π.down Q w x s =
    (fun r => (r.1, { s with below := update s.below w r.2 })) <$> ((π.at' w).down Q x (s.below w)).via (lift π w) := by
  unfold Plan.down
  congr 2
/-- The part for `w` of the right side, which began at `r`. -/
structure Part (w : Serving D g) (r : π.RightLow) (u : (π.at' w).Under) (z : π.RightLow) : Prop where
  book : u.1.1 = z.2.1.1 (some w)
  vault : u.1.2 = z.2.2 (some w)
  own : ∀ c, u.2 c = z.1 (.inr ⟨w, c⟩)
  rest : ∀ i, i ≠ some w → z.2.1.1 i = r.2.1.1 i ∧ z.2.2 i = r.2.2 i
  cells : ∀ y, (∀ c, y ≠ .inr ⟨w, c⟩) → z.1 y = r.1 y
  count : z.2.1.2 + (r.2.1.1 (some w)).tries = r.2.1.2 + u.1.1.tries
  more : (r.2.1.1 (some w)).tries ≤ r.2.1.2
theorem part_book (hk : KeyTest key.2) {w r u z} (h : Part (π := π) w r u z) (y : Call (π.at' w).p)
    (e : Book.step (π.at' w).C (π.at' w).C'.1 Q y u.1.1 = Book.step (π.at' w).C (π.at' w).C'.1 (Q - z.2.1.2 + u.1.1.tries) y u.1.1) :
    Coupled (fun a b => a.1 = b.1 ∧ Part w r a.2 b.2) 1 0 ((π.at' w).lawDown Q key H (.inl (.inr y)) u)
      (lawWith (π.lowR Q key H) (lift π w (.inl (.inr y))) z) := by
  obtain ⟨⟨b, v⟩, Tw⟩ := u
  obtain ⟨T', ⟨B, n⟩, V⟩ := z
  obtain rfl : b = B (some w) := h.book
  obtain rfl : v = V (some w) := h.vault
  rw [Team.lawDown_book, lift, Plan.ask, lawWith_call, Plan.lowR, keeps_left, crews_book, PMF.map_comp]
  have e' : bookAt (π.at' w).C (π.at' w).C'.1 (Q - n + (B (some w)).tries) key H y (B (some w), V (some w)) =
      bookAt (π.at' w).C (π.at' w).C'.1 Q key H y (B (some w), V (some w)) := by unfold bookAt; rw [← e]
  erw [e']
  refine coupled_maps _ fun o ho => ⟨rfl, by simp only [comp_apply, update_self], by simp only [comp_apply, update_self], h.own, fun i d => ?_, h.cells, ?_, h.more⟩
  · simp only [comp_apply]
    rw [upd_ne d, upd_ne d]; exact h.rest i d
  · have a : (B (some w)).tries ≤ o.2.1.tries := (congrArg Core.tries (bookAt_core hk y _ o ho).1).ge.trans' (next_tries _ _ (core (B (some w))) _ _)
    have b : n + _ = _ + (B (some w)).tries := h.count
    have c := h.more
    show n + o.2.1.tries - (B (some w)).tries + _ = _ + o.2.1.tries
    omega
theorem sys_step (hk : KeyTest key.2) {U l} {s : π.Front} {r} (h : Tied (Q := Q) (key := key) (H := H) U l s.below r) (w : Serving D g) (x : (π.at' w).Move)
    (cap : ∀ j a, x = .commit j a → (w, a) ∈ U ∨ #U < Q) :
    Coupled (fun a b => a.1 = b.1.1 ∧ b.1.2.moves = s.moves ∧ b.1.2.served = s.served ∧ Tied (usedAfter U w x a.1) a.2 b.1.2.below b.2) 1 0
      (lawWith (π.lowL Q key H) (π.sys w x) l) (lawWith (π.lowR Q key H) (π.down Q w x s) r) := by
  rw [Plan.sys, lawWith_call, Plan.lowL_sys, down_lift, lawWith_map, lawWith_via, h.below]
  have first : Part w r ((got l.2 w).1.2, (got l.2 w).2) r :=
    ⟨h.book w, h.vault w, h.own w, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, by rw [← h.book], h.tries w⟩
  have c := (π.at' w).down_coupled Q H (key := key) (G := fun c z => lawWith (π.lowR Q key H) (lift π w c) z) (Rel := Part w r) ?_ x (s.below w) first ?_
  rotate_left
  · rintro ((z | y) | z) u z' e p
    · rw [Team.lawDown_hash, lift, Plan.ask, lawWith_call, Plan.lowR, keeps_left, crews_hash, PMF.pure_map]
      exact Coupled.pure ⟨rfl, p⟩
    · exact part_book hk p y (step_cap _ _ _ _ (by rintro a v rfl; cases e) _)
    · rw [Team.lawDown_own, lift, Plan.ask, lawWith_call, Plan.lowR, keeps_right]
      refine Coupled.map ((coupled_cell π.law' (fun c => .inr ⟨w, c⟩) (fun a b d => by simpa using d) p.own z).mono (fun a b d => ?_) le_rfl le_rfl)
      exact ⟨d.1, p.book, p.vault, d.2.1, p.rest, fun y n => (d.2.2 y (n z)).trans (p.cells y n), p.count, p.more⟩
  · intro j a v e
    refine part_book hk first _ (step_commit _ _ _ _ _ _ fun n => ?_)
    have a₁ : #U < Q := (cap j a e).resolve_left fun m => n (by rw [h.book]; exact h.used _ m)
    have a₂ := h.total
    have a₃ := h.tries w
    rw [← h.book] at a₃
    dsimp only
    constructor <;> intro <;> omega
  have k := (π.at' w).down_keeps Q H hk x (s.below w) ((got l.2 w).1.2, (got l.2 w).2) (by rw [Team.Twin, h.book]; exact h.twin w)
  refine Coupled.map ((coupled_and c k).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨rep, bl⟩, u⟩ ⟨_, z⟩ ⟨⟨rfl, p⟩, tw, mv⟩
  dsimp only at p tw mv
  rw [h.book w, p.book] at mv
  have cnt := p.count
  rw [p.book] at cnt
  have gw : got (update l.2 w (some ((bl, u.1), u.2))) w = ((bl, u.1), u.2) := by simp only [got, update_self, Option.getD_some]
  have go (v) (d : v ≠ w) : got (update l.2 w (some ((bl, u.1), u.2))) v = got l.2 v := by simp only [got, update_of_ne d]
  have ne {v} (d : v ≠ w) : some v ≠ some w := fun e => d (Option.some.inj e)
  have grow : U ⊆ usedAfter U w x rep ∧ (r.2.1.1 (some w)).committed ⊆ (z.2.1.1 (some w)).committed ∧ r.2.1.2 ≤ z.2.1.2 ∧ z.2.1.2 ≤ #(usedAfter U w x rep) ∧
      ∀ y ∈ usedAfter U w x rep, y ∈ U ∨ y.1 = w ∧ y.2 ∈ (z.2.1.1 (some w)).committed := by
    have tot := h.total
    have same (e : (core (r.2.1.1 (some w))).Same (core (z.2.1.1 (some w)))) : (r.2.1.1 (some w)).committed ⊆ (z.2.1.1 (some w)).committed ∧ z.2.1.2 = r.2.1.2 :=
      ⟨(show _ = _ from e.1).ge, by have : (z.2.1.1 (some w)).tries = (r.2.1.1 (some w)).tries := e.2; omega⟩
    cases x
    case commit j a =>
      cases rep with
      | none =>
        obtain ⟨a₁, a₂⟩ := same (mv.1.resolve_right fun e => nomatch e.2.1)
        exact ⟨Subset.rfl, a₁, a₂.ge, a₂.le.trans tot, fun _ => .inl⟩
      | some m =>
        have last : ∀ y ∈ insert (w, a) U, y ∈ U ∨ y.1 = w ∧ y.2 ∈ (z.2.1.1 (some w)).committed := fun y hy =>
          (mem_insert.1 hy).elim (fun e => .inr (by subst e; exact ⟨rfl, mv.2 rfl⟩)) .inl
        rcases mv.1 with e | ⟨n, -, e₁, e₂⟩
        · obtain ⟨a₁, a₂⟩ := same e
          exact ⟨subset_insert .., a₁, a₂.ge, a₂.le.trans (tot.trans (card_le_card (subset_insert ..))), last⟩
        · have e₂ : (z.2.1.1 (some w)).tries = (r.2.1.1 (some w)).tries + 1 := e₂
          have : #(insert (w, a) U) = #U + 1 := card_insert_of_notMem fun m => n (h.used _ m)
          exact ⟨subset_insert .., (Set.subset_insert a _).trans (show _ = _ from e₁).ge, by omega, by show _ ≤ #(insert (w, a) U); omega, last⟩
    all_goals exact ⟨Subset.rfl, (same mv).1, (same mv).2.ge, (same mv).2.le.trans tot, fun _ => .inl⟩
  refine ⟨rfl, rfl, rfl, fun y => (h.pos y).trans (p.cells (.inl y) nofun).symm, fun v => ?_, fun v => ?_, fun v => ?_, fun v y => ?_, fun v => ?_,
    by rw [(p.rest none nofun).1]; exact h.idle, grow.2.2.2.1, fun v => ?_, fun y hy => ?_⟩
  all_goals try by_cases d : v = w
  · subst d; simp only [gw, update_self]
  · simp only [go v d, update_of_ne d, h.below]
  · subst d; rw [gw]; exact p.book
  · rw [go v d, (p.rest _ (ne d)).1, h.book]
  · subst d; rw [gw]; exact p.vault
  · rw [go v d, (p.rest _ (ne d)).2, h.vault]
  · subst d; rw [gw]; exact p.own y
  · rw [go v d, p.cells _ (fun c e => d (congrArg Sigma.fst (Sum.inr.inj e))), h.own]
  · subst d; simp only [update_self, ← p.book]; exact tw
  · simp only [update_of_ne d, (p.rest _ (ne d)).1]; exact h.twin v
  · subst d; have := p.more; dsimp only; omega
  · rw [(p.rest _ (ne d)).1]; exact (h.tries v).trans grow.2.2.1
  · rcases grow.2.2.2.2 y hy with m | ⟨e, m⟩
    · by_cases d : y.1 = w
      · have := h.used y m
        rw [d] at this ⊢; exact grow.2.1 this
      · rw [(p.rest _ (ne d)).1]; exact h.used y m
    · rw [e]; exact m

end KeyMoves.OnEngine
