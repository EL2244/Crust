import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredIdeal
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredAsk` at the constants of ML-DSA-87.
/-! # The calls of the check at an honest party -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {k : Public} {J : List (B32 × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Ideal Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ} {t : CoinSt Γ × BaseSt Γ} {i : Party Γ.ρ}

theorem Rel.cases (h : Rel C K k J rs s H u t) (hi : i ∉ C) (id : B32) : (rs i id = none ∧ u.seats i id = none ∧ t.1.lam (id, i) = none ∧
    (∀ j, t.2.2.1.names (j, id, i) = none) ∧ ∀ l root e, s.1.bound (id, l, root) ≠ some (some (some i, e))) ∨
    ∃ r known trip entries, rs i id = some r ∧ u.seats i id = some (seat r known trip entries) ∧
      Sat C K i id s.2 s.1 (t.1.lam (id, i)) t.2.2.1.names r known trip entries := by
  have := h.slots i hi id
  generalize rs i id = r, u.seats i id = p at this
  rcases this with ⟨a, b, c⟩ | d
  · exact .inl ⟨rfl, rfl, a, b, c⟩
  · exact .inr ⟨_, _, _, _, rfl, rfl, d⟩
/-- The round has passed its check, if there is one. -/
def Rdy (r : Rounds Γ) (id : B32) : Prop := ∀ p ∈ r id, p.step = 7
/-- The calls that change no round. -/
def Fine (r : Rounds Γ) : Ask Γ → Prop
  | .join .. | .enter .. => False
  | .tag _ | .toss _ => True
  | x => Rdy r x.pool
theorem sim_ask (h : Rel C K k J rs s H u t) (hi : i ∉ C) (Qa Qr pair sent) (x : Ask Γ) (ok : Fine (rs i) x) :
    Sim (bot C (some i)) (low C) (adapt i pair sent (.inr x) (rs i)) s (asking C Qa Qr i sent x u) t
      fun a s' b t' => a = (b.1, rs i) ∧ Rel C K k J rs s' H b.2 t' := by
  rcases h.cases hi x.pool with ⟨e, f, -⟩ | ⟨r, known, trip, entries, e, f, d⟩
  · cases x <;> first | exact ok.elim | (simp only [Ask.pool] at e f; simp only [adapt, asking, Ask.pool, e, f]; exact Sim.pure ⟨rfl, h⟩)
  cases x <;> simp only [Ask.pool] at e f d <;> try exact ok.elim
  case toss id => simp only [adapt, asking, Ask.pool, e, f]; exact Sim.pure ⟨rfl, h⟩
  case tag id => simp only [adapt, asking, Ask.pool, e, f]; exact Sim.pure ⟨rfl, h⟩
  all_goals have st : (seat r known trip entries).step = 7 := ok r e
  case twist id n =>
    simp only [adapt, asking, Ask.pool, e, f, if_pos st]
    exact Sim.map ((sim_oracle _ h.start).mono fun _ _ _ _ e => ⟨e.1 ▸ rfl, h.still e.2⟩)
  case share id n =>
    simp only [adapt, asking, Ask.pool, e, f, if_pos st]
    obtain ⟨E, a, b⟩ := low_share hi h.start h.coins d.dealt n
    exact Sim.right_pure a (Sim.pure ⟨b ▸ rfl, h⟩)
  case prove id n ct c o ρ =>
    simp only [adapt, asking, Ask.pool, e, f, if_pos st]
    refine Sim.seq (sim_oracle _ h.start) fun w s' _ t' ⟨rfl, e'⟩ => ?_
    obtain ⟨E, a, b⟩ := low_share hi e' h.coins d.dealt n
    refine Sim.right_pure a (Sim.map_left ?_)
    have h' := h.still e'
    have tr : ((seat r known trip entries).trip n).1 = (r.coins n).link r.lam := congrArg Prod.fst (d.trip (le_of_le_of_eq (by norm_num) st.symm) n)
    have iff : (∃ e, s'.1.bound (id, i, r.own.1) = some (some (some i, e)) ∧
        ((∃ x ∈ e n, x.Proves (⟨n, ct, c, w, r.lam, o, (r.coins n).link r.lam, r.order.row⟩ : FullClaim Γ) ρ) ∨ some i = none ∧ i ∉ C)) ↔
        (∃ e, u.board.bound (id, i, r.own.1) = some (some (some i, e))) ∧ ∃ x ∈ entries n, x.Proves (Γ.row r.order.row) w c ρ (o - (E + (known n).1)) := by
      rw [h.board.own, e'.ideal, b]
      constructor
      · rintro ⟨l, hl, ⟨x, hx, p⟩ | p⟩
        · obtain ⟨-, rfl⟩ := d.bound _ _ _ hl
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
          exact ⟨⟨_, hl⟩, y, hy, p.1⟩
        · exact nomatch p.1
      · rintro ⟨⟨l, hl⟩, y, hy, p⟩
        obtain ⟨-, rfl⟩ := d.bound _ _ _ hl
        exact ⟨_, hl, .inl ⟨_, Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩, p, fun _ => rfl⟩⟩
    unfold Sim; rw [bot_ask]
    simp only [ideal₂, iff, tr]
    refine Cp.map_left (Cp.pure ⟨rfl, ?_⟩)
    by_cases y : (∃ e, u.board.bound (id, i, r.own.1) = some (some (some i, e))) ∧
      ∃ x ∈ entries n, x.Proves (Γ.row r.order.row) w c ρ (o - (E + (known n).1))
    · erw [if_pos y, if_pos y]
      exact h'.move h'.tabs (Grow.refl _) h'.coins (Later.refl _) rfl (h'.board.prove ..) (fun _ _ _ _ e => e) rfl rfl rfl
    · erw [if_neg y, if_neg y]; exact h'
  case check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt, asking, Ask.pool, e, f, if_pos st]
    cases sent l
    · exact Sim.pure ⟨rfl, h⟩
    refine Sim.seq (sim_oracle _ h.start) fun w s' _ t' ⟨rfl, e'⟩ => Sim.map_left ?_
    unfold Sim; rw [bot_ask]
    exact Cp.map_left (Cp.pure ⟨by simp only [ne_eq, h.board.proved, e'.ideal]; rfl, h.still e'⟩)
theorem signed_split (S : Finset (Party Γ.ρ)) (i) (r : Party Γ.ρ → Coin) :
    signed S i r = signed (S \ C) i r + signed S i fun l => if l ∈ C then r l else 0 := by
  have : (S \ C).erase i = {l ∈ S.erase i | l ∉ C} := by ext l; simp; tauto
  rw [signed, signed, signed, this, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by split_ifs <;> simp
theorem sim_join (h : Rel C K k J rs s H u t) (hi : i ∉ C) {Qa Qr} (sent id S B)
    (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ J.length < Qr) :
    Sim (bot C (some i)) (low C) (adapt i (fun l => K (min i l) (max i l)) sent (.inr (.join id S B)) (rs i)) s
      (asking C Qa Qr i sent (.join id S B) u) t fun a s' b t' => a.1 = b.1 ∧ Rel C K k ((id, B) :: J) (update rs i a.2) s' H b.2 t' ∧
        (∀ id' ≠ id, a.2 id' = rs i id') ∧ (a.1 = true → ∃ r ∈ a.2 id, r.step = 0) := by
  have cap : ∑ p ∈ insert (id, B) u.joins.toFinset, p.2.size ≤ Qa ∧ u.joins.length < Qr :=
    ⟨(sum_le_sum_of_subset (insert_subset_insert _ fun x hx => List.mem_toFinset.2 (h.joins.subset (List.mem_toFinset.1 hx)))).trans caps.1,
      h.joins.length_le.trans_lt caps.2⟩
  simp only [adapt, asking, if_pos cap]
  refine Sim.seq (sim_take h i id S B) ?_
  rintro a s₁ _ t₁ ⟨rfl, h₁, f⟩
  cases a with
  | none => exact Sim.pure ⟨rfl, by rw [update_eq_self]; exact h₁.more (List.sublist_cons_self ..), fun _ _ => rfl, nofun⟩
  | some v =>
  obtain ⟨new, P, sh, e, rfl, rfl, tk, a, rfl⟩ := f v rfl
  rcases h₁.cases hi id with ⟨-, -, lam, names, bound⟩ | ⟨r, _, _, _, e, -⟩
  swap; · exact nomatch (new hi).symm.trans e
  refine Sim.seq (Sim.each (Inv := Still K H t₁.2.2.1.names s₁.1 t₁.1 s₁.2) (Le := fun s s' => Grow s.2 s'.2) (fun _ => Grow.refl _)
    (fun _ _ _ => Grow.trans) (E := fun n (a b : Party Γ.ρ → Coin) s => ∀ l, b l = (if l ∈ C then a l else 0) ∧
      (l ∈ P.set.erase i → s.2 (.inr (.inr (padAt K id i l n))) = some (a l)))
    (fun _ _ _ _ _ g x l => ⟨(x l).1, fun m => g _ _ ((x l).2 m)⟩) (fun n s t e => ?_) h₁.start) fun p s₂ q t₂ y => ?_
  · refine Sim.each (Le := fun s s' => Grow s.2 s'.2) (fun _ => Grow.refl _) (fun _ _ _ => Grow.trans)
      (E := fun l (a b : Coin) s => b = (if l ∈ C then a else 0) ∧ (l ∈ P.set.erase i → s.2 (.inr (.inr (padAt K id i l n))) = some a))
      (fun _ _ _ _ _ g x => ⟨x.1, fun m => g _ _ (x.2 m)⟩) (fun l s t e => Sim.ite Iff.rfl (fun m => ?_) fun m => ?_) e
    · have ne := (ne_of_mem_erase m).symm
      have := sim_read (C := C) (w := some i) (padAt K id i l n) e
      split_ifs with bad
      · exact .congr_right (low_known ne bad _ _ e.tabs.key) (this.mono fun _ _ _ _ x => ⟨x.1, x.2.1, x.2.2.1.symm, fun _ => x.2.2.2⟩)
      · exact .map_right (.congr_right (low_touch ne _ _ e.tabs.key) (.map_right (this.mono fun _ _ _ _ x => ⟨x.1, x.2.1, rfl, fun _ => x.2.2.2⟩)))
    · exact Sim.pure ⟨e, Grow.refl _, (ite_self _).symm, fun m' => absurd m' m⟩
  obtain ⟨e₂, -, x⟩ := y
  refine Sim.pure ⟨rfl, ?_, ?_, ?_⟩
  · refine h₁.sit e₂.tabs e₂.grow (fun _ _ => rfl) (by rw [e₂.ideal, e₂.coins, h₁.coins]) (e₂.ideal ▸ Later.refl _) (fun _ _ => by rw [e₂.coins])
      (e₂.ideal ▸ h₁.board) (fun _ _ _ _ _ f => e₂.ideal ▸ f) rfl ⟨?_, nofun, fun _ => e₂.coins ▸ lam, names _, names _, names _,
      fun l root e f => absurd (e₂.ideal ▸ f) (bound l root e)⟩ rfl (h₁.joins.cons_cons _)
    refine ⟨P, sh, fun n => if m : n < _ then p ⟨n, m⟩ else 0, e₂.ideal ▸ e, rfl, rfl, tk, a, fun n m l hl => ?_, fun n => ?_⟩
    · simp only [dif_pos m]; exact (x ⟨n, m⟩ l).2 (erase_subset_erase _ sdiff_subset hl)
    · dsimp only; split_ifs with m
      · rw [signed_split (C := C), add_assoc, funext fun l => (x ⟨n, m⟩ l).1]
      · rw [add_zero]
  · exact fun _ ne => update_of_ne ne ..
  · exact fun _ => ⟨_, update_self .., rfl⟩
theorem sim_commit {α β : Type} {f : Dig → Calls₂ Γ α} {g : Dig × Ideal Γ → Low Γ β} {Post id e e'} {w : Ideal Γ} (next : ∀ root,
    Sim (bot C (some i)) (low C) (f root)
      ({ s.1 with bound := update s.1.bound (id, i, root) ((s.1.bound (id, i, root)).or (some (some (some i, e)))) }, s.2)
      (g (root, { w with bound := update w.bound (id, i, root) ((w.bound (id, i, root)).or (some (some (some i, e')))) })) t Post) :
    Sim (bot C (some i)) (low C) (ask₂ (.commit id e) >>= f) s (sample (ideal₂ (· ∈ C) (some i) (.commit id e') w) >>= g) t Post := by
  unfold Sim
  rw [lawWith_seq, bot_ask, lawWith_sample_seq]
  simp only [ideal₂, Option.elim_some, PMF.map_comp, PMF.bind_map]
  exact Cp.draw _ fun root _ => next root
theorem sim_enter (h : Rel C K k J rs s H u t) (hi : i ∉ C) (Qa Qr pair sent id e) (new : ∃ r ∈ rs i id, r.step = 0) :
    Sim (bot C (some i)) (low C) (adapt i pair sent (.inr (.enter id e)) (rs i)) s (asking C Qa Qr i sent (.enter id e) u) t
      fun a s' b t' => Rel C K k J (update rs i a.2) s' H b.2 t' ∧ ∀ id' ≠ id, a.2 id' = rs i id' := by
  obtain ⟨r, hr, st⟩ := new
  rcases h.cases hi id with ⟨e, -⟩ | ⟨r', known, trip, entries, e', f, d⟩
  · exact nomatch e.symm.trans hr
  cases e'.symm.trans hr
  simp only [adapt, asking, Ask.pool, e', f, if_pos (show (seat r known trip entries).step = 0 from st)]
  have n₀ := d.toss; have n₁ := d.check; rw [if_pos st] at n₀ n₁
  refine sim_commit fun root => ?_
  refine .congr_left (Prog.Same.right _ (fun a => Prog.Same.sample_comm _ _ _) _ _ _) ?_
  refine sim_made (0, id, i) 0 n₀ (fun a t => sim_oracle (.tossCommit id i a)) ⟨rfl, rfl, h.tabs, Grow.refl _⟩ fun a v s₁ t₁ e₁ => ?_
  refine sim_made (1, id, i) 0 (by rwa [update_of_ne (by simp)]) (fun a t => sim_oracle (.checkCommit id i a)) e₁ fun b w s₂ t₂ e₂ => ?_
  refine Sim.pure ⟨h.sit (known := known) (trip := trip) (entries := e) e₂.tabs e₂.grow (fun x ne => ?_) (by rw [e₂.ideal, e₂.coins]; exact h.coins)
    (by rw [e₂.ideal]; exact Later.refl _) (fun _ _ => by rw [e₂.coins]) ?_ (fun l hl y x ne f => ?_) rfl ⟨?_, fun a => absurd a (by simp),
      fun _ => e₂.coins ▸ d.lam (by omega), by simp, by simp, ?_, fun l y x f => ⟨by simp, ?_⟩⟩ rfl h.joins, fun _ ne => update_of_ne ne ..⟩
  · rw [update_of_ne, update_of_ne] <;> (rintro rfl; exact ne rfl)
  · have := h.board.bind (id, i, root) (some (some i, leaves r.coins e))
    rw [Option.map_some, strip, if_neg (by simp [hi])] at this; rw [e₂.ideal]; exact this
  · rw [e₂.ideal] at f
    by_cases a : y = (id, i, root)
    · subst a; exact or_bound (fun a => by cases a; exact ne rfl) f
    · exact (update_of_ne a ..).symm.trans f
  · exact d.dealt.keep e₂.grow (by rw [e₂.ideal]; exact Later.refl _)
  · have := d.salt; rw [if_pos (by omega)] at this; simpa using this
  · rw [e₂.ideal] at f
    by_contra ne
    exact (d.bound _ _ _ (or_bound (fun a => by cases a; exact ne rfl) f)).1 st

end Glaze.Game.Hybrid.Lay
