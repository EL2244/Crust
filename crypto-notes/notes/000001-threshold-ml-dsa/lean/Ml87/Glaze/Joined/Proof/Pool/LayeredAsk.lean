import Ml87.Glaze.Joined.Proof.Pool.LayeredIdeal
import Ml87.Glaze.Joined.Proof.Relation.Roots
-- A copy of `Glaze.Joined.Proof.Pool.LayeredAsk` at the constants of ML-DSA-87.
/-! # The calls of the check at an honest party -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {k : Public} {J : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Shared Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ} {t : CoinSt Γ × BaseSt Γ} {i : Party Γ.ρ}

/-- The step and the order of each round. -/
abbrev Outline (Γ : Setting) := Sid → Option (ℕ × Order Γ)
def outline (r : Rounds Γ) : Outline Γ := fun id => (r id).map fun p => (p.step, p.order)
/-- The round has passed its check, if there is one. -/
def Rdy (o : Outline Γ) (id : Sid) : Prop := ∀ p ∈ o id, p.1 = 5
def Within (o : Outline Γ) (id : Sid) (n : ℕ) : Prop := Rdy o id ∧ ∀ p ∈ o id, n < p.2.size
/-- The calls that change no step. -/
def Fine (i : Party Γ.ρ) (o : Outline Γ) : Ask Γ → Prop
  | .join .. | .enter .. => False
  | .tag _ | .toss .. | .name .. => True
  | .share id n => Within o id n
  | .prove id x _ => Within o id x.n ∧ x.who = i
  | x => Rdy o x.pool
theorem sim_claim {N z c T₀ w} (h : Still K H N z c T₀ s t) (r : Round Γ) (x : Claimed Γ) : Sim (bot ν C w) (low C) (r.claim ora₂ x) s (r.claim oracle x) t
    fun a s' b t' => a = b ∧ Still K H N z c T₀ s' t' ∧ ∃ ω Υ, s'.2 (.inr (.inr (.tie r.seed x.who))) = some Υ ∧
      a = ⟨x.n, x.ct, x.pick, ω, r.lam, Υ, r.ties x.who, x.o, x.link, r.order.row⟩ :=
  .seq (sim_oracle _ h) fun _ _ _ _ ⟨a, h⟩ => a ▸ .seq (sim_oracle _ h) fun _ _ _ _ ⟨a, h⟩ => a ▸ .seq (sim_read _ h) fun _ _ _ _ ⟨h, _, a, b⟩ =>
    a ▸ .pure ⟨rfl, h, _, _, b, rfl⟩
/-- The relation on a block of an honest party. -/
theorem proves_iff {y : Sheet} {κ μ} {entries : ℕ → Option Entry} (short : Short κ) (whole : ∀ n, ∀ x ∈ entries n, x.κ = κ) (a : y.hat = hat κ) (b : y.ν = μ)
    (leaf : ∀ n, (y.leaf n).map (·.entry) = entries n) {q : FullClaim Γ} (tie : q.t = μ + q.Υ *ᵥ hat κ) (c : Quartet) (ρ) :
    (∃ x, (y.holding c).Proves x q ρ) ↔ q.link = linkOf q.lam c.1 c.2 ∧ ∃ e ∈ entries q.n, e.Proves (Γ.line q.row) q.w q.pick.2 ρ (q.o - c.1 (Fin.ofNat _ q.n)) := by
  constructor
  · rintro ⟨_, hx, -, l, -, p⟩
    obtain ⟨x, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have e : entries q.n = some x.entry := by rw [← leaf, hy]; rfl
    cases whole _ _ e
    exact ⟨l, _, e, p _ short a.symm⟩
  · rintro ⟨l, e, he, p⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((leaf _).trans he)
    refine ⟨_, Option.map_eq_some_iff.2 ⟨x, hx, rfl⟩, by rw [mul_pow]; exact p.1.2.2.1.2, l, by rw [tie, ← a, ← b]; rfl, fun κ' sh f => ?_⟩
    cases Relation.hat_injective sh short (f.trans a)
    cases whole _ _ he
    exact p
theorem sim_ask (h : Rel C K k J rs s H u t) (hi : i ∉ C) (Qa pair marked) (x : Ask Γ) (ok : Fine i (outline (rs i)) x) :
    Sim (bot ν C (some i)) (low C) (adapt true i pair marked (.inr x) (rs i)) s (asking ν C Qa i marked x u) t
      fun a s' b t' => a.1 = b.1 ∧ outline a.2 = outline (rs i) ∧ Rel C K k J (update rs i a.2) s' H b.2 t' := by
  have stay {s t} (h : Rel C K k J rs s H u t) : outline (rs i) = outline (rs i) ∧ Rel C K k J (update rs i (rs i)) s H u t := ⟨rfl, by rwa [update_eq_self]⟩
  rcases h.cases hi x.pool with ⟨e, f, -⟩ | ⟨r, v, e, f, d⟩
  · cases x <;> first | exact ok.elim | (simp only [Ask.pool] at e f; simp only [adapt, asking, Ask.pool, e, f]; exact Sim.pure ⟨by trivial, stay h⟩)
  have mem : (r.step, r.order) ∈ outline (rs i) x.pool := by rw [outline, e]; rfl
  cases x <;> simp only [Ask.pool] at e f d mem <;> (try exact ok.elim) <;> simp only [adapt, asking, Ask.pool, e, f]
  case toss | name | tag => exact Sim.pure ⟨by trivial, stay h⟩
  case spin id b =>
    rw [if_pos (show (seat r v).step = 5 from ok _ mem)]
    refine Sim.seq (sim_oracle _ h.start) ?_
    rintro _ s₁ _ t₁ ⟨rfl, e₁⟩
    refine Sim.seq (Sim.each_eq (fun _ _ _ => sim_oracle _) e₁) ?_
    rintro _ s₂ _ t₂ ⟨rfl, e₂⟩
    exact .pure ⟨rfl, stay (h.still e₂)⟩
  case share id n =>
    rw [if_pos (show (seat r v).step = 5 from ok.1 _ mem)]
    obtain ⟨E, a, b⟩ := low_share hi h.tabs (h.coins ▸ d.dealt) (h.coins ▸ (d.coins (ok.1 _ mem)).1) (ok.2 _ mem)
    exact Sim.right_pure a (Sim.pure ⟨congrArg some b.symm, stay h⟩)
  case link id g =>
    rw [if_pos (show (seat r v).step = 5 from ok _ mem)]
    exact .pure ⟨by simp only [seat, (d.coins (ok _ mem)).2], stay h⟩
  case check id y =>
    have st : (seat r v).step = 5 := ok _ mem
    cases marked y.who
    swap; · simp only [if_true, not_true, and_false, if_false]; exact Sim.pure ⟨rfl, stay h⟩
    simp only [st, Bool.false_eq_true, if_false, not_false_iff, and_self, if_true]
    rw [← bind_pure_comp (x := Round.claim ..)]
    refine Sim.seq (sim_claim h.start r y) ?_
    rintro q s' _ t' ⟨rfl, e', -⟩
    refine .map_left (.of_laws (bot_post ..) rfl (Cp.map_left (Cp.pure ⟨?_, stay (h.still e')⟩)))
    simp only [ne_eq, h.board.proved, e'.ideal]; rfl
  case prove id x ρ =>
    obtain ⟨⟨st, lt⟩, who⟩ := ok
    replace st : r.step = 5 := st _ mem
    rw [if_pos (show (seat r v).step = 5 from st), if_pos d.late]
    refine Sim.seq (sim_claim h.start r x) ?_
    rintro q s' _ t' ⟨rfl, e', ω, Υ, tie, hq⟩
    replace h := h.still e'
    replace d := h.sat hi e f
    obtain ⟨E, a, b⟩ := low_share hi h.tabs (h.coins ▸ d.dealt) (h.coins ▸ (d.coins st).1) (lt _ mem)
    refine Sim.right_pure a ?_
    have tie : q.t = r.ν + q.Υ *ᵥ hat r.κ := by
      obtain ⟨-, -, Υ', c, c'⟩ := d.linked (by omega)
      rw [who, c] at tie; cases tie; rw [hq, ← c', ← d.ties (by omega), who]
    have iff : (∃ y' y, s'.1.2.bound (r.node id i x.n) = some (some (some i, y)) ∧ (y.holding (r.coins (x.n / 4))).Proves y' q ρ) ↔
        (∃ y, u.board.bound (r.node id i x.n) = some (some (some i, y))) ∧ x.link = v.mine (x.n / 4) ∧
          ∃ e ∈ v.entries x.n, e.Proves r.order.line q.w x.pick.2 ρ (x.o - (E + (v.known (x.n / 4)).1 (Fin.ofNat _ x.n))) := by
      rw [own (h.board.bound _), b, (d.coins st).2, exists_comm, ← exists_and_right]
      refine exists_congr fun y => exists_and_left.trans (and_congr_right fun c => ?_)
      obtain ⟨-, c₁, c₂, c₃⟩ := d.bound.node _ _ _ _ c
      rw [proves_iff d.bound.short d.bound.whole c₁ c₂ c₃ tie, hq]; rfl
    have fin (z : Board Γ) (u' : Up Γ) (y : Trial) (b : Boards C z u'.board) (c : ∀ l id, Kept s'.1.2 z id l) (p : u'.seats = (u.sit i id (seat { r with trial := y } v)).seats)
        (tr : u'.tr = u.tr) (j : u'.joins = u.joins) : outline (update (rs i) id (some { r with trial := y })) = outline (rs i) ∧
          Rel C K k J (update rs i (update (rs i) id (some { r with trial := y }))) ((s'.1.1, z), s'.2) H u' t' := by
      refine ⟨funext fun id' => ?_, h.sit h.tabs (Grow.refl _) (fun _ _ => rfl) h.coins (Later.refl _) (fun _ _ => rfl) b (fun _ _ _ _ => c ..) p ?_ tr (j ▸ h.joins)⟩
      · by_cases a : id' = id
        · subst a; simp only [outline, update_self, e]; rfl
        · simp only [outline, update_of_ne a]
      · have := d.keep (z' := (s'.1.1, z)) (Grow.refl _) (Later.refl _) (c ..)
        exact ⟨this.1, this.2, this.3, this.4, this.5, this.6, this.7, this.8, this.9, this.10⟩
    unfold Sim; rw [lawWith_seq, bot_post]
    simp only [board, if_pos (show ∃ j ∈ some i, j ∉ C from ⟨i, rfl, hi⟩), Option.elim_some, dite_eq_ite, iff, reduceCtorEq, false_and, if_false]
    by_cases y : (∃ y, u.board.bound (r.node id i x.n) = some (some (some i, y))) ∧ x.link = v.mine (x.n / 4) ∧
      ∃ e ∈ v.entries x.n, e.Proves r.order.line q.w x.pick.2 ρ (x.o - (E + (v.known (x.n / 4)).1 (Fin.ofNat _ x.n)))
    · erw [if_pos y, if_pos y]
      simp only [PMF.map_comp, PMF.bind_map]
      refine Cp.draw _ fun τ _ => .pure ⟨rfl, ?_⟩
      dsimp only [Function.comp]; split_ifs
      · exact fin _ _ _ h.board (fun _ _ => Kept.refl ..) rfl rfl rfl
      · exact fin _ _ _ (h.board.prove ..) (fun _ _ => Kept.refl ..) rfl rfl rfl
    · erw [if_neg y, if_neg y]
      erw [PMF.pure_map, PMF.pure_bind]
      simp only [if_true, pure_bind]
      exact Cp.pure ⟨rfl, fin _ _ _ h.board (fun _ _ => Kept.refl ..) rfl rfl rfl⟩
theorem signed_split (S : Finset (Party Γ.ρ)) (i) (r : Party Γ.ρ → Quartet) :
    signed S i r = signed (S \ C) i r + signed S i fun l => if l ∈ C then r l else 0 := by
  have : (S \ C).erase i = {l ∈ S.erase i | l ∉ C} := by ext l; simp; tauto
  rw [signed, signed, signed, this, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by split_ifs <;> simp
theorem short_zero : Short 0 := fun t => by split_ifs <;> simp
theorem sim_join (h : Rel C K k J rs s H u t) (hi : i ∉ C) {Qa} (marked id S B) (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ B.blocks ≠ 0) :
    Sim (bot ν C (some i)) (low C) (adapt true i (fun l => K (min i l) (max i l)) marked (.inr (.join id S B)) (rs i)) s
      (asking ν C Qa i marked (.join id S B) u) t fun a s' b t' => a.1 = b.1 ∧ Rel C K k ((id, B) :: J) (update rs i a.2) s' H b.2 t' ∧
        (∀ id' ≠ id, a.2 id' = rs i id') ∧ (a.1 = true → ∃ r ∈ a.2 id, r.step = 0 ∧ r.order = B) := by
  have cap : ∑ p ∈ insert (id, B) u.joins.toFinset, p.2.size ≤ Qa :=
    (sum_le_sum_of_subset (insert_subset_insert _ fun x hx => List.mem_toFinset.2 (h.joins.subset (List.mem_toFinset.1 hx)))).trans caps.1
  have stay {s t} (h : Rel C K k J rs s H u t) : Rel C K k ((id, B) :: J) (update rs i (rs i)) s H u t ∧ (∀ id' ≠ id, rs i id' = rs i id') ∧
      (false = true → ∃ r ∈ rs i id, r.step = 0 ∧ r.order = B) := ⟨by rw [update_eq_self]; exact h.more (List.sublist_cons_self ..), fun _ _ => rfl, nofun⟩
  simp only [adapt, asking]
  rcases h.cases hi id with ⟨-, f, lam, names, bound⟩ | ⟨r, v, -, f, d⟩
  swap
  · obtain ⟨P, -, e, -, -, tk, -⟩ := d.dealt
    rw [if_neg (by simp [f])]
    refine .left_pure (a := none) (s' := s) ((bot_run ..).trans ?_) (.pure ⟨rfl, stay h⟩)
    simp only [e, Option.elim_some, tk, not_true, and_false, if_false]; exact PMF.pure_map ..
  rw [if_pos ⟨cap, caps.2, f⟩]
  refine sim_run h rfl fun r hr h₁ => ?_
  rw [(PMF.mem_support_pure_iff ..).1 hr] at h₁ ⊢
  rcases e : s.1.1 id with _ | P <;> simp only [e, Option.elim_some, Option.elim_none] at h₁ ⊢
  · exact .pure ⟨rfl, stay h₁⟩
  by_cases m : P.set = S ∧ P.order = B.bare ∧ i ∈ S ∧ i ∈ P.admitted ∧ i ∉ P.taken <;> simp only [m, if_true, if_false, and_self, not_false_iff] at h₁ ⊢
  swap; · exact .pure ⟨rfl, stay h₁⟩
  refine Sim.seq (Sim.each (Le := fun s s' => Grow s.2 s'.2) (fun _ => Grow.refl _)
    (fun _ _ _ => Grow.trans) (E := fun n (a b : Party Γ.ρ → Quartet) s => ∀ l, b l = (if l ∈ C then a l else 0) ∧
      (l ∈ S.erase i → s.2 (.inr (.inr (padAt K id i l n))) = some (a l)))
    (fun _ _ _ _ _ g x l => ⟨(x l).1, fun m => g _ _ ((x l).2 m)⟩) (fun n s t e => ?_) h₁.start) fun p s₂ q t₂ y => ?_
  · refine Sim.each (Le := fun s s' => Grow s.2 s'.2) (fun _ => Grow.refl _) (fun _ _ _ => Grow.trans)
      (E := fun l (a b : Quartet) s => b = (if l ∈ C then a else 0) ∧ (l ∈ S.erase i → s.2 (.inr (.inr (padAt K id i l n))) = some a))
      (fun _ _ _ _ _ g x => ⟨x.1, fun m => g _ _ (x.2 m)⟩) (fun l s t e => Sim.ite Iff.rfl (fun m => ?_) fun m => ?_) e
    · have ne := (ne_of_mem_erase m).symm
      have := sim_read (ν := ν) (C := C) (w := some i) (padAt K id i l n) e
      split_ifs with bad
      · exact .congr_right (low_known ne bad _ _ e.tabs.key) (this.mono fun _ _ _ _ x => ⟨x.1, x.2.1, x.2.2.1.symm, fun _ => x.2.2.2⟩)
      · exact .map_right (.congr_right (low_touch ne _ _ e.tabs.key) (.map_right (this.mono fun _ _ _ _ x => ⟨x.1, x.2.1, rfl, fun _ => x.2.2.2⟩)))
    · exact Sim.pure ⟨e, Grow.refl _, (ite_self _).symm, fun m' => absurd m' m⟩
  obtain ⟨e₂, -, x⟩ := y
  refine Sim.pure ⟨rfl, ?_, fun _ ne => update_of_ne ne .., fun _ => ⟨_, update_self .., rfl, rfl⟩⟩
  refine h₁.sit (e := ⟨padWith 0 fun g => signed S i (q g), 0, 0, fun _ => none⟩) e₂.tabs e₂.grow (fun _ _ => rfl) (by rw [e₂.ideal, e₂.coins]) (e₂.ideal ▸ Later.refl _) (fun _ _ => by rw [e₂.coins])
    (e₂.ideal ▸ h₁.board) (fun _ _ _ _ => e₂.ideal ▸ Kept.refl ..) rfl ⟨rfl, ?_, fun _ => zero_add _, nofun, nofun, fun _ => e₂.coins ▸ lam, nofun, nofun, names,
      e₂.ideal ▸ bound.keep (Kept.refl ..) False.elim⟩ rfl (h₁.joins.cons_cons _)
  refine ⟨_, padWith 0 p, by rw [e₂.ideal]; exact update_self .., rfl, rfl, mem_insert_self .., m.2.2.1, fun n m l hl => ?_, fun n => ?_⟩
  · simp only [padWith, dif_pos m]; exact (x ⟨n, m⟩ l).2 (erase_subset_erase _ sdiff_subset hl)
  · simp only [padWith]; split_ifs with m
    · rw [signed_split (C := C), funext fun l => (x ⟨n, m⟩ l).1]
    · rw [add_zero]
/-- The board after a commitment of party `i`. -/
def bound (z : Board Γ) (id : Sid) (i : Party Γ.ρ) (x : List Seed × Seed) (y : Sheet) (v : (Fin 128 → ℤ) × Four) : Board Γ := { z with
  bound := fun r => if r.1 = id ∧ r.2.1 = i ∧ x.1[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some (some (some i, y))) else z.bound r
  keyed := update z.keyed (id, i, x.2) ((z.keyed (id, i, x.2)).or (some (some (some i, v)))) }
theorem sim_commit {α β : Type} {f : List Seed × Seed → Calls₂ Γ α} {g : (List Seed × Seed) × Up Γ → Low Γ β} {Post id B κ μ e} (next : ∀ x,
    Sim (bot ν C (some i)) (low C) (f x) ((s.1.1, bound s.1.2 id i x ⟨hat κ, μ, fun n => (e n).map fun l : Leaf => { l with entry.d := 1 }⟩ (κ, μ)), s.2)
      (g (x, { u with board := bound u.board id i x ⟨hat 0, 0, fun _ => none⟩ (0, 0) })) t Post) :
    Sim (bot ν C (some i)) (low C) (post₂ (.commit id B κ μ e) >>= f) s (posting ν C (some i) (.commit id B 0 0 fun _ => none) u >>= g) t Post := by
  unfold Sim; rw [lawWith_seq, bot_post, posting, bind_map_left, lawWith_sample_seq]
  simp only [board, Option.elim_some, PMF.map_comp, PMF.bind_map]
  exact Cp.draw _ fun x _ => next _
theorem sim_enter (h : Rel C K k J rs s H u t) (hi : i ∉ C) (Qa pair marked id e) {r} (hr : rs i id = some r) (st : r.step = 0) (short : Short ((e 0).elim 0 (·.entry.κ)))
    (whole : ∀ n, ∀ x ∈ e n, x.entry.d = 1 ∧ x.entry.κ = (e 0).elim 0 (·.entry.κ)) :
    Sim (bot ν C (some i)) (low C) (adapt true i pair marked (.inr (.enter id e)) (rs i)) s (asking ν C Qa i marked (.enter id e) u) t
      fun a s' b t' => Rel C K k J (update rs i a.2) s' H b.2 t' ∧ (∀ id' ≠ id, a.2 id' = rs i id') ∧ ∀ p ∈ a.2 id, p.order = r.order := by
  rcases h.cases hi id with ⟨e, -⟩ | ⟨r', v, e', f, d⟩
  · exact nomatch e.symm.trans hr
  cases e'.symm.trans hr
  simp only [adapt, asking, Ask.pool, e', f, if_pos (show (seat r v).step = 0 from st)]
  refine sim_mask i id (d.cells.trans (if_pos st)) h.start fun μ t₁ e₁ => sim_commit fun x => ?_
  refine sim_made i id (update_self ..) (s := (_, s.2)) ⟨rfl, e₁.coins, e₁.tabs, e₁.grow⟩ fun a c s₂ t₂ e₂ => ?_
  have old := d.bound
  refine Sim.pure ⟨h.sit (e := { v with entries := fun n => (e n).map (·.entry) }) e₂.tabs e₂.grow (fun x ne => by simp only [update_of_ne ne])
    (by rw [e₂.ideal, e₂.coins]; exact h.coins) (by rw [e₂.ideal]; exact Later.refl _) (fun _ _ => by rw [e₂.coins]) ?_ (fun l hl id' ne => ?_) rfl
    ⟨d.late, d.dealt.keep e₂.grow (by rw [e₂.ideal]; exact Later.refl _), fun _ => d.early (by omega), nofun, by simp, fun _ => e₂.coins ▸ d.unlinked (by omega), by simp, by simp,
      by simp, short, fun n x hx => ?_, fun l b c y f => ⟨by simp, ?_⟩, fun l c y f => ⟨by simp, ?_⟩⟩ rfl h.joins, fun _ ne => update_of_ne ne .., ?_⟩
  · rw [e₂.ideal]
    exact ⟨fun y => ite_or_map (h.board.bound y) (by simp [strip, hi]), fun y => update_or_map (h.board.keyed y) (by simp [strip, hi]), h.board.proved, h.board.tied⟩
  · rw [e₂.ideal]
    exact ⟨fun _ _ _ _ => ite_or_old fun m a => ne (by cases a; exact congrArg (·, _) m.1), fun _ _ _ => update_or_old fun m a => ne (by cases a; cases m; rfl)⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact (whole n y hy).2
  · rw [e₂.ideal] at f
    by_contra ne
    refine (old.node _ _ _ _ (ite_or_old (fun _ a => ne ?_) f)).1 st
    obtain rfl := (Prod.mk.inj (Option.some.inj (Option.some.inj a))).2
    refine ⟨rfl, rfl, fun n => ?_⟩
    rcases a : e n with _ | y <;> simp only [a, Option.map_some, Option.map_none]
    rw [← (whole n _ a).1]
  · rw [e₂.ideal] at f
    by_contra ne
    exact (old.key _ _ _ (update_or_old (fun _ a => ne (by cases a; rfl)) f)).1 st
  · intro p hp; cases (update_self ..).symm.trans hp; rfl

end Glaze.Game.Joined.Hybrid.Lay
