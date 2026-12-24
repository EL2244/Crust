import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameBoard
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimPoolIdeal` at the constants of ML-DSA-87.
/-! # The last hop: moves of the network on the coins and on the board -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {s : Left Γ} {t : Right Γ}

theorem pmf_pure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem pmf_bind {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem left_ideal (c x) (s : Left Γ) : left C Qa Qs Qr k (.ideal c x) s =
    (lawWith (lowL C) (upper C Qa Qr (.ideal c x) s.up) s.2.2.2).map fun r => (r.1.1, s.1, s.hash, r.1.2, r.2) := by
  simp only [left, under, calling, lawWith_map, mid, lawWith_call, top_mid, PMF.map_comp]; rfl
theorem right_ideal {c} (h : ∀ i ∈ c, i ∈ C) (x) (t : Right Γ) : right C Qa Qs Qr k (.ideal c x) t =
    (ideal₂ (· ∈ C) c x t.stand.ideal).map fun r => (some r.1, (t.log, t.st, { t.stand with ideal := r.2 }), t.2) := by
  simp only [right, under, standing]
  rw [if_pos h]
  simp only [below, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
/-- The moves that do not read the coins. -/
def OnBoard : Option (Party Γ.ρ) → Ask₂ Γ → Prop
  | none, .make .. | some _, .take .. => False
  | _, _ => True
theorem left_board {c} (h : ∀ i ∈ c, i ∈ C) {x} (b : OnBoard c x) (s : Left Γ) : left C Qa Qs Qr k (.ideal c x) s =
    (ideal₂ (· ∈ C) c x s.up.board).map fun r => (some r.1, s.1, s.hash, { s.up with board := r.2 }, s.2.2.2) := by
  rw [left_ideal]
  cases c <;> cases x <;> first
    | exact b.elim
    | (simp only [upper]; rw [if_pos h]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl)
theorem ideal_board {c : Option (Party Γ.ρ)} {x} (b : OnBoard c x) (I : Ideal Γ) (z) :
    ideal₂ (· ∈ C) c x { I with coins := z } = (ideal₂ (· ∈ C) c x I).map fun r => (r.1, { r.2 with coins := z }) := by
  cases c <;> cases x <;> first
    | exact b.elim
    | (simp only [ideal₂, pmf_pure, PMF.pure_map, Option.elim_none, Option.elim_some, PMF.map_comp, reduceCtorEq, false_and,
        if_false]; first | done | rfl | (split_ifs <;> rfl))
theorem or_keeps {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (v) (r : α) (h : f r ≠ none) :
    update f a ((f a).or v) r = f r := by
  by_cases e : r = a
  · subst e; obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h; simp [e]
  · exact update_of_ne e ..
theorem proves_shown {v : Leaf} {z z' : FullClaim Γ} (e : z.shown = z'.shown) {r} (h : v.Proves z' r) : v.Proves z r := by
  obtain ⟨n, ct, c, w, lam, o, link, size⟩ := z
  obtain ⟨n', ct', c', w', lam', o', link', size'⟩ := z'
  simp only [FullClaim.shown, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e₁, e₂, e₃, rfl, rfl, rfl, rfl⟩ := e
  simpa only [Leaf.Proves, Entry.Proves, Entry.InRange, Entry.top, Entry.shell, e₁, e₂, e₃] using h
theorem Rel.bind (h : Rel C k s t) (r v) :
    Rel C k (s.1, s.hash, { s.up with board := { s.up.board with bound := update s.up.board.bound r ((s.up.board.bound r).or v) } }, s.2.2.2)
      ((t.log, t.st, { t.stand with ideal := { s.up.board with
        bound := update s.up.board.bound r ((s.up.board.bound r).or v), coins := t.stand.ideal.coins } }), t.2) :=
  h.board _ h.tables.empty (or_keeps _ r v) (fun r' x e => (or_keeps _ r v r' (h.seats.rooted r' x e)).trans_ne (h.seats.rooted r' x e))
    (fun r' x y e c => by
      obtain ⟨c, f, a, b⟩ := h.seats.sound r' x y e c
      exact ⟨c, f, (or_keeps _ r v r' (by simp [a])).trans a, b⟩) fun _ _ _ _ _ _ e => e
theorem Rel.still (h : Rel C k s t) : Rel C k (s.1, s.hash, { s.up with board := s.up.board }, s.2.2.2)
    ((t.log, t.st, { t.stand with ideal := { s.up.board with coins := t.stand.ideal.coins } }), t.2) :=
  h.board _ h.tables.empty (fun _ _ => rfl) h.seats.rooted h.seats.sound fun _ _ _ _ _ _ e => e
theorem board_keeps (h : Rel C k s t) {c} (hc : ∀ i ∈ c, i ∈ C) {x} (b : OnBoard c x) : ∀ r ∈ (ideal₂ (· ∈ C) c x s.up.board).support,
    Rel C k (s.1, s.hash, { s.up with board := r.2 }, s.2.2.2)
      ((t.log, t.st, { t.stand with ideal := { r.2 with coins := t.stand.ideal.coins } }), t.2) := by
  intro r hr
  cases x
  case make =>
    cases c
    · exact b.elim
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      simpa only [reduceCtorEq, false_and, if_false] using h.still
  case take =>
    cases c
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.still
    · exact b.elim
  case commit =>
    cases c
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.still
    · obtain ⟨root, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h.bind ..
  case bind => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.bind ..
  case accept => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.bind ..
  case verify => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.still
  case prove root z radius =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs with ok
    swap; · exact h.still
    obtain ⟨e, he, ok⟩ := ok
    refine h.board _ h.tables.empty (fun _ _ => rfl) (fun r x ne => ?_) (fun r x y a bad => ?_) fun l id p x hp one ne => ?_
    · by_cases q : (r, x) = (root, z.shown)
      · cases q; simp [he]
      · exact h.seats.rooted r x ((update_of_ne q ..).symm.trans_ne ne)
    · by_cases q : (r, x) = (root, z.shown)
      · cases q
        obtain rfl : radius = y := by simpa using a
        obtain ⟨v, hv, ok⟩ := ok.resolve_right fun e => e.2 bad
        exact ⟨c, e, he, fun z' q => ⟨v, by rw [show z'.n = z.n from congrArg Prod.fst q]; exact hv, proves_shown q ok⟩⟩
      · exact h.seats.sound r x y ((update_of_ne q ..).symm.trans a) bad
    · by_cases q : ((id, l, p.own.1), x) = (root, z.shown)
      · cases q
        have := he.symm.trans ((h.seats.roots l id p hp).1 one)
        obtain rfl : c = some l := by simp_all
        exact absurd (hc l rfl) (h.seats.honest l id p hp).1
      · exact (update_of_ne q ..).symm.trans_ne ne
theorem ideal_coins {c : Option (Party Γ.ρ)} {x} (b : ¬ OnBoard c x) (I : Ideal Γ) :
    ideal₂ (· ∈ C) c x I = (ideal₂ (· ∈ C) c x { coins := I.coins }).map fun r => (r.1, { I with coins := r.2.coins }) := by
  cases c <;> cases x <;> first | exact (b trivial).elim | skip
  · simp only [ideal₂, pmf_pure, PMF.pure_map]; split_ifs <;> rfl
  · simp only [ideal₂]
    split
    · split_ifs
      · simp only [pmf_pure, pmf_bind, PMF.map_bind, PMF.pure_map]
      · simp only [pmf_pure, PMF.pure_map]
    · simp only [pmf_pure, PMF.pure_map]
theorem left_coins {c} (h : ∀ i ∈ c, i ∈ C) {x} (b : ¬ OnBoard c x) (s : Left Γ) : left C Qa Qs Qr k (.ideal c x) s =
    (ideal₂ (· ∈ C) c x { coins := s.coin.coins }).map fun r =>
      (some r.1, s.1, s.hash, s.up, { s.coin with coins := r.2.coins }, s.2.2.2.2) := by
  rw [left_ideal]
  cases c <;> cases x <;> first | exact (b trivial).elim | skip
  all_goals
    simp only [upper]; rw [if_pos h, lawWith_map]
    refine (congrArg _ (congrArg _ (lowL_coin C _ _))).trans ?_
    simp only [coinLayer, lawWith_map, lawWith_sample, PMF.map_comp]
  · rfl
  · simp only [h _ rfl, if_true, Option.map_id']; rfl
theorem coins_keeps (h : Rel C k s t) {c} (hc : ∀ i ∈ c, i ∈ C) {x} (b : ¬ OnBoard c x) :
    ∀ r ∈ (ideal₂ (· ∈ C) c x { coins := s.coin.coins }).support, Rel C k (s.1, s.hash, s.up, { s.coin with coins := r.2.coins }, s.2.2.2.2)
      ((t.log, t.st, { t.stand with ideal := { t.stand.ideal with coins := r.2.coins } }), t.2) := by
  have still := h.coins s.coin.coins (fun id c hc => ⟨c, hc, rfl, rfl, ⟨rfl, rfl⟩, subset_rfl, fun _ => rfl⟩) h.seats.taken
  intro r hr
  cases c <;> cases x <;> first | exact (b trivial).elim | skip
  · rename_i id S B last named
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs with ok
    swap; · exact still
    refine h.coins _ (fun id' c hc => ⟨c, ?_, rfl, rfl, ⟨rfl, rfl⟩, subset_rfl, fun _ => rfl⟩) fun id' c hc => ?_
    · exact (update_of_ne (by rintro rfl; cases ok.2.1.symm.trans hc) ..).trans hc
    · by_cases e : id' = id
      · subst e
        obtain rfl := Option.mem_unique hc (update_self ..)
        exact ⟨ok.2.2.1, ok.2.2.2.1, mem_sdiff.2 ok.2.2.2.2, by simp, by simp⟩
      · exact h.seats.taken id' c ((update_of_ne e ..).symm.trans hc)
  · rename_i i id S B
    rcases hp : s.coin.coins id with _ | p
    · simp only [ideal₂, hp] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact still
    simp only [ideal₂, hp] at hr
    split_ifs at hr with ok
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact still
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    have same : ∀ v ∈ p.shares, u = v := fun v hv => by
      rw [Option.mem_def.1 hv] at hu; exact (PMF.mem_support_pure_iff ..).1 hu
    refine h.coins _ (fun id' c hc => ?_) fun id' c hc' => ?_ <;> by_cases e : id' = id
    · subst e
      obtain rfl := Option.mem_unique hc hp
      exact ⟨_, update_self .., rfl, rfl, ⟨rfl, rfl⟩, subset_insert .., fun ne => by
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ne; rw [same v hv, hv]⟩
    · exact ⟨c, (update_of_ne e ..).trans hc, rfl, rfl, ⟨rfl, rfl⟩, subset_rfl, fun _ => rfl⟩
    · subst e
      obtain rfl := Option.mem_unique hc' (update_self ..)
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h.seats.taken id' p hp
      refine ⟨a₁, a₂, a₃, fun l hl hl' => a₄ l ((mem_insert.1 hl).resolve_left fun e => hl' (e ▸ hc i rfl)) hl', ?_⟩
      rintro _ ⟨rfl⟩ n hn l hl
      rcases e : p.shares with _ | v
      · rw [e] at hu
        obtain ⟨x, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
        simp only [dif_pos hn, update_of_ne hl]
      · exact same v e ▸ a₅ v e n hn l hl
    · exact h.seats.taken id' c ((update_of_ne e ..).symm.trans hc')
theorem follows_ideal (c x) : Follows C Qa Qs Qr k (.ideal c x) := fun s t h => by
  by_cases hc : ∀ i ∈ c, i ∈ C
  swap
  · rw [left_ideal]
    simp only [right, under, standing, upper]
    rw [if_neg hc, if_neg hc, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [right_ideal hc]
  by_cases b : OnBoard c x
  · have e : t.stand.ideal = { s.up.board with coins := t.stand.ideal.coins } := by
      dsimp only; rw [← h.tables.bound, ← h.tables.proved]
    rw [left_board hc b, (congrArg _ e).trans (ideal_board b ..), PMF.map_comp]
    exact coupled_maps _ fun r hr => .inr ⟨rfl, board_keeps h hc b r hr⟩
  · rw [left_coins hc b, ideal_coins b t.stand.ideal, PMF.map_comp, h.tables.coins]
    exact coupled_maps _ fun r hr => .inr ⟨rfl, coins_keeps h hc b r hr⟩

end Glaze.Game.Hybrid
