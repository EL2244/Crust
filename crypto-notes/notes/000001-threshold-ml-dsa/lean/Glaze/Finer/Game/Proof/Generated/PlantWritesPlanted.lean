import Glaze.Finer.Game.Proof.Generated.PlantWritesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesPlanted` for cells of 11 bits and more signers.
/-! # Writing a deal into the oracles: the invariants when a coin opens -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ Q q : ℕ}
  {μ : Deals' Γ R} {ν : Noises Γ R} {m : Mach Γ R} {v : Entries Γ.ρ} {i : Party Γ.ρ}

theorem Inv.mono {q'} (h : Inv C R₀ Q q μ ν m) (l : q' ≤ q) : Inv C R₀ Q q' μ ν m :=
  ⟨h.good, le_trans (by gcongr) h.size, h.fits, h.deals, h.noises⟩
theorem tossed_table (run c) {z} (l : (Cell.ora z).Lazy) : (tossed m i run v c).table z = m.table z :=
  update_of_ne (a := z) (a' := .coin i c) (by rintro rfl; exact l) ..
theorem tossed_ext (run c) : Ext (cells m) (cells (tossed m i run v c)) := fun z a l e => by
  rcases z with z | _ | _ | _
  · exact (tossed_table run c l).trans e
  all_goals exact e
theorem tossed_inv {run} (h : Inv C R₀ Q q μ ν m) (a : m.Allows C n Qr R₀ (.act i run (.coin v))) (c) :
    Inv C R₀ Q q μ ν (tossed m i run v c) := by
  obtain ⟨hi, own, -, got, same, -⟩ := a
  have g := h.good
  refine ⟨⟨g.run, g.tosses, g.owner, g.got, fun v' i' c' s e => ?_, g.number, g.count, g.apart⟩, ?_, fun x hx v' r e => ?_, h.deals, h.noises⟩
  · by_cases k : v' = v ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := k
      obtain ⟨s₀, e₀⟩ := Option.ne_none_iff_exists'.1 (got _ hi)
      obtain ⟨⟨run', o, t⟩, -⟩ := g.got _ _ _ e₀
      obtain rfl : run' = run := Option.some.inj (o.symm.trans own)
      obtain rfl : s = s₀ := by
        simp only [tossed, update_self, Option.some.injEq, Prod.mk.injEq] at e; exact e.2.symm.trans t
      exact ⟨e₀, fun l hl U a b => (same l hl U a b).trans (by rw [e₀]; rfl)⟩
    · refine g.opened v' i' c' s (Eq.trans ?_ e)
      by_cases k' : v' = v
      · subst k'; simp only [tossed, update_self]; exact (update_of_ne (fun b => k ⟨rfl, b⟩) ..).symm
      · simp only [tossed, update_of_ne k']
  · rw [names_congr (T := m.table) fun z l => tossed_table run c l]; exact h.size
  · obtain ⟨salt, a, b, k⟩ := h.fits x hx v' r e
    exact ⟨salt, tossed_ext run c (.ora _) _ trivial a, tossed_ext run c (.ora _) _ trivial b,
      fun l hl => let ⟨s, e, t⟩ := k l hl; ⟨s, e, t.mono (tossed_ext run c)⟩⟩
theorem due_iff {run c} : Due C (tossed m i run v c) v ↔ (∀ l ∉ C, l ≠ i → m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R := by
  refine and_congr_left' (forall₂_congr fun l _ => ?_)
  by_cases e : l = i
  · subst e; simp [tossed]
  · simp [tossed, e]
theorem coinsOf_tossed (run c) : coinsOf (tossed m i run v c) v i = c := by simp [coinsOf, tossed]
/-- While a view is due, fewer than `R₀` views are numbered: each holds a run of each honest party, and so does the due view. -/
theorem Good.count_lt (g : Good C R₀ m) (d : Due C m v) (hi : i ∉ C) : m.count < R₀ := by
  obtain ⟨S, card, hS⟩ := g.count i hi
  obtain ⟨⟨c, s⟩, e⟩ := Option.ne_none_iff_exists'.1 (d.1 i hi)
  obtain ⟨⟨run, o, -⟩, -⟩ := g.got _ _ _ (g.opened _ _ _ _ e).1
  have new : run ∉ S := fun k => let ⟨v', a, b⟩ := hS run k; a (((g.owner _ _ _ o).2 _ b).symm ▸ d.2.1)
  have : ((insert run S : Finset ℕ) : Set ℕ).encard ≤ R₀ := by
    refine (Set.encard_le_encard fun r k => ?_).trans ((g.tosses i).2.trans (Nat.cast_le.2 (g.tosses i).1))
    rcases mem_insert.1 k with rfl | k
    · exact (g.owner _ _ _ o).1
    · obtain ⟨v', -, b⟩ := hS r k; exact (g.owner _ _ _ b).1
  rw [Set.encard_coe_eq_coe_finsetCard, card_insert_of_notMem new, card] at this
  exact_mod_cast this

variable {x : Drawn Γ.ρ} {salt : Dig} {κ : Finset (Party Γ.ρ) → B32}
theorem planted_ext (clean : Clean m.table v (coinsOf m v) x.1.1 salt)
    (apart : (∀ U, m.pieces (v, U) = none) ∧ (∀ G, m.noises (v, G) = none) ∧ ∀ a b, m.pairs (v, a, b) = none) :
    Ext (cells m) (planted C m v x salt κ) := fun z a l e => by
  have no {α : Type} {P : Prop} [Decidable P] {y a : α} {o : Option α} (e : o = some a) (h : P → o = none) : (if P then some y else o) = some a := by
    rw [if_neg fun p => by simp [h p] at e, e]
  rcases z with z | ⟨v', U⟩ | ⟨v', G⟩ | ⟨v', a, b⟩
  · cases z with
    | salt v' c => exact no e fun ⟨a, b⟩ => a ▸ b ▸ clean.1
    | matrix rho => exact no e fun a => a ▸ clean.2.1
    | piece s salt' U => exact no e fun ⟨_, a, _⟩ => a ▸ clean.2.2.1 ..
    | noise y salt' G => exact no e fun ⟨_, a, _⟩ => a ▸ clean.2.2.2.1 ..
    | pairKey a b s salt' => exact no e fun ⟨_, a, _⟩ => a ▸ clean.2.2.2.2 ..
    | noiseKey G s =>
      simp only [planted]; split
      · next h => obtain ⟨-, rfl⟩ := h; exact (congrArg (fun o => some (o.getD (κ G))) e :)
      · exact e
    | _ => exact e
  · exact no e fun ⟨a, _⟩ => a ▸ apart.1 U
  · exact no e fun ⟨a, _⟩ => a ▸ apart.2.1 G
  · exact no e fun ⟨a, _⟩ => a ▸ apart.2.2 ..
theorem planted_names : (names fun z => planted C m v x salt κ (.ora z)).encard ≤ (names m.table).encard + 3 := by
  have or {α : Type} {P : Prop} [Decidable P] {y : α} {o : Option α} (e : (if P then some y else o) ≠ none) : P ∨ o ≠ none := by
    by_cases p : P
    · exact .inl p
    · exact .inr (by rwa [if_neg p] at e)
  refine le_trans (Set.encard_le_encard (t := names m.table ∪ {.inl (v, coinsOf m v), .inr (.inl x.1.1), .inr (.inr salt)})
    fun a ⟨z, h, e⟩ => ?_) ((Set.encard_union_le ..).trans ?_)
  · cases z <;> cases e <;> refine (or h).elim (fun p => .inr ?_) fun p => .inl ⟨_, p, rfl⟩
    · simp [p.1, p.2]
    · simp [p]
    all_goals simp [p.2.1]
  · gcongr
    exact (Set.encard_insert_le ..).trans (by grw [Set.encard_insert_le, Set.encard_singleton]; rfl)
theorem Good.seeds (g : Good C R₀ m) (d : Due C m v) (hi : i ∉ C) :
    ∃ s, m.got (v, i) = some s ∧ ∀ U : PieceSet Γ.ρ, i ∉ U.1 → seedsOf C m v U = s U := by
  obtain ⟨⟨c, s⟩, e⟩ := Option.ne_none_iff_exists'.1 (d.1 i hi)
  have got := (g.opened _ _ _ _ e).1
  refine ⟨s, got, fun U hU => ?_⟩
  have ex : ∃ l, l ∉ C ∧ l ∉ U.1 := ⟨i, hi, hU⟩
  obtain ⟨⟨c', s'⟩, e'⟩ := Option.ne_none_iff_exists'.1 (d.1 _ ex.choose_spec.1)
  have := (g.opened _ _ _ _ e').2 i hi U ex.choose_spec.2 hU
  rw [got, Option.map_some, Option.some.injEq] at this
  simp [seedsOf, anyOf, dif_pos ex, e', this]
theorem deal_zero {d : Deal Γ.ρ} (hd : d ∈ (deal Γ.ρ).support) (G) (e : Γ.ρ.noise G = none) : d.estimate G = 0 := by
  obtain ⟨s, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  obtain ⟨y, hy, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  rw [Seeding.indep_pi, PMF.mem_support_iff, pi_apply] at hy
  have := prod_ne_zero_iff.1 hy G (mem_univ _)
  rw [e] at this
  exact (PMF.mem_support_pure_iff ..).1 this
theorem planted_hits (g : Good C R₀ m) (d : Due C m v) (hx : x.2.1 ∈ (deal Γ.ρ).support) (hi : i ∉ C) :
    ∃ s, m.got (v, i) = some s ∧ Hits C (planted C m v x salt κ) v salt x.2.1 x.2.2 i s := by
  obtain ⟨s, got, e⟩ := g.seeds d hi
  have share {G : Finset (Party Γ.ρ)} (hG : i ∈ G) : among s G = among (seedsOf C m v) G := funext fun U => by
    simp only [among]; split
    · next o => exact (e U fun k => disjoint_left.1 o k hG).symm
    · rfl
  refine ⟨s, got, fun U a b => if_pos ⟨rfl, b⟩,
    fun U y a b => if_pos ⟨b, rfl, (e U fun k => by simp [((g.got _ _ _ got).2 U).2 k] at a).trans a⟩, deal_zero hx,
    fun G a b c => if_pos ⟨rfl, b, c⟩, fun G a b c => ⟨keyOf C m v κ G, if_pos ⟨⟨fun k => hi (k a), b, c⟩, share a⟩,
      if_pos ⟨⟨fun k => hi (k a), b, c⟩, rfl, rfl⟩⟩,
    fun l hl => if_pos ⟨rfl, by rcases le_total i l with k | k <;> simp [k, hi, hl]⟩, fun l hl => ?_⟩
  · have ne : i ≠ l := fun k => hi (k ▸ hl)
    have two : ({min i l, max i l} : Finset (Party Γ.ρ)) = {i, l} := by rcases le_total i l with k | k <;> simp [k, pair_comm]
    refine if_pos (And.intro ⟨min_lt_max.2 ne, ?_, ?_⟩ ⟨rfl, ?_⟩) <;> rw [two]
    · exact fun k => hi (k (by simp))
    · exact fun k => disjoint_left.1 k hl (by simp)
    · exact share (by simp)
/-- An update with the instance of `Anew`. -/
def upd {ι β : Type} (y : ι → β) (j : ι) (b : β) : ι → β := update y j b
theorem upd_self {ι β : Type} (y : ι → β) (j : ι) (b : β) : upd y j b j = b := update_self ..
theorem upd_of_ne {ι β : Type} {j k : ι} (h : k ≠ j) (y : ι → β) (b : β) : upd y j b k = y k := update_of_ne h ..
theorem planted_inv (h : Inv C R₀ Q (q + 3) μ ν m) (d : Due C m v) (clean : Clean m.table v (coinsOf m v) x.1.1 salt)
    (hx : x.2.1 ∈ (deal Γ.ρ).support) : Inv C R₀ Q q (μ.map (upd · ⟨m.count, d.2.2⟩ x)) ν
      (put (counted m v ⟨m.count, d.2.2⟩) (planted C m v x salt κ)) := by
  have g := h.good
  have ext := planted_ext (C := C) (κ := κ) clean (g.apart v d.2.1)
  have old {v' r} (e : update m.number v (some ⟨m.count, d.2.2⟩) v' = some r) :
      v' = v ∧ r = ⟨m.count, d.2.2⟩ ∨ v' ≠ v ∧ m.number v' = some r ∧ r.1 < m.count := by
    by_cases k : v' = v
    · subst k; exact .inl ⟨rfl, by simpa using e.symm⟩
    · rw [update_of_ne k] at e; exact .inr ⟨k, e, (g.number _ _ e).1⟩
  have keep {v' r} (e : m.number v' = some r) : update m.number v (some ⟨m.count, d.2.2⟩) v' = some r :=
    (update_of_ne (by rintro rfl; simp [d.2.1] at e) ..).trans e
  refine ⟨⟨g.run, g.tosses, g.owner, g.got, g.opened, fun v' r e => ⟨?_, fun w e' => ?_⟩, fun l hl => ?_, fun v' e => ?_⟩, ?_,
    fun y hy v' r e => ?_, fun r hr => ?_, fun r l hr => h.noises r l fun w e => hr w (keep e)⟩
  · rcases old e with ⟨-, rfl⟩ | ⟨-, -, k⟩
    exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt k]
  · rcases old e with ⟨rfl, rfl⟩ | ⟨-, a, k⟩ <;> rcases old e' with ⟨rfl, b⟩ | ⟨-, a', k'⟩
    · rfl
    · exact absurd k' (lt_irrefl _)
    · subst b; exact absurd k (lt_irrefl _)
    · exact (g.number _ _ a).2 _ a'
  · obtain ⟨S, card, hS⟩ := g.count l hl
    obtain ⟨s, got, -⟩ := g.seeds d hl
    obtain ⟨⟨run, o, -⟩, -⟩ := g.got _ _ _ got
    have new : run ∉ S := fun k => let ⟨v', a, b⟩ := hS run k; a (((g.owner _ _ _ o).2 _ b).symm ▸ d.2.1)
    refine ⟨insert run S, by rw [card_insert_of_notMem new, card]; rfl, fun r k => ?_⟩
    rcases mem_insert.1 k with rfl | k
    · exact ⟨v, by simp [put, counted], o⟩
    · obtain ⟨w, a, b⟩ := hS r k
      obtain ⟨r', a⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨w, Option.ne_none_iff_exists'.2 ⟨_, keep a⟩, b⟩
  · have k : v' ≠ v := by rintro rfl; simp [put, counted] at e
    have := g.apart v' ((update_of_ne k ..).symm.trans e)
    exact ⟨fun U => (if_neg fun a => k a.1).trans (this.1 U), fun G => (if_neg fun a => k a.1).trans (this.2.1 G),
      fun a b => (if_neg fun a => k a.1).trans (this.2.2 a b)⟩
  · refine le_trans ?_ h.size
    rw [Nat.cast_add, add_comm (q : ℕ∞), ← add_assoc]
    exact add_le_add_left planted_names _
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases old e with ⟨rfl, rfl⟩ | ⟨k, a, b⟩
    · rw [upd_self, cells_put]
      exact ⟨salt, if_pos ⟨rfl, update_self ..⟩, if_pos rfl, fun l hl => planted_hits g d hx hl⟩
    · obtain ⟨salt', c, c', t⟩ := h.fits y' hy' v' r a
      rw [upd_of_ne (fun e => absurd (e ▸ b) (lt_irrefl _)), cells_put]
      have : (put (counted m v ⟨m.count, d.2.2⟩) (planted C m v x salt κ)).coins v' = m.coins v' := update_of_ne k ..
      rw [this]
      exact ⟨salt', ext (.ora (.salt ..)) _ trivial c, ext (.ora (.matrix _)) _ trivial c',
        fun l hl => let ⟨s, a, b⟩ := t l hl; ⟨s, a, b.mono ext⟩⟩
  · have : m.count + 1 ≤ r := hr
    exact (h.deals r (by omega)).map (j' := ⟨m.count, d.2.2⟩) (fun e => by simp [e] at this) x

end Glaze.Game.Generated.Plant.Writing
