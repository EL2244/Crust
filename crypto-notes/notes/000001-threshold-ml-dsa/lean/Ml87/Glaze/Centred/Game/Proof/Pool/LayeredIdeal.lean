import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredRel
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredIdeal` at the constants of ML-DSA-87.
/-! # The calls of cheaters on the coins and the board -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {z w : Ideal Γ}

theorem Board.bind (h : Board C z w) (r : Root Γ) (o) : Board C { z with bound := update z.bound r ((z.bound r).or (some o)) }
    { w with bound := update w.bound r ((w.bound r).or (some (o.map (strip C)))) } := by
  refine ⟨fun x => ?_, h.proved⟩
  by_cases e : x = r
  · subst e; simp only [update_self, h.bound]; cases z.bound x <;> rfl
  · simp only [update_of_ne e, h.bound]
theorem Board.prove (h : Board C z w) (y) (a b : ℤ) :
    Board C { z with proved := update z.proved y (some a) } { w with proved := update w.proved y (some b) } := by
  refine ⟨h.bound, fun x => ?_⟩
  by_cases e : x = y
  · subst e; simp
  · simp only [update_of_ne e, h.proved]
theorem strip_bad {c : Option (Party Γ.ρ)} (hc : ∀ i ∈ c, i ∈ C) (e) : strip C (c, e) = (c, e) := by rw [strip, if_pos hc]
theorem Board.owned (h : Board C z w) {c : Option (Party Γ.ρ)} (hc : ∀ i ∈ c, i ∈ C) (r e) :
    w.bound r = some (some (c, e)) ↔ z.bound r = some (some (c, e)) := by
  rw [h.bound]
  rcases z.bound r with _ | _ | ⟨c', e'⟩
  · simp
  · simp
  · by_cases a : c' = c
    · subst a; simp [strip_bad hc]
    · simp [strip, a]
theorem Board.own (h : Board C z w) (c : Option (Party Γ.ρ)) (r) :
    (∃ e, w.bound r = some (some (c, e))) ↔ ∃ e, z.bound r = some (some (c, e)) := by
  rw [h.bound]
  rcases z.bound r with _ | _ | ⟨c', e'⟩ <;> simp [strip]
theorem or_bound {f : Root Γ → Option (Option (Option (Party Γ.ρ) × (ℕ → Option Leaf)))} {r x o y} (ne : o ≠ y)
    (h : update f r ((f r).or (some o)) x = some y) : f x = some y := by
  by_cases e : x = r
  · subst e; rw [update_self] at h
    rcases a : f x with _ | v <;> rw [a] at h
    · exact absurd (Option.some.inj h) ne
    · exact h
  · rwa [update_of_ne e] at h
theorem cp_board (h : Board C z w) {c : Option (Party Γ.ρ)} (hc : ∀ i ∈ c, i ∈ C) (x : Ask₂ Γ)
    (make : ∀ id S B l n, x = .make id S B l n → c ≠ none) (take : ∀ id S B, x = .take id S B → c = none) :
    Cp (fun r r' => r.1 = r'.1 ∧ r.2.coins = z.coins ∧ Board C r.2 r'.2 ∧
      ∀ l ∉ C, ∀ y e, r.2.bound y = some (some (some l, e)) → z.bound y = some (some (some l, e)))
      (ideal₂ (· ∈ C) c x z) (ideal₂ (· ∈ C) c x w) := by
  have ne : ∀ l ∉ C, ∀ e e' : ℕ → Option Leaf, some (c, e) ≠ some (some l, e') := fun l hl e e' a => by
    cases a; exact hl (hc l rfl)
  cases x with
  | make id S B l n =>
    simp only [ideal₂, make _ _ _ _ _ rfl, false_and, if_false]; exact .pure ⟨trivial, rfl, h, fun _ _ _ _ e => e⟩
  | take id S B => cases take _ _ _ rfl; exact .pure ⟨rfl, rfl, h, fun _ _ _ _ e => e⟩
  | commit id e =>
    cases c with
    | none => exact .pure ⟨rfl, rfl, h, fun _ _ _ _ e => e⟩
    | some i =>
      refine Cp.maps _ fun root _ => ⟨rfl, rfl, ?_, fun l hl _ _ => or_bound (ne l hl _ _)⟩
      have := h.bind (id, i, root) (some (some i, e)); rwa [Option.map_some, strip_bad hc] at this
  | bind r e =>
    refine .pure ⟨rfl, rfl, ?_, fun l hl _ _ => or_bound (ne l hl _ _)⟩
    have := h.bind r (some (c, e)); rwa [Option.map_some, strip_bad hc] at this
  | accept r => exact .pure ⟨rfl, rfl, h.bind r none, fun l hl _ _ => or_bound (by simp)⟩
  | prove r s a =>
    simp only [ideal₂, h.owned hc]
    split_ifs
    · exact .pure ⟨rfl, rfl, h.prove .., fun _ _ _ _ e => e⟩
    · exact .pure ⟨rfl, rfl, h, fun _ _ _ _ e => e⟩
  | verify r s => exact .pure ⟨by simp only [ne_eq, h.proved], rfl, h, fun _ _ _ _ e => e⟩

variable {k : Public} {J : List (B32 × Order Γ)} {rs : Party Γ.ρ → Rounds Γ} {s : Ideal Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ}
  {t : CoinSt Γ × BaseSt Γ}
theorem Rel.coined (h : Rel C K k J rs s H u t) {f} (l : Later s.1.coins f) :
    Rel C K k J rs ({ s.1 with coins := f }, s.2) H u ({ t.1 with coins := f }, t.2) :=
  h.move h.tabs (Grow.refl _) rfl l rfl ⟨h.board.bound, h.board.proved⟩ (fun _ _ _ _ e => e) rfl rfl rfl
theorem sim_take (h : Rel C K k J rs s H u t) (i id S B) : Sim (bot C (some i)) (low C) (ask₂ (.take id S B)) s (coin (.take i id S B)) t
    fun a s' b t' => b = a.map (fun v => if i ∈ C then v else 0) ∧ Rel C K k J rs s' H u t' ∧ ∀ v, a = some v → (i ∉ C → rs i id = none) ∧
      ∃ P sh, s'.1.coins id = some P ∧ P.set = S ∧ P.order = B ∧ i ∈ P.taken ∧ P.shares = some sh ∧ v = (sh · i) := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t
  have e : z.coins = c.coins := h.coins
  unfold Sim; rw [bot_ask, low_coin]
  simp only [coinLayer, lawWith_map, lawWith_sample, PMF.map_comp, ideal₂, ← e]
  rcases a : z.coins id with _ | P
  · exact Cp.map (.pure ⟨rfl, by have := h.coined (Later.refl _); exact this, fun _ a => nomatch a⟩)
  simp only []
  by_cases m : P.set = S ∧ P.order = B ∧ i ∈ S ∧ i ∉ P.taken
  · simp only [if_pos m, PMF.map_bind, bind, pure, PMF.pure_map]
    refine Cp.draw _ fun sh hs => .pure ⟨rfl, h.coined fun id' P' a' => ?_, fun v hv => ⟨fun hi => ?_, _, sh, update_self .., m.1, m.2.1,
      mem_insert_self .., rfl, (Option.some.inj hv).symm⟩⟩
    · by_cases b : id' = id
      · subst b; cases a.symm.trans a'
        exact ⟨_, update_self .., rfl, rfl, subset_insert .., fun x hx => congrArg some (mem_cell hs hx)⟩
      · exact ⟨P', (update_of_ne b ..).trans a', rfl, rfl, Subset.refl _, fun _ e => e⟩
    · have := h.slots i hi id
      generalize rs i id = r, u.seats i id = p at this
      rcases this with _ | d
      · rfl
      · obtain ⟨P', _, _, a', _, _, f, _⟩ := d.dealt
        cases a.symm.trans a'; exact absurd f m.2.2.2
  · simp only [if_neg m]; exact Cp.map (.pure ⟨rfl, by have := h.coined (Later.refl _); exact this, fun _ a => nomatch a⟩)
theorem sim_mint (h : Rel C K k J rs s H u t) (id S B l n) :
    Sim (bot C none) (low C) (ask₂ (.make id S B l n)) s (coin (.make id S B l n)) t fun _ s' _ t' => Rel C K k J rs s' H u t' := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t
  have e : z.coins = c.coins := h.coins
  unfold Sim; rw [bot_ask, low_coin]
  simp only [coinLayer, lawWith_map, lawWith_sample, PMF.map_comp, ideal₂, ← e]
  split_ifs with m
  · refine Cp.map (.pure (h.coined fun id' P a => ⟨P, (update_of_ne ?_ ..).trans a, rfl, rfl, Subset.refl _, fun _ e => e⟩))
    rintro rfl; exact nomatch m.2.1.symm.trans a
  · exact Cp.map (.pure (by have := h.coined (Later.refl _); exact this))
theorem sim_ideal (h : Rel C K k J rs s H u t) (Qa Qr) {c : Option (Party Γ.ρ)} (hc : ∀ i ∈ c, i ∈ C) (x : Ask₂ Γ) :
    Sim (bot C c) (low C) (ask₂ x) s (upper C Qa Qr (.ideal c x) u) t fun a s' b t' => some a = b.1 ∧ Rel C K k J rs s' H b.2 t' := by
  have rest (make : ∀ id S B l n, x = .make id S B l n → c ≠ none) (take : ∀ id S B, x = .take id S B → c = none) :
      Sim (bot C c) (low C) (ask₂ x) s ((fun r => (some r.1, { u with board := r.2 })) <$> sample (ideal₂ (· ∈ C) c x u.board)) t
        fun a s' (b : Option x.Ans × Up Γ) t' => some a = b.1 ∧ Rel C K k J rs s' H b.2 t' := by
    refine Sim.map_right ?_
    unfold Sim; rw [bot_ask, lawWith_sample]
    exact Cp.map ((cp_board h.board hc x make take).mono fun r r' e => ⟨congrArg some e.1,
      h.move h.tabs (Grow.refl _) (e.2.1.trans h.coins) (e.2.1 ▸ Later.refl _) rfl e.2.2.1 e.2.2.2 rfl rfl rfl⟩)
  show Sim _ _ _ _ (ite _ _ _) _ _
  rw [if_pos hc]
  cases c <;> cases x
  case none.make => exact Sim.map_right ((sim_mint h ..).mono fun _ _ _ _ e => ⟨rfl, e⟩)
  case some.take i id S B =>
    exact Sim.map_right ((sim_take h ..).mono fun a _ _ _ e => ⟨by rw [e.1]; simp [hc i rfl], e.2.1⟩)
  all_goals exact rest (by simp) (by simp)

end Glaze.Game.Hybrid.Lay
