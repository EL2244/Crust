import Ml87.Glaze.Moulin.Proof.Engine.EndPlan
-- A copy of `Moulin.Proof.Engine.EndCountCost`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β ι : Type} {κ : Dist → ℝ≥0∞}

@[simp] theorem cost_ret (a : α) : cost κ (.ret a : PartyProg G α) = 0 := rfl
@[simp] theorem cost_pure (a : α) : cost κ (pure a : PartyProg G α) = 0 := rfl
theorem cost_coin (n : ℕ) (k : Fin (n + 1) → PartyProg G α) : cost κ (.coin n k) = ⨆ i, cost κ (k i) := rfl
theorem cost_draw_ask (l : Dist) (k : ℤ → PartyProg G α) : cost κ (.ask (Port.draw l) k) = κ l + ⨆ z, cost κ (k z) := rfl
theorem cost_fly_ask (m : Sent G) (k : Got G → PartyProg G α) : cost κ (.ask (Port.send m) k) = ⨆ r, cost κ (k r) := rfl

theorem cost_bind (p : PartyProg G α) (f : α → PartyProg G β) : cost κ (p >>= f) ≤ cost κ p + ⨆ a, cost κ (f a) := by
  induction p with
  | ret a => exact (le_iSup (fun a => cost κ (f a)) a).trans (by simp)
  | coin n k ih =>
    rw [coin_bind, cost_coin, cost_coin]
    exact iSup_le fun i => (ih i).trans (add_le_add (le_iSup (fun i => cost κ (k i)) i) le_rfl)
  | ask x k ih =>
    cases x with
    | draw l =>
      rw [ask_bind, cost_draw_ask, cost_draw_ask, add_assoc]
      exact add_le_add le_rfl (iSup_le fun z => (ih z).trans (add_le_add (le_iSup (fun z => cost κ (k z)) z) le_rfl))
    | send m =>
      rw [ask_bind, cost_fly_ask, cost_fly_ask]
      exact iSup_le fun r => (ih r).trans (add_le_add (le_iSup (fun r => cost κ (k r)) r) le_rfl)
theorem cost_bind_le {p : PartyProg G α} {f : α → PartyProg G β} {b1 b2 : ℝ≥0∞} (h1 : cost κ p ≤ b1) (h2 : ∀ a, cost κ (f a) ≤ b2) :
    cost κ (p >>= f) ≤ b1 + b2 := (cost_bind p f).trans (add_le_add h1 (iSup_le h2))
theorem cost_map_le {p : PartyProg G α} {f : α → β} {b : ℝ≥0∞} (h : cost κ p ≤ b) : cost κ (f <$> p) ≤ b := by
  rw [map_def]; simpa using cost_bind_le (f := fun a => (pure (f a) : PartyProg G β)) h fun _ => le_rfl
@[simp] theorem cost_draw (l : Dist) : cost κ (draw (G := G) l) = κ l := by
  simp [draw, Coin.call, cost_draw_ask]
@[simp] theorem cost_call_fly (m : Sent G) : cost κ (Coin.call (Port.send m) : PartyProg G _) = 0 := by
  simp [Coin.call, cost_fly_ask]

theorem cost_unif (β : Type) [Fintype β] [Nonempty β] : cost κ (Coin.unif β : PartyProg G β) = 0 := by
  simp [Coin.unif, cost_coin]
theorem cost_below (N : ℕ) : cost κ (below N : PartyProg G ℤ) = 0 := by
  simp [below, cost_coin]
theorem cost_cube (Λ : ℕ) : cost κ (interval Λ : PartyProg G ℤ) = 0 :=
  le_antisymm (cost_map_le (cost_below _).le) zero_le

theorem cost_each (n : ℕ) (f : Fin n → PartyProg G β) : cost κ (each n f) ≤ ∑ i, cost κ (f i) := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine cost_bind_le le_rfl fun a => ?_
    simpa using cost_bind_le (ih fun i => f i.succ) fun v => (le_rfl : cost κ (pure (Fin.cons a v : Fin (n + 1) → β) : PartyProg G _) ≤ 0)
theorem cost_family [Fintype ι] (p : ι → PartyProg G β) : cost κ (family p) ≤ ∑ x, cost κ (p x) := by
  refine cost_map_le ((cost_each _ _).trans (le_of_eq ?_))
  exact Equiv.sum_comp (Fintype.equivFin ι).symm fun x => cost κ (p x)
theorem cost_family_le [Fintype ι] {p : ι → PartyProg G β} {b : ι → ℝ≥0∞} (h : ∀ x, cost κ (p x) ≤ b x) :
    cost κ (family p) ≤ ∑ x, b x := (cost_family p).trans (sum_le_sum fun x _ => h x)
theorem cost_elt (d : ℕ) (p : PartyProg G ℤ) : cost κ (elt d p) ≤ (16384 / d : ℕ) * cost κ p := by
  refine cost_map_le ((cost_each _ _).trans (le_of_eq ?_))
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem cost_elt_le {d : ℕ} {p : PartyProg G ℤ} {b : ℝ≥0∞} (h : cost κ p ≤ b) : cost κ (elt d p) ≤ (16384 / d : ℕ) * b :=
  (cost_elt d p).trans (by gcongr)

theorem cost_run_bind (x : Steps G α) (f : α → Steps G β) : cost κ (x >>= f).run ≤ cost κ x.run + ⨆ a, cost κ (f a).run := by
  rw [OptionT.run_bind]
  refine cost_bind_le le_rfl fun o => ?_
  cases o with
  | none => simp
  | some a => simpa using le_iSup (fun a => cost κ (f a).run) a
theorem cost_run_bind_le {x : Steps G α} {f : α → Steps G β} {b1 b2 : ℝ≥0∞} (h1 : cost κ x.run ≤ b1)
    (h2 : ∀ a, cost κ (f a).run ≤ b2) : cost κ (x >>= f).run ≤ b1 + b2 :=
  (cost_run_bind x f).trans (add_le_add h1 (iSup_le h2))
theorem cost_run_lift (p : PartyProg G α) : cost κ (OptionT.lift p : Steps G α).run ≤ cost κ p := by
  change cost κ (p >>= fun a => pure (some a)) ≤ _
  simpa using cost_bind_le (f := fun a => (pure (some a) : PartyProg G _)) le_rfl fun _ => le_rfl
@[simp] theorem cost_run_pure (a : α) : cost κ (pure a : Steps G α).run = 0 := rfl
@[simp] theorem cost_run_failure : cost κ (failure : Steps G α).run = 0 := rfl
@[simp] theorem cost_run_guard (P : Prop) [Decidable P] : cost κ (guard P : Steps G Unit).run = 0 := by
  unfold guard; split <;> rfl
end Moulin.Engine.End
