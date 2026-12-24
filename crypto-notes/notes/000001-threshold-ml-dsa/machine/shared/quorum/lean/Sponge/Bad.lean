import Sponge.Graph
import Sponge.Count
/-! The chance of a collision. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

variable {σ : Type} (st : Step σ XQ Y)
theorem supp_run_map {α β : Type} (T : Orc α) (f : α → β) (t : σ) {r} (h : ((T.map f).run st t).Supp r) : ∃ a, r.1 = f a := by
  induction T generalizing t with
  | ret a => exact ⟨a, congrArg Prod.fst (supp_pure h)⟩
  | ask q k ih => obtain ⟨x, -, h⟩ := supp_bind h; exact ih _ _ h
  | coin d k ih => obtain ⟨x, -, h⟩ := supp_bind h; exact ih _ _ h

theorem step_add (next : Rule) (s : Sim) (p : PQ) (t : σ) {r} (h : ((s.step next p).run st t).Supp r) : r.1.2 = s.add next p r.1.1 := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step] at h <;> split at h <;> rename_i e
  · rw [supp_pure h]; simp [Sim.add, Sim.known, e]
  · obtain ⟨u, -, h⟩ := supp_bind h
    rw [supp_pure h]; simp [Sim.add, Sim.known, e]
  · rw [supp_pure h]; simp [Sim.add, Sim.known, e]
  · obtain ⟨u, -, h⟩ := supp_bind h
    split at h <;> rename_i e'
    · rw [supp_pure h]; simp [Sim.add, Sim.known, e, e']
    · obtain ⟨b, h⟩ := supp_run_map st _ _ _ h
      rw [h]; simp [Sim.add, Sim.known, e, e']

theorem add_length_le (next : Rule) (s : Sim) (p : PQ) (a : St) : (s.add next p a).pairs.length ≤ s.pairs.length + 1 := by
  unfold Sim.add
  split
  · omega
  · split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
theorem used_length (s : Sim) : s.used.length = 1 + 2 * s.pairs.length := by
  unfold Sim.used
  induction s.pairs with
  | nil => rfl
  | cons e l ih => simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢; omega
theorem block_short (o : Option XQ) (t : σ) {r} (h : ((o.elim (.ret []) block).run st t).Supp r) : r.1.length ≤ 168 := by
  cases o with
  | none => rw [supp_pure h]; exact Nat.zero_le _
  | some q =>
    obtain ⟨a, e⟩ := supp_run_map st _ _ _ h
    rw [e]
    exact Nat.le_trans (List.length_take_le ..) (by cases q.1 <;> decide)

/-- The answer meets a value in use with a small chance. -/
theorem step_bad (next : Rule) (s : Sim) (p : PQ) (t : σ) :
    ((s.step next p).run st t).E (fun r => if s.Fresh NewL p r.1.1 then 0 else 1) ≤ ((2 + 2 * s.pairs.length : Nat) : Rat) / 2 ^ 256 := by
  have z : (0 : Rat) ≤ ((2 + 2 * s.pairs.length : Nat) : Rat) / 2 ^ 256 := div_nonneg' Rat.natCast_nonneg (by decide +kernel)
  have hit := inner_hit (inner p.2 :: s.used)
  rw [List.length_cons, used_length, show 1 + 2 * s.pairs.length + 1 = 2 + 2 * s.pairs.length by omega] at hit
  have one : ∀ a u, inner a = inner u → (if s.Fresh NewL p a then (0 : Rat) else 1) ≤ ind (decide (inner u ∈ inner p.2 :: s.used)) := fun a u e => by
    split
    · exact ind_nonneg _
    · rename_i c
      rw [decide_eq_true (e ▸ Classical.not_not.1 fun n => c (.inr n))]; exact Rat.le_refl
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step] <;> split <;> rename_i e
  · rw [Prog.run, E_pure, if_pos (.inl (by simp [Sim.known, e]))]; exact z
  · rw [Prog.run, E_bind]
    exact Rat.le_trans (E_mono _ fun u => by rw [Prog.run, E_pure]; exact one u u rfl) hit
  · rw [Prog.run, E_pure, if_pos (.inl (by simp [Sim.known, e]))]; exact z
  · rw [Prog.run, E_bind]
    refine Rat.le_trans (E_mono _ fun u => ?_) hit
    split
    · rw [Prog.run, E_pure]; exact one u u rfl
    · rw [E_run_map]
      exact E_le_const _ (ind_nonneg _) fun r hr => one _ u (inner_over (block_short st _ _ hr) u)

theorem both_close (next : Rule) (s : Sim × σ) (p : PQ) :
    Close (((2 + 2 * s.1.pairs.length : Nat) : Rat) / 2 ^ 256) (wrap (both next) st s (.inr p)) (wrap (both' next NewL) st s (.inr p)) := fun g hg => by
  simp only [wrap, both, both', E_map, E_run_map, E_run_bind]
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (step_bad st next s.1 p s.2))
  rw [← E_add]
  refine E_mono _ fun r => ?_
  split
  · rw [Prog.run, E_pure, Rat.add_zero]
  · have a := (hg (.inr r.1.1, r.1.2, r.2)).2
    have b : 0 ≤ ((Prog.fail : Orc ((Y ⊕ St) × Sim)).run st r.2).E fun r => g (r.1.1, r.1.2, r.2) := E_nonneg _ fun _ => (hg _).1
    grind

theorem stops_long : Stops Sim.long NewL Octal termLong := by
  intro T D N _ h _
  have i : (0 : Rat) ≤ ((2 : Rat) ^ 256)⁻¹ := by decide +kernel
  have le : ∀ a b : Nat, a ≤ b → (a : Rat) / 2 ^ 256 ≤ (b : Rat) / 2 ^ 256 := fun a b e => by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 e) i
  have add : ∀ a b : Nat, (a : Rat) / 2 ^ 256 + (b : Rat) / 2 ^ 256 = ((a + b : Nat) : Rat) / 2 ^ 256 := fun a b => by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.natCast_add, Rat.add_mul]
  have k := compose_close (st₁ := wrap (both Sim.long) (lazy (MM.univ Y))) (st₂ := wrap (both' Sim.long NewL) (lazy (MM.univ Y))) isPerm (fun _ => 0)
    (fun s n _ => ((n * (n + 1 + 2 * s.1.pairs.length) : Nat) : Rat) / 2 ^ 256)
    (fun _ _ _ => div_nonneg' Rat.natCast_nonneg (by decide +kernel)) (fun s q n m hn _ => by
      cases q with
      | inl p =>
        refine ⟨0, Close.refl _, div_nonneg' Rat.natCast_nonneg (by decide +kernel), fun r hr => ?_⟩
        obtain ⟨x, hx, rfl⟩ := supp_map hr
        obtain ⟨y, -, hx⟩ := supp_bind hx
        rw [supp_pure hx, Rat.zero_add]; exact Rat.le_refl
      | inr p =>
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have : 1 ≤ n := hn; omega⟩
        refine ⟨_, both_close _ _ s p, le _ _ (by rw [Nat.succ_mul n]; omega), fun r hr => ?_⟩
        obtain ⟨x, hx, rfl⟩ := supp_map hr
        have l : x.1.2.pairs.length ≤ s.1.pairs.length + 1 := by
          have e : ∀ (U : Orc (St × Sim)) t, ((U.map fun r => ((.inr r.1 : Y ⊕ St), r.2)).run (lazy (MM.univ Y)) t).Supp x →
              (∀ r, (U.run (lazy (MM.univ Y)) t).Supp r → r.1.2.pairs.length ≤ s.1.pairs.length + 1) →
              x.1.2.pairs.length ≤ s.1.pairs.length + 1 := fun U t a b => by
            have z : ((U.map fun r => ((.inr r.1 : Y ⊕ St), r.2)).run (lazy (MM.univ Y)) t).E
                (fun r => if r.1.2.pairs.length ≤ s.1.pairs.length + 1 then 0 else 1) ≤ 0 := by
              rw [E_run_map]; exact E_le_const _ Rat.le_refl fun r hr => by rw [if_pos (b r hr)]
            have := eq_zero_of_E_le_zero _ (fun r => by split <;> decide) z x a
            exact Classical.not_not.1 fun c => by rw [if_neg c] at this; cases this
          exact e _ _ hx fun r hr => step_add _ _ _ _ _ hr ▸ add_length_le ..
        rw [add]
        refine le _ _ ?_
        simp only [isPerm, Nat.add_sub_cancel]
        have l2 := Nat.mul_le_mul_left n (show n + 1 + 2 * x.1.2.pairs.length ≤ n + 3 + 2 * s.1.pairs.length by omega)
        simp only [Nat.mul_add, Nat.add_mul] at l2 ⊢
        omega) D N 0 h (by clear h ‹Reach ..›; induction D with
      | ret => trivial
      | ask q k ih => exact ⟨Nat.le_refl _, ih⟩
      | coin d k ih => exact fun b _ => ih b) (Sim.start T, [])
  intro g hg
  have := k (fun r => g r.1) fun r => hg r.1
  simp only [Prog.out, sysI, sysJ, E_map, E_bind, E_pure]
  refine Rat.le_trans this (le_of_eq' ?_)
  simp only [termLong, Sim.start, Rat.natCast_mul, Rat.natCast_add]
  rfl
end Threshold.Sponge
