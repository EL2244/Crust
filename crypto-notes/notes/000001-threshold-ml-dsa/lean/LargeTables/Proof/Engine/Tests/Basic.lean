import LargeTables.Proof.Engine.Plan
import LargeTables.Proof.Rings.Wide

/-! Earlier states of a run: what they share with the last one. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}

theorem slice_le {P : G.Program} (hP : P.Good) {ρ : G.Rg} (x : G.Held ρ) : P.slice x ≤ P.depth := by
  have two := hP.depth
  have lift (l : G.Lift ρ) : P.liftRound l ≤ P.depth := by
    unfold Program.liftRound
    cases h : P.lift ρ l with
    | none => simp
    | some u => simpa using (hP.lifts ρ l u h).2.2.2.2.2.1
  cases x with
  | prog x =>
    have w := (hP.wires ρ x).2.2
    simp only [Program.slice]
    split <;> first | omega | (rename_i r h; rw [h] at w; exact w.2)
  | root l => exact lift l
  | iota l => exact lift l
  | _ => simp only [Program.slice]; split_ifs <;> omega

theorem upto_slices (p : Past G) (hP : p.L.prog.Good) {k : ℕ} (hk : p.L.prog.depth ≤ k) : (p.upto k).L.slices = p.L.slices := by
  funext ρ x
  exact if_pos ((slice_le hP x).trans hk)
theorem upto_points (p : Past G) (hP : p.L.prog.Good) {k : ℕ} (hk : p.L.prog.depth ≤ k) (fake : Bool) (t : G.Table) (j : G.H) :
    ((p.upto k).as C' fake j).points t j = (p.as C' fake j).points t j := by
  have := upto_slices p hP hk
  cases fake
  · exact congrArg (p.L.prog.points j (p.L.drafts t j) p.L.given) this
  · exact congrArg (p.L.prog.points j ((p.as C' true j).drafts t j) p.fake) this

theorem coins_take (v : G.Seen) {n i : ℕ} (h : i < n) : Seen.coins (v.take n) i = Seen.coins v i := by
  simp [Seen.coins, List.getElem?_take, h]
theorem folded_take (P : G.Program) (ρ : G.Rg) (y : G.Pts) (v : G.Seen) {n : ℕ} : ∀ i < n, P.folded ρ y (v.take n) i = P.folded ρ y v i
  | 0, h => by simp only [Program.folded, coins_take v h]
  | i + 1, h => by
    simp only [Program.folded, coins_take v h, folded_take P ρ y v i (Nat.lt_of_succ_lt h), List.getElem?_take, h, if_true]
theorem error_take (P : G.Program) (w : G.Slotted) (v : G.Seen) (ρ : G.Rg) {n i : ℕ} (h : i < n) : P.error w (v.take n) ρ i = P.error w v ρ i := by
  simp only [Program.error, folded_take P ρ _ v i h]
theorem length_le_height {P : G.Program} {ρ : G.Rg} (h : ρ ∈ P.rings) : (P.blocks ρ).length ≤ P.height :=
  le_sup (f := fun ρ => (P.blocks ρ).length) h

theorem upto_digest (p : Past G) {k i : ℕ} (h : i ≤ pubs p.L.prog k) : (p.upto k).digest i = p.digest i := by
  unfold Past.digest
  split_ifs with h0
  · rfl
  · simp only [Past.upto, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos (by omega)]
theorem pubs_mono (P : G.Program) {k k' : ℕ} (h : k ≤ k') : pubs P k ≤ pubs P k' := by
  unfold pubs; split_ifs <;> omega
theorem pubs_levels (P : G.Program) : pubs P (P.depth + 1 + P.height) = P.height + 1 := by unfold pubs; split_ifs <;> omega
theorem pubs_one (P : G.Program) : pubs P (P.depth + 1 + P.height + 1) = P.height + 1 := by unfold pubs; split_ifs <;> omega
theorem pubs_two (P : G.Program) : pubs P (P.depth + 1 + P.height + 2) = P.height + 2 := by unfold pubs; split_ifs <;> omega
theorem pubs_three (P : G.Program) : pubs P (P.depth + 1 + P.height + 3) = P.height + 3 := by unfold pubs; split_ifs <;> omega

/-- A factor of a log with weight. -/
theorem factor_ne {Q Ω : Type} {R : Q → Type} {W : Peeks.World R Ω} {ω : Ω} {τ : Peeks.Log R} (h : W.weight ω τ ≠ 0) {e} (he : e ∈ τ) :
    W.f ω e.1 e.2 ≠ 0 := fun z => h (List.prod_eq_zero (List.mem_map.2 ⟨e, he, z⟩))
theorem pure_ne {β : Type} {a b : β} (h : (pure a : PMF β) b ≠ 0) : b = a := by
  by_contra n
  exact h (PMF.pure_apply_of_ne _ _ n)

end LargeTables.Engine.Tests
