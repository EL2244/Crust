import Pingo.Game.Inner.Masking.Plain
import Pingo.Game.Inner.Ledger.Seats
import Pingo.Squares.Main
import Pingo.Relation.Main

/-! # Pingo: the price of a masked `κ` -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {a : ℝ}

theorem J_nonneg : 0 ≤ Masks.J := (lt_trans (by norm_num) Masks.jValue.1).le
/-- The sum of the prices of single entries, from a bound on their squares. -/
theorem price_le {ι : Type} [Fintype ι] {q : ι → ℝ} {B : ℝ} (a2 : 2 ≤ a) (h : ∑ e, q e ≤ B) :
    ∑ e, (a * (0.51 * Masks.J * (q e / 4 ^ 43)) + 2 ^ (-86.9 : ℝ)) ≤
      a * (0.51 * Masks.J * (B / 4 ^ 43)) + Fintype.card ι * 2 ^ (-86.9 : ℝ) := by
  have := J_nonneg
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  gcongr

theorem costs_kappa (f : Facts Γ C part) (a2 : 2 ≤ a) (a12 : a ≤ 2 ^ 12) {pid : Dig} {n j : Place Γ} (i : Sides C part)
    (h : i.l.Allows C i.s.tapes i.s.pick (.kappa pid n j)) : Costs key a (.inr (.kappa pid n j)) i
      (.ofReal (exp (a * (0.51 * Masks.J * (Bound.kappaSum Γ.row / 4 ^ 43)) + 128 * 2 ^ (-86.9 : ℝ)))) := fun F G c _ ih => by
  obtain ⟨new, L, eL, hj, -, act⟩ := id h
  let name : Fin 128 → Masked Γ := .kappa pid n (L.S j)
  let p := part (L.S j) (L.team n)
  have fresh t : name t ∉ i.U := fun m => by
    obtain ⟨j', m, L', e, e'⟩ := i.was _ m
    cases eL.symm.trans e; cases L.S.injective e'; exact new m
  have e1 W (φ : Reply Γ (.inr (.kappa pid n j)) × Whole Γ → ℝ≥0∞) :
      mean (hostAt 11 C key part (.inr (.kappa pid n j)) ((i.l, i.f, i.s.lay W i.v₁ i.P), i.t)) φ =
      (fun y => φ (y, (⟨.kappa pid n j, y⟩ :: i.l, i.f, i.s.lay W i.v₁ i.P), i.t)) fun t =>
        p.kappa t + value (without j (rowPieces C L i.s.tapes (name t) (W (name t)))) := by
    rw [mean_hostAt_allowed (s := i.s.lay W i.v₁ i.P) h]
    simp only [stage, Nat.reduceLT, if_true, base, truth, layoutFor, Option.mem_def.1 eL, Option.elim, map_pure, mean_lawWith_pure,
      pieces_lay]
    rfl
  have e2 W (φ : Reply Γ (.inr (.kappa pid n j)) × Whole Γ → ℝ≥0∞) :
      mean (hostAt 12 C key part (.inr (.kappa pid n j)) ((i.l, i.f, i.s.lay W i.v₂ i.P), i.t)) φ =
      mean (Subgaussian.pi fun t => (others C L j (rowPieces C L i.s.tapes (name t) (W (name t))) + ·) <$>
        Masks.bar ((name t).size + 43)) fun y => φ (y, (⟨.kappa pid n j, y⟩ :: i.l, i.f, i.s.lay W i.v₂ i.P), i.t) := by
    rw [mean_hostAt_allowed (s := i.s.lay W i.v₂ i.P) h]
    simp only [stage, Nat.lt_irrefl, if_false, Option.mem_def.1 eL, Option.elim, mean_lawWith_map, mean_every, blank, pieces_lay]
    rfl
  simp only [Sides.one, Sides.two, mean_map, e1, e2, value_row _ f.row f.few hj, mix_notMem (fresh _)] at ih ⊢
  have room := Squares.room _ _ (f.passes ⟨_, card_team f.row L n⟩ _ (place_mem_team.2 act))
  refine masked_step (fun _ _ e => by cases e; rfl) fresh (.inl (keptSet f.row C L j)) p.kappa
    (fun t ρ => others C L j (rowPieces C L i.s.tapes (name t) ρ)) (fun t ρ b => others_row _ f.row f.few hj ..) a2 a12
    (fun t => (room.2.2.2.1 f.row.tuned.deviation t).le) ((price_le a2 (B := Bound.kappaSum Γ.row) ?_).trans (by simp)) i.Z₁ i.Z₂
    (fun y W => F (y, (⟨.kappa pid n j, y⟩ :: i.l, i.f, i.s.lay W i.v₁ i.P), i.t))
    (fun y W => G (y, (⟨.kappa pid n j, y⟩ :: i.l, i.f, i.s.lay W i.v₂ i.P), i.t)) c fun W₁ W₂ y old hy => ?_
  · have : (49 : ℝ) * ∑ t, (p.kappa t : ℝ) ^ 2 ≤ (Γ.row.Bt : ℝ) ^ 2 := by exact_mod_cast room.2.2.2.2
    simp only [name, Masked.size, kappaSize, ← sum_div, Bound.kappaSum]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ih y { i with
    l := ⟨.kappa pid n j, y⟩ :: i.l, U := i.U ∪ Set.range name, Z₁ := W₁, Z₂ := W₂, legal := .cons _ i.legal h
    late := fun _ _ _ _ m => i.late _ _ _ _ ((Ledger.has_cons.1 m).resolve_left nofun)
    was := fun x m => ?_
    kappa := fun pid' n' j' b m => ?_ }
  · obtain m | ⟨t, rfl⟩ := m
    · exact (i.was x m).cons h
    · exact ⟨j, Ledger.has_cons.2 (.inl rfl), L, h.layout eL, rfl⟩
  rcases List.mem_cons.1 m with m | m
  · cases m
    exact ⟨L, h.layout eL, fun t => ⟨.inr ⟨t, rfl⟩, by rw [hy, value_row _ f.row f.few hj]⟩⟩
  · obtain ⟨L', e, u⟩ := i.kappa _ _ _ b m
    exact ⟨L', h.layout e, fun t => ⟨.inl (u t).1, by rw [old _ (u t).1]; exact (u t).2⟩⟩
end Pingo.Game.Masking
