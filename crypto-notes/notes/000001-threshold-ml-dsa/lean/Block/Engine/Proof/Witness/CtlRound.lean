import Block.Engine.Proof.Witness.CtlJoin
import Block.Engine.Proof.Witness.CtlRoundAns
import MoulinUnaided.Proof.EngineWitness.CtlRound
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (cell_smul co_one size_smul)
export MoulinUnaided.Engine (Witness.Ctl.Round.sign_gamma Witness.Ctl.Round.μ Witness.Ctl.cell_one)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
attribute [local irreducible] size rounded cen cut pos onCo poly
namespace Round

def gone (_ : Fin 728) : O := (-4 : ℤ) • 1
def moves (B : Scene four) (m : Field four → O) : Field four → O
  | .line (.ko r) => Γ • rounded Γ (cen QK (m (.line (.ko r)))) + rem - m (.line (.ko r))
  | .tau (.ko r) => Γ • rounded Γ (cen QK (m (.tau (.ko r)))) + off - m (.tau (.ko r))
  | .line (.cl e) => B.Ξ e 0 0 0 μ
  | _ => 0
def plot : Plot four := ⟨fun B _ m => moves B m, fun _ => 0,
  Sum.elim (fun _ => 0) fun y => cell (gone y.1) y.2 - cell ((0 : Fin 728 → O) y.1) y.2, 0⟩
theorem mild : plot.Mild where
  ring B γ m f := by
    rcases f with (l | _ | _ | _ | _ | _ | l | x)
    · cases l
      case cl e => exact ⟨In_Ξ B e _ _ _ _, fun _ h => h.elim⟩
      case ko r => exact ⟨In_all _, fun _ h => h.elim⟩
      all_goals exact ⟨In_zero (by simp [Field.stride, Relation.stride]), fun _ _ => rfl⟩
    case tau =>
      cases l
      case ko r => exact ⟨In_all _, fun _ h => h.elim⟩
      all_goals exact ⟨In_zero (by simp [Field.stride, Relation.stride]), fun _ _ => rfl⟩
    case z => cases x <;> exact ⟨In_zero (by simp [Field.stride, Part.stride]), fun _ _ => rfl⟩
    all_goals exact ⟨In_zero (by simp [Field.stride]), fun _ _ => rfl⟩
  zero _ _ _ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  ka _ _ _ _ := (len1_le _).trans (by show 16384 * size 0 ≤ _; rw [size_eq_zero.2 rfl]; norm_num)
  apart B B' m m' f hf _ _ _ _ hm := by
    rcases f with (l | _ | _ | _ | _ | _ | l | _)
    · cases l
      case cl e => exact absurd hf (by simp [Field.step])
      case ko => simp only [plot, moves, hm (.line (.ko _)) (by simp)]
      all_goals rfl
    case tau => exact absurd hf (by simp [Field.step])
    all_goals rfl
theorem cell_gone : cell (gone 0) 0 ≠ 0 := by
  rw [gone, cell_smul, cell_one]
  decide
theorem size_gone (p : Fin 728) : size (gone p) ≤ 2 ^ 10 := by
  have h1 : size (1 : O) ≤ 1 := size_le_iff.2 fun n => by rw [co_one]; split_ifs <;> simp
  rw [gone, size_smul, show (-4 : ℤ).natAbs = 4 from rfl]
  omega
end Round
open MoulinBlock.Engine.Witness.Ctl.Round

theorem needed_ko (hG : Given) : Needed .ko (1 / 2 ^ 33) := by
  obtain ⟨s, hs⟩ := exists_special
  refine needed_at hG mild hs.rings hs.binding (.inr ⟨rfl, rfl, hs.long⟩) fun τ k hτ hk hgo => ?_
  have h := Plot.last hG mild hs.rings hτ hgo
  obtain ⟨es, -, eL, -⟩ := plot.fixed 0 τ k (first s)
  set D := plot.end τ k s with hD
  set Δ := plot.diff τ k s with hΔ
  have ha : ∀ i, D.s.a i = if i = 0 then 2 else 0 := by rw [es]; exact hs.a
  have hko (r : Fin 1) : Δ (.line (.ko r)) = Γ • rounded Γ (cen QK (τ.sent D 0 (challenge k.2.2) (.line (.ko r)))) + rem -
      τ.sent D 0 (challenge k.2.2) (.line (.ko r)) := by
    rw [← plot.mine_eq 0 τ k (first s) (.line (.ko r))]; rfl
  have htau (r : Fin 1) : Δ (.tau (.ko r)) = Γ • rounded Γ (cen QK (τ.sent D 0 (challenge k.2.2) (.tau (.ko r)))) + Round.off -
      τ.sent D 0 (challenge k.2.2) (.tau (.ko r)) := by
    rw [← plot.mine_eq 0 τ k (first s) (.tau (.ko r))]; rfl
  have hcl (e : Fin 36) : Δ (.line (.cl e)) = D.Ξ e 0 0 0 μ := by
    have a := plot.alike 0 τ k (first s) 6 (by simp)
    exact Ξ_lk_congr a.s a.L (a.c2 le_rfl).2 e μ
  have hc : Calmly D (challenge k.2.2) Δ (onLk fun _ => challenge k.2.2) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ => slip_plain _ (by simp) ⟨rfl, rfl⟩,
      fun _ => slip_plain _ (by simp) ⟨rfl, rfl⟩⟩
  obtain ⟨t14, hΩ⟩ := t14_ko hG.own h hko
  have hans := answer_ko hG.own h hko (sign_gamma hk) (by rw [es]; exact hs.ka) (fun _ => rfl) htau hc
  have hΩ' (r : Fin 1) : D.Ω r = τ.os r + τ.w (.lk r) + (0 : Fin 1 → O) r := (hΩ r).trans (add_zero _).symm
  have hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p 0) ((0 : Fin 728 → O) p) ∧ size ((0 : Fin 728 → O) p) ≤ 2 ^ 90 :=
    fun p _ => ⟨by rw [quad_four rfl hs.a, Pi.zero_apply, smul_zero]; exact Cong.refl _ _, by rw [Pi.zero_apply, size_eq_zero.2 rfl]; norm_num⟩
  refine ⟨Plot.fine hG mild hs.rings hτ hgo (.inr t14) (.inr ?_) ⟨.inr ?_, .inr ?_, .inl rfl⟩ (.inr ?_) (.inr ?_),
    Plot.lost_moved mild (δ := gone) (Plot.total_eq hG mild hs.rings hτ hgo hΩ' hκ rfl)
      (by rw [show plot.ε = 0 from rfl, add_zero]; exact cell_gone)⟩
  · exact h.two ▸ h.t16 hG.own
  · exact h.binds hG.own hc hans rfl (fun _ _ => slip_plain _ (by simp) ⟨rfl, rfl⟩) (slip_plain _ (by simp) ⟨rfl, rfl⟩)
  · exact h.claims hG.own hans fun e => slip_cl (In_gamma _) e rfl (fun _ => rfl)
      (funext fun x => by cases x <;> rfl) (hcl e) fun p => by
        rw [quad_four eL ha, quad_four eL ha, μ, mul_smul_comm, mul_one]; exact Cong.refl _ _
  · refine h.t19 hG.own (dpr := 0) fun e he => ?_
    rw [hcl, Ξ_bridge D he, co_zero]
    simp [nth, Int.ModEq]
  · refine Plot.t20 hG mild hs.rings hτ hgo (μ := μ) (δ := gone) hΩ' hκ (fun p _ => ⟨by
      rw [quad_four rfl hs.a, Pi.sub_apply, Pi.zero_apply, zero_sub, μ, smul_neg, gone, neg_smul]; exact Cong.refl _ _,
        size_gone p⟩) rfl
      fun e _ => ?_
    rw [← hΔ, ← hD, hcl]
    simp [nth, plot, Int.ModEq]
end MoulinBlock.Engine.Witness.Ctl
