import Moulin.Proof.Engine.BaseLaw
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.End.Stay
import Moulin.Proof.Majority.Flow.Base
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.FullBase
import Moulin.Proof.Majority.Link.Lazy
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
variable {G : Setup}
  {ρ : Rules G}

attribute [local irreducible] answer MoulinUnaided.Whole.LatticeCommit.comKeys

theorem Redraws.none {Z γ δ : Type} {W : Z → Type} {κ : δ → PMF δ} (p : Common.Prog Z W γ) (f : γ → δ) (h : ∀ a, κ (f a) = .pure (f a)) :
    Redraws κ (f <$> p) := .after (Hop.leaves_true p) fun a _ => .ret _ (h a)
theorem Redraws.flat {Z γ δ : Type} {W : Z → Type} [Fintype γ] [Nonempty γ] {κ : δ → PMF δ} (g : γ → δ)
    (h : ((Common.unif γ).map g).bind κ = (Common.unif γ).map g) : Redraws κ (g <$> ofCoins (Coin.unif γ : Coin.Prog Z W γ)) := by
  have e : (PMF.uniformOfFintype (Fin (Fintype.card γ - 1 + 1))).map
      (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm = Common.unif γ := lawM_unif 0 γ
  refine .last _ (g ∘ (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm) ?_
  rw [← PMF.map_comp, e, h]
theorem redeal_some {w : World G} {c : ℕ} {a} (hc : w.runs[c]? = some a) (hp : a.dg.past ≠ []) (hl : a.log ≠ []) (π) :
    ∃ s, (w.redeal ρ c π).1 = some s := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 hl)
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 (End.rid_isSome hp)
  exact ⟨_, by simp only [World.redeal, hc, hR, hl, Option.bind_some, Option.map_some, Option.getD_some]; rfl⟩
end Moulin.Engine.Maj.Full
