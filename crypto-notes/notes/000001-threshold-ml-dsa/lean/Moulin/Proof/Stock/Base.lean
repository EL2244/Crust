import Moulin.Proof.Circuit.Base2
import Moulin.Proof.Stock.Plan
open Common Common.Coin

noncomputable section
namespace Shared.Circuit.Stock
open Classical Finset
open scoped ENNReal

variable {α β γ : Type} {n : ℕ} {H : Bytes → Out}

theorem lawH_ret (a : α) : lawH H (.ret a) = .pure a := rfl
theorem lawH_coin (k : Fin (n + 1) → Coin.P α) :
    lawH H (.coin n k) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => lawH H (k i) := rfl
theorem lawH_ask (x : Bytes) (k : Out → Coin.P α) : lawH H (.ask x k) = lawH H (k (H x)) := rfl
theorem lawH_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) :
    lawH H (Coin.unif β >>= f) = (PMF.uniformOfFintype β).bind fun b => lawH H (f b) := law_unif_bind β f _
theorem lawH_unif (β : Type) [Fintype β] [Nonempty β] : lawH H (Coin.unif β) = PMF.uniformOfFintype β := by
  have := lawH_unif_bind (H := H) β pure
  rwa [bind_pure, show (fun b => lawH H (pure b)) = PMF.pure from rfl, PMF.bind_pure] at this
theorem leaf_of_lawH {p : Coin.P α} {a : α} (h : a ∈ (lawH H p).support) : Leaf p a := by
  induction p with
  | ret b => rw [lawH_ret, PMF.mem_support_pure_iff] at h; exact h ▸ Leaf.ret _
  | coin n k ih =>
    rw [lawH_coin, PMF.mem_support_bind_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact Base.leaf_coin.2 ⟨i, ih i hi⟩
  | ask x k ih => exact Base.leaf_ask.2 ⟨_, ih _ h⟩

end Shared.Circuit.Stock
