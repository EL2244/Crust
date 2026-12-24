import Common.Hops.Proof.Eval
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Figures.Bridge
import Rime.Witness.Live.SignBase
open Common
noncomputable section
namespace Rime.Estimates.Strict.Wit
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
variable {α β : Type}
theorem apart_from (f : α → Option β) {x₀ : α} (h₀ : (f x₀).isSome) (h : ∀ l : List β, l.length ≤ 256 → ∃ x b, f x = some b ∧ b ∉ l) :
    ∀ n < 256, ∃ X : Fin (n + 1) → α, X (Fin.last n) = x₀ ∧ (∀ k, (f (X k)).isSome) ∧ Injective fun k => f (X k)
  | 0, _ => ⟨fun _ => x₀, rfl, fun _ => h₀, fun a b _ => (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm⟩
  | n + 1, hn => by
    obtain ⟨X, z, s, i⟩ := apart_from f h₀ h n (by omega)
    obtain ⟨x, b, e, o⟩ := h ((List.finRange _).filterMap fun k => f (X k)) ((List.length_filterMap_le ..).trans (by simp; omega))
    refine ⟨Fin.cons x X, by rw [← Fin.succ_last, Fin.cons_succ, z], fun k => Fin.cases (by simp [e]) (fun k => s k) k, ?_⟩
    have : (fun k => f ((Fin.cons x X : Fin (n + 2) → α) k)) = Fin.cons (f x) fun k => f (X k) := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    rw [this]
    exact Fin.cons_injective_iff.2 ⟨fun ⟨k, hk⟩ => o (List.mem_filterMap.2 ⟨k, List.mem_finRange _, hk.trans e⟩), i⟩
def highOf (V : ℕ) (A : Mat) (X : Strings) : Option High := (gaussianSample (32 * V, 1) (V, 1) X).map fun x => encodeHigh (Common.image A x)
end Rime.Estimates.Strict.Wit
