import MoulinMajority.Proof.Packed.FindPlan
import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Witness.PackedOnBytes.PassValProj
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : Party G → PartyState G)

theorem said_proj : said t (proj ∘ γ) o n = said t γ o n := by
  funext j; unfold said; rw [sentAt_proj]
theorem coverOf_proj (r : Broadcast G) (m j : ℕ) : coverOf t (proj r) m j = coverOf t r m j := by
  unfold coverOf tiedOf; simp only [live_proj]
theorem due_proj : due t (proj ∘ γ) o n = due t γ o n := by
  unfold due past
  simp only [said_proj]
  funext b j
  simp only [RoundLog.gives, RoundLog.read, List.map, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim, Function.comp_apply,
    coverOf_proj]

variable {t γ} {γ' : ℕ → Broadcast G}
theorem sentAtP_congr (h : ∀ e < n, proj (γ e) = proj (γ' e)) : sentAt t γ i n = sentAt t γ' i n := by
  rw [← sentAt_proj t γ, ← sentAt_proj t γ']; exact sentAt_congr i fun e he => h e he
theorem saidP_congr (h : ∀ e < n, proj (γ e) = proj (γ' e)) : said t γ o n = said t γ' o n := by
  funext j; unfold said; rw [sentAtP_congr j n h]
theorem goesP_congr (h : ∀ e ≤ n, proj (γ e) = proj (γ' e)) : Goes t γ n ↔ Goes t γ' n := by
  rw [← goes_proj t γ, ← goes_proj t γ']; exact goes_congr fun e he => h e he
theorem dueP_congr (h : ∀ e < max n 4, proj (γ e) = proj (γ' e)) : due t γ o n = due t γ' o n := by
  rw [← due_proj t γ, ← due_proj t γ']
  have h' : ∀ e < max n 4, (proj ∘ γ) e = (proj ∘ γ') e := h
  unfold due
  have hp : past t (proj ∘ γ) o = past t (proj ∘ γ') o := by
    unfold past
    simp only [List.map_cons, List.map_nil]
    rw [saidP_congr 1 o fun e he => congrArg proj (h' e (by omega)), saidP_congr 2 o fun e he => congrArg proj (h' e (by omega)),
      saidP_congr 3 o fun e he => congrArg proj (h' e (by omega)), h' 1 (by omega), h' 2 (by omega), h' 3 (by omega)]
  rw [hp, saidP_congr n o fun e he => congrArg proj (h' e (by omega))]
end MoulinMajority.ByteMove.PkWit.Pass.Val
