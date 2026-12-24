import Sponge.BlocksA
/-! Two lemmas for FiveBlocks: oracles that agree on the asked points give one law, and a list has a cover without repeats. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem under_within {α : Type} {xs : List XQ} {O O' : XQ → Y} (h : ∀ x ∈ xs, O x = O' x) (P : Orc α) (hP : Orc.Within (MM.univ Y) xs P)
    (g : α → Rat) : (under O P).E g = (under O' P).E g := by
  induction P with
  | ret a => rfl
  | ask x k ih => rw [Orc.under_ask, Orc.under_ask, ← h x hP.1]; exact ih _ (hP.2 _ (MM.mem_univ _))
  | coin d k ih => rw [Orc.under_coin, Orc.under_coin]; exact E_congr_supp fun b hb => ih b (hP b hb)
theorem exists_nodup {β : Type} (l : List β) : ∃ u : List β, u.Nodup ∧ ∀ x ∈ l, x ∈ u := by
  induction l with
  | nil => exact ⟨[], .nil, nofun⟩
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := ih
    by_cases e : a ∈ u
    · exact ⟨u, h1, List.forall_mem_cons.2 ⟨e, h2⟩⟩
    · exact ⟨a :: u, List.nodup_cons.2 ⟨e, h1⟩, List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩⟩

end Threshold.Sponge
