import SpongeJoin.LJBud
/-! The reduction calls H for first chunks of SHAKE256 only. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog E2E E2E.RO Fields MM Spec Classical
open Threshold.Orc (budget_map)

theorem askR_head (E : Env) (pad : Tbl) (p : XQ) : Budget RCmd.isHash (askR E pad p) (isHead (.xof p)) := by
  by_cases c : p.1 = .shake256 ∧ p.2.2 = 0
  · obtain ⟨d, x, i⟩ := p
    obtain ⟨rfl, rfl⟩ := c
    exact budget_askR costs_all.1 E pad _
  refine Budget.mono ?_ (Nat.zero_le _)
  unfold askR answerT Orc.answer
  split
  · trivial
  cases Orc.known E (fun _ => []) p with
  | some y => trivial
  | none =>
    obtain ⟨z, e⟩ : ∃ z, (route p).1 = .ro z := by rw [route, if_neg c]; split <;> exact ⟨_, rfl⟩
    simp only [Option.map_none, Option.getD_none, Sum.elim_inr, id, e]
    exact ⟨Nat.le_refl 0, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩
theorem red_head {code : Entry → Lang.Proc} {room} {C : Nat} (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) {E pad} (W U s) (q : Cmd XQ) :
    Budget RCmd.isHash (red code room W U E pad s q) (1 * isHead q + (1 * C + 0) * q.isCall) := by
  cases q with
  | xof p => exact budget_map ((askR_head E pad p).mono (by omega)) _
  | _ => exact red_budget costs_all.1 code room W U C hC E pad s _
end Threshold.Moulin.Ora
