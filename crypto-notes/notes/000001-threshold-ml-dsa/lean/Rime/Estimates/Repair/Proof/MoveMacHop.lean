import Rime.Estimates.Repair.Proof.MoveMacAct
import Rime.Estimates.Repair.Proof.MoveMacWon
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

def start (vk : Party G → Option G.W.identity.VK) : Over G := ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩
theorem first3_eq (lv : ℕ) (T : Signer G) (c : Win) :
    first3 lv T c = (fun y => (y.1, start y.1, y.2)) <$> second (seedFirst T c) := rfl
omit M in
theorem good_start (g : Tab3 T) (vk : Party G → Option G.W.identity.VK) : Good g (start vk) :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
theorem hop_le (T : Signer G) (c : Win) (hc : ∀ x, Countable (T.A x))
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat 5 T c).chance A ≤ (Game.on law3 (firstG T c) hostG fun a s => last3 6 T c a s.1).chance A +
      (Game.on law3 (firstG T c) hostG fun _ s => bad s).chance A := by
  have := countable3 hc
  rw [flat_on]
  refine on_le_won law3 (fun g (s : Over G × Still.State T) (t : St T) => s = t.1 ∧ Good g t.1.1)
    (fun g t => Settled g t.1.1 t.2) (fun g F F' le => ?_) (fun g x s t F F' hR _ one won le => step_le g x s t hR one won le)
    (fun g x t w => stay g x t w) (fun g a t w => ?_) (fun g a s t hR _ => ?_) A
  · simp only [firstG, first3_eq, fixed_map, avg_map, Function.comp_def]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, good_start g y.1⟩
  · rw [won_bad g t w]; simp
  · rw [hR.1]; exact le_self_add
end Rime.Estimates.Repair.Moves.MacHop
