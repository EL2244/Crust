import Rime.Estimates.Repair.Proof.MoveClashTwin
import Rime.Estimates.Repair.Proof.MoveCountFlat
import Rime.Estimates.Repair.Proof.MoveMacAct
import Rime.Estimates.Repair.Proof.MoveMacWon
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

def lostGame (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on law3 (flatFirst 1 T c) (Law.nest (moves 1 T).host down) fun _ s => pure s.1.lost
theorem step_le (g : Tab3 T) (x : Call T) (s t : Over G × Still.State T)
    {F : x.Reply × (Over G × Still.State T) → ℝ≥0∞} {F' : x.Reply × (Over G × Still.State T) → ℝ≥0∞} (hR : s = t)
    (nw : ¬ t.1.lost = true) (one : ∀ r, F r ≤ 1) (won : ∀ r, r.2.1.lost = true → 1 ≤ F' r)
    (le : ∀ r s' t', s' = t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed g (Law.nest (moves 0 T).host down x s)) F ≤ avg (fixed g (Law.nest (moves 1 T).host down x t)) F' := by
  subst hR
  obtain ⟨o, st⟩ := s
  have hl : o.lost = false := by simpa using nw
  change avg (fixed g (hostAt 0 x o st)) F ≤ avg (fixed g (hostAt 1 x o st)) F'
  unfold hostAt
  rw [if_neg (by simp [hl]), if_neg (by simp [hl]), fixed_map, fixed_map, avg_map, avg_map]
  exact (twin_act (g := gs g) x o).fixed g (fun _ => rfl) st (fun r => one _) (fun b t' w => won _ w)
    fun a b t' e => by subst e; exact le _ _ _ rfl
theorem stay (g : Tab3 T) (x : Call T) (t : Over G × Still.State T) (w : t.1.lost = true) :
    ∀ r ∈ (fixed g (Law.nest (moves 1 T).host down x t)).support, r.2.1.lost = true := by
  obtain ⟨o, st⟩ := t
  intro r hr
  change r ∈ (fixed g (hostAt 1 x o st)).support at hr
  unfold hostAt at hr
  rw [if_pos w, fixed_map, PMF.support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  have e := (leaves_lost g x o).support g (fun _ => rfl) st r' hr'
  show r'.1.2.lost = true
  rw [e]; exact w
theorem hop_le (T : Signer G) (c : Win) (hc : ∀ x, Countable (T.A x))
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat 0 T c).chance A ≤ (flat 1 T c).chance A + (lostGame T c).chance A := by
  have := countable3 hc
  rw [flat_on, flat_on]
  refine on_le_won law3 (fun _ (s t : Over G × Still.State T) => s = t) (fun _ t => t.1.lost = true)
    (fun g F F' le => avg_le_avg fun y _ => le _ _ _ rfl) (fun g x s t F F' hR nw one won le => step_le g x s t hR nw one won le)
    (fun g x t w => stay g x t w) (fun g a t w => ?_) (fun g a s t hR _ => ?_) A
  · rw [w]; show 1 ≤ _ + (PMF.pure true) true
    rw [PMF.pure_apply, if_pos rfl]; exact le_add_self
  · subst hR; exact le_self_add
end Rime.Estimates.Repair.Moves.Clash
