import Rime.Estimates.Repair.Proof.Forgery.Plan
import Rime.Proof.Game.SimBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Sim
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret val_draw val_ask)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (g : Table ρ W) (k : Counts) (a : (o : O) → Rep o)
def upperAt : (y : O ⊕ Move ρ W) → State ρ W → PMF (Upper ρ W Rep y × State ρ W)
  | .inl o, s => .pure (a o, s)
  | .inr y, s => fixed g (answer k.devices y s)
def lowerAt : (y : O ⊕ Send ρ W) → Low ρ W → PMF (Lower ρ W Rep y × Low ρ W)
  | .inl o, t => .pure (a o, t)
  | .inr y, t => fixed g (Plain.answer (M := k.caps) y.call t)
theorem val_down (fin : Forgery (setting ρ W) → Low ρ W → ℝ≥0∞) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Forgery (setting ρ W)))
    (vk) (t : Low ρ W) : val (lowerAt g k a) fin ((down ρ W Rep).run A vk) t =
      val (nested (bare (lowerAt g k a)) (down ρ W Rep).host) (fun f u => fin f u.2) (A vk) (.first _, t) := by
  refine (val_aside _ _ fin _ t).trans ((val_serve _ (down ρ W Rep).host (down ρ W Rep).last fin (A vk) (.first _) t).trans ?_)
  exact congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..)
theorem same_of_tables {Φ : Face (signer ρ W)} (st : Φ.Steady) (c : Win) (A : Player Φ)
    (h : ∀ (g : Table ρ W) (a : (o : Φ.O) → Φ.Rep o),
      (avg (fixed g (setup k.devices)) fun y => val (upperAt g k a) (fun f s => fixed g (final k False c f s) true) (A y.1) y.2) ≤
      avg (fixed g (raise ((Repair.game (M := k.caps) (signer ρ W) c).first ()))) fun y =>
        val (nested (bare (lowerAt g k a)) (down ρ W Φ.Rep).host)
          (fun f u => fixed g (raise ((Repair.game (M := k.caps) (signer ρ W) c).last f u.2)) true) (A y.1) (.first _, y.2)) :
    chance Φ k False c A ≤ (@below _ _ k.caps Φ c).chance ((down ρ W Φ.Rep).run A) := by
  have := st.1
  unfold chance game below
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun G => ?_)
  choose g hg using fun z => Drawless.pure G (st.2.2 z)
  choose a ha using fun o => Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (fixed_play (H := upperAt g k a) (L := fun f s => fixed g (final k False c f s) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (fixed_play (H := lowerAt g k a)
    (L := fun f t => fixed g (raise ((Repair.game (M := k.caps) (signer ρ W) c).last f t)) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).symm
  simp only [val_down]
  exact h g a
theorem bare_lower : bare (lowerAt g k a) = low g k a := by
  funext c b; rcases c with (o | y) | e
  exacts [rfl, rfl, e.elim]
theorem host_step (all : ∀ y, Moves g k y) (x : O ⊕ Move ρ W) (s : State ρ W) (u : Links ρ.n × Low ρ W)
    (F : Upper ρ W Rep x × State ρ W → ℝ≥0∞) (F' : Upper ρ W Rep x × Links ρ.n × Low ρ W → ℝ≥0∞) (h : Rel g s u.1 u.2)
    (hF : ∀ r s (u : Links ρ.n × Low ρ W), Rel g s u.1 u.2 → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s → F (r, s) = 0) :
    avg (upperAt g k a x s) F ≤ avg (nested (low g k a) (down ρ W Rep).host x u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  rcases x with o | y
  · refine (avg_pure _ _).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (low g k a) ((down ρ W Rep).host (.inl o) u.1) u.2 = .pure ((a o, u.1), u.2) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · exact all y O Rep a s u.1 u.2 F _ h (fun r s L b e => hF r s (L, b) e) dF
theorem Plan.sim : Plan.Sim := fun opening every stays loses last ρ W Φ k c A st un => by
  refine same_of_tables k st c A fun g a => opening ρ W g k un _ _ _ fun vk s b h => ?_
  rw [bare_lower]
  refine Roster.Core.Sim.live _ _ _ _ (fun s (u : Links ρ.n × Low ρ W) => Rel g s u.1 u.2) (Over k)
    (fun f s d => loses ρ W g k un c f s d) ?_ (fun f s u r => last ρ W g k un c f s u.1 u.2 r)
    (host_step g k a (every ρ W g k un)) (A vk) s (.first _, b) h
  rintro (o | y) s d r hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  · exact stays ρ W g k un _ y s d r hr
end Rime.Estimates.Repair.Model
