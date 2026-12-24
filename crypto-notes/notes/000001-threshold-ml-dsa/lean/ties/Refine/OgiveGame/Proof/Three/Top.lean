import Refine.OgiveGame.Proof.Three.Moves
import Refine.OgiveGame.Proof.Game.Mean
import Common.Hops.Proof.LawVal
import Ogive.Main
/-! # From single moves to the bound for three signers -/
noncomputable section
namespace Refine.Ogive.Play.Three
open Classical Finset Function Common Common.Hop
open _root_.Ogive (Ora)
open _root_.Ogive.Three (State vector game)
variable {Y : Setup}

theorem rel_start (K : Calls Y) (g a fit drawn) : Rel K g a fit drawn ⟨.start, keepers a 0 0, []⟩ ⟨false, 0, fun _ => none, keepers a 0 0⟩ .start :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩, nofun, nofun,
    fun _ => by simp [keepers, bare, Keeper.new, signer], fun _ => .new _, fun _ _ => .new _ ⟨rfl, rfl, rfl, rfl⟩, nofun⟩
theorem wins_le (same : ∀ r, Same r) (K : Calls Y) (G : Goal) (A : Player Y) (fit : Y.Fit) (g) (drawn : Drawn g) :
    wins K g G A ≤ fixed g ((game G.model).play (toModel A)) true := by
  unfold game toModel
  rw [play_on]
  refine le_of_le_of_eq ?_ (congrArg (· true) (fixed_play (g := g) _ _ State.start (fun a x σ => (a, x, σ)) handler ?_ _ A front _)).symm
  · refine bind_le fun a _ => bind_le fun x _ => ?_
    exact simulate (Rel := Rel K g a fit drawn) (host := host K g a x) (front := front a) (h := handler a x) (fun y s n σ h => both h same y)
      (fun o s => .pure (∃ k ∈ s.σ.key, Wins G g (.of a (vector a.2 k)) s.log o))
      (fun o σ => fixed g (σ.key.elim (pure false) fun k => Ogive.wins G.model (.of a (vector a.2 k)) σ.log o))
      (fun o s n σ h => by rw [h.ideal.2.2.1]; exact verdict_le _ _ fit h.log) (A a) _ _ _ (rel_start K g a fit drawn)
  · rintro a x (z | m) σ
    · exact (Functor.map_map (·, σ) (fun r => (r.1, a, x, r.2)) z.answer).symm
    · rfl
theorem carried_of (same : ∀ r, Same r) : Carried := fun _ K G A fit => ⟨wins_le same K G A fit,
  (mean_le _ (fun _ => PMF.coe_le_one _ _) _ (wins_le same K G A fit)).trans_eq (chance_eq (game G.model) (toModel A)).symm,
  fun _ _ h => counted_of _ (fun _ z _ => (Tame.oracle z).map _) tame_front h⟩
/-- The rows of the text for three signers are the lines of the model. -/
theorem line_of {ρ : Row} (h : ρ ∈ rows) (n : ρ.n ≠ 0) : ∃ r ∈ Ogive.Three.rows, r.ρ = model ρ ∧ r.N = ρ.n := by
  have : ∀ k < 12, ∃ r ∈ Ogive.Three.rows[k]?, ∃ x ∈ rows[k]?, r.ρ = model x ∧ r.N = x.n := by
    intro k hk
    interval_cases k <;> exact ⟨_, rfl, _, rfl, rfl, rfl⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have lt : k < 12 := by
    by_contra c
    have : k < 16 := hk
    interval_cases k <;> first | exact c (by decide) | exact n rfl
  obtain ⟨r, m, x, e, z⟩ := this k lt
  rw [List.getElem?_eq_getElem hk] at e
  cases e
  exact ⟨r, List.mem_of_getElem? m, z⟩
theorem goal_le (G : Goal) (B) : (game (Γ := Y.Γ) G.model).chance B ≤ (game Ogive.Unopened).chance B := by
  cases G
  exacts [Ogive.Main.threeApprovals _ _, le_rfl]
theorem secure_of (same : ∀ r, Same r) : Secure := fun Y K G A fit cap => by
  have three := fit.1.2
  rw [if_pos (show Y.τ.form = .three from rfl)] at three
  obtain ⟨r, m, e, n⟩ := line_of fit.row three.1
  refine ⟨r, m, e, n.trans three.2.1.symm, fun q M c x hx => ?_⟩
  obtain ⟨-, le, count⟩ := carried_of same Y K G A fit
  have hosts := Ogive.Main.threeHosts Y.Γ
  exact ⟨fun b => le.trans ((goal_le G _).trans
    (Ogive.Main.threeInNumbers r m Y.Γ ⟨e.symm, e ▸ rfl⟩ cap _ _ _ (count q M c) x hx b)),
    hosts.2 _ _ (hosts.1 _ _ _ (count q M c))⟩
end Refine.Ogive.Play.Three
