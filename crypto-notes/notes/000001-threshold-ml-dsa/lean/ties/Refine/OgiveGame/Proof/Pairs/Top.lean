import Refine.OgiveGame.Proof.Pairs.Join
import Refine.OgiveGame.Proof.Game.Mean
import Ogive.Main
import Common.Hops.Proof.LawVal
/-! # From single moves to the game, and to the bound -/
noncomputable section
namespace Refine.Ogive.Play.Pairs
open Classical Finset Function Common Common.Hop
open _root_.Ogive (Ora)
open _root_.Ogive.Pairs (State answer vector game)
variable {slots : Bool} {Y : Setup slots}

theorem wins_le (same : ∀ r, Same r) (K : Calls Y) (G : Goal) (A : Player Y) (fit : Y.Fit) (g) (drawn : Drawn g) :
    wins K g G A ≤ fixed g ((game G.model).play (toModel A)) true := by
  unfold game
  rw [play_on]
  refine le_trans ?_ (congrArg (· true) (fixed_play (g := g) (unif (Rho × Mat)) Y.Γ.D.piece State.start (fun a x σ => (a, x, σ)) handler
    (fun a x y s => by rcases y with z | m <;> simp only [handler, Functor.map_map] <;> rfl) _ A front
    fun a => ⟨false, 0, [], 0, ∅, keepers a 0 0⟩)).ge
  refine bind_le fun a _ => bind_le fun x _ => ?_
  refine simulate (Rel := Rel K g a fit drawn) (fun y s n σ h => ?_)
    (fun o s => .pure (∃ k ∈ s.σ.key, Wins G g (.of a (vector a.2 k)) s.log o))
    (fun o σ => fixed g (σ.key.elim (pure false) fun k => Ogive.wins G.model (.of a (vector a.2 k)) σ.log o))
    (fun o _ _ _ h => win_le h o) (A a) _ _ _ rel_start
  rcases y with z | rest | ⟨i, b⟩ | ⟨j, b⟩ | ⟨i, r⟩
  exacts [steps_oracle z s n σ h, steps_deal rest s n σ h, steps_toss i b s n σ h, steps_join j b s n σ h, steps_send same i r s n σ h]
theorem tame_front (a) (m : Move Y) (n) : Tame (fun _ => True) (front a (.inr m) n) (2 ^ 13) 2 := by
  rcases m with rest | ⟨i, b⟩ | ⟨j, b⟩ | ⟨i, r⟩ <;> simp only [front]
  · exact ((Tame.send trivial).map _).mono (by omega) (by omega)
  · cases anyOf _
    · trivial
    · exact ((Tame.send trivial).map _).mono (by omega) (by omega)
  · cases Option.bind _ _
    · trivial
    · refine ((Tame.hash _).bind (c' := 0) (m' := 1) fun _ => ?_).mono (by omega) (by omega)
      split
      exacts [(Tame.send trivial).map _, trivial]
  · split
    exacts [trivial, (tame_send ..).any.map _]
theorem carried_of (same : ∀ r, Same r) : Carried := fun _ _ K G A fit =>
  ⟨wins_le same K G A fit, (mean_le _ (fun _ => PMF.coe_le_one _ _) _ (wins_le same K G A fit)).trans (chance_eq (game G.model) (toModel A)).ge,
    fun _ _ h => counted_of _ (fun _ z _ => (Tame.oracle z).map _) tame_front h⟩
theorem row_of {ρ : Row} (h : ρ ∈ rows) (z : ρ.n = 0) : ∃ k, (model ρ, k) ∈ Ogive.Pairs.rows := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> try cases z
  exacts [⟨12, .head _⟩, ⟨9, .tail _ (.head _)⟩, ⟨12, .tail _ (.tail _ (.head _))⟩, ⟨9, .tail _ (.tail _ (.tail _ (.head _)))⟩]
theorem goal_le (G : Goal) (B) : (game (slots := slots) (Γ := Y.Γ) G.model).chance B ≤ (game Ogive.Unopened).chance B := by
  cases G
  exacts [Ogive.Main.pairsApprovals _ _ _, le_rfl]
open _root_.Ogive.Main in
theorem secure_of (same : ∀ r, Same r) : Secure := fun slots Y K G A fit => by
  have fτ := fit.1.2
  rw [if_neg (by cases slots <;> simp [Play.Setup.τ, formOf])] at fτ
  obtain ⟨k, hk⟩ := row_of fit.1.1 fτ.1
  obtain ⟨-, c2, c3⟩ := carried_of same slots Y K G A fit
  refine ⟨k, hk, fun cap q M h key target k0 t0 => ⟨fun k1 t1 => c2.trans ((goal_le G _).trans
    (pairsInNumbers _ hk slots Y.Γ ⟨rfl, rfl⟩ cap _ _ _ (c3 q M h) key target k0 t0 k1 t1)), ?_⟩⟩
  exact (pairsHosts slots Y.Γ).2 _ _ ((pairsHosts slots Y.Γ).1 _ _ _ (c3 q M h))
end Refine.Ogive.Play.Pairs
