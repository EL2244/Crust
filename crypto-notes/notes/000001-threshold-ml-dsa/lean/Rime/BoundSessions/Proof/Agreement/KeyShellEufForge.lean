import Rime.BoundSessions.Proof.Agreement.KeyShellEufSeed
import Rime.BoundSessions.Proof.KeyGeneration.ShellEufForge
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Fit HonestParty)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (W found serve)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.Keygen.Shell (avg_unif lazy_le' lazy_sample leaves_fixed)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (begin countable_below found law lazy_forging lazy_opening low_signer off_host opening preset serve signer toEuf track_keyed whole whole_host whole_wins)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} {w : ℕ} {C' : PieceSet G} {ld : Party G}

theorem forged_le (fit : Fit T C' ld w) (c : Agreement.Event) (A : Attacker T) :
    (noted T c fun e _ => e.forged).chance A ≤ (forging (HonestParty G) G.W.identity).chance ((toEuf T).run A) := by
  have := countable_below fit.count
  refine (on_le (law T) (f' := opening T) (h' := fun x s => (serve x s).via signer) (l' := fun f s => (·.isSome) <$> found f s)
    (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A).trans ?_
  · subst e; exact avg_le_avg fun y _ => h _ _ _ rfl
  · subst e
    obtain ⟨y, k, -, e, e'⟩ := fixed_ending g c a s
    rw [fixed_map, fixed_map, e, e', PMF.map_comp, map_true, map_true, avg_pure, ← avg_const (fixed g _) (indB y.isSome)]
    exact avg_le_avg fun b _ => by simp
  rw [forging, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e : play (opening T) (fun x s => (serve x s).via signer) (fun f s => (·.isSome) <$> found f s) A =
      opening T >>= fun y => ((·.isSome) <$> whole A y).via signer := by
    simp only [play, whole, Hop.via_bind, Hop.via_serve, low_signer, map_eq_pure_bind, LawfulMonad.bind_assoc, Hop.via_pure]
  rw [e, ← Moment.fill_all (ν := law T) (e := fun i : HonestParty G => .inr (.seed i .host)) (T := fun _ => none)
    (fun a b h => Subtype.ext (by simpa using h)) (fun _ => rfl) (fun _ => rfl) preset (fun x i => dif_pos i.2) fun x z h => ?_]
  · rw [play, map_eq_pure_bind, LawfulMonad.bind_assoc, bind_true, lazy_sample, bind_true]
    refine avg_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
    rw [lazy_opening]
    refine (off_host x _ (calls_add (m := 0) (whole_host fit A _) fun _ => calls_pure _) _ (fun _ => none) (fun i => dif_pos i.2) fun z h => ?_).trans ?_
    · unfold preset; split
      · cases h
      · rfl
    refine le_trans ?_ (congrArg (· true) (lazy_forging x (whole A (begin fun i => (G.W.identity.gen (x i)).1)) _ (fun _ => none) [])).ge
    rw [← map_eq_pure_bind, Hop.via_map, ← track_keyed x _ [], Functor.map_map]
    refine lazy_le' _ _ _ fun g => ?_
    rw [fixed_map, fixed_bind, map_true, bind_true]
    refine avg_le_avg fun r hr => ?_
    have := leaves_fixed g (whole_wins x A) r hr
    rcases r with ⟨_ | f, L⟩
    · simp [indB]
    · simp [indB, fixed_pure, (this f rfl).1, (this f rfl).2]
  · unfold preset; split
    · split_ifs with c
      · exact (h ⟨_, c⟩ rfl).elim
      · rfl
    · rfl
end Rime.BoundSessions.Agreement.Keygen.Shell
