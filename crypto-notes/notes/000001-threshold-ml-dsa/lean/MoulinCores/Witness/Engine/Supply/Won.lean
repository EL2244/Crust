import MoulinCores.Witness.Engine.Runs.ShownWon
import MoulinCores.Witness.Engine.First.Won

/-! # The games on the engine as specified can be won

The forgers of `Witness/Engine/Runs/Won` and `Witness/Engine/First/Won` have no bound on their work, and they win beside any host. So they win in both real worlds. -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Frame.Supply Honest
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Specified (Dealing)

section Wins
variable {Q Q' σ γ : Type} {A : Q → Type} {A' : Q' → Type} {x : Prog Q A Prop}
/-- The program returns a true result with a chance of 0.6 or more, in each environment. -/
def Wins (x : Prog Q A Prop) : Prop := ∀ E : Env Q A, 0.6 ≤ E.Pr x
theorem Wins.serve (w : Wins x) (k : (c : Q) → σ → Prog Q' A' (A c × σ)) (s : σ) : Wins (Prod.fst <$> x.serve k s) := fun E => by
  rw [Env.Pr, Env.law_serve]; exact w _
theorem Wins.via (w : Wins x) (g : (c : Q) → Prog Q' A' (A c)) : Wins (x.via g) := by
  have := w.serve (fun c (s : Unit) => (·, s) <$> g c) ()
  rwa [serve_still, Functor.map_map, id_map'] at this
theorem Wins.draw (l : PMF γ) {f : γ → Prog Q A Prop} (w : ∀ a, Wins (f a)) : Wins (sample l >>= f) := fun E => by
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 ?_
  rw [Env.law_sample_seq, ← mean_ind_eq, mean_bind, ← mean_const l (.ofReal 0.6)]
  exact mean_mono _ fun a _ => (mean_ind_eq ..).symm ▸ (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).2 (w a E)
end Wins

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') (ν : Vec 5 Short → PMF Pair) (N : Counts)
theorem Wins.above {B : Type} {RB : B → Type} {G : Prog (K.Port B) (Port.Ans RB) Prop} (w : Wins G) :
    Wins (Specified.above K.serves X.profile K.intake K.form.fn (K.joint G)) := (((w.serve _ _).serve _ _).serve _ _).serve _ _
theorem Wins.onKem {W : K.setup.Wiring} {D : Hedging W} {G} (w : Wins G) : 0.6 ≤ K.onKem X D G := Wins.draw _ (fun _ => ((w.above K X).via _).serve _ _) _
theorem Wins.onDeal {D : Dealing K.setup} {G} (w : Wins G) : 0.6 ≤ K.onDeal X D G := (w.above K X).serve _ _ _
theorem shown_wins {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) : Wins (playShown ν N E fun _ => keyThief F β B) := fun W => by
  refine (keyThief_wins N E W).trans_eq ?_
  rw [Honest.shown_same ν (p.noise · 0), Swap.pr_same _ (Swap.shown_same N _ _), Swap.pr_same _ (Swap.play_same N _)]
  refine Swap.pr_same _ (Swap.same_aside _ (Swap.same_aside _ fun σ g s => ?_))
  simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Function.comp_def, PMF.bind_const]

/-- **Control: the games of both kinds can be won,** on a KEM and on keys from a dealer, for each frame, supply, corrupt set, rules, sampler and counts. -/
theorem specified_won (panel : p.Crew → Finset p.Party) :
    (∀ (W : K.setup.Wiring) (D : Hedging W), 0.6 ≤ K.onKem X D (playShown ν N (K.ports _ _) fun _ => keyThief F _ _) ∧
      0.6 ≤ K.onKem X D (First.play panel N ν (First.Supplied.ports K _ _) opened fun _ => First.Won.thief F _ _)) ∧
    ∀ D : Dealing K.setup, 0.6 ≤ K.onDeal X D (playShown ν N (K.ports _ _) fun _ => keyThief F _ _) ∧
      0.6 ≤ K.onDeal X D (First.play panel N ν (First.Supplied.ports K _ _) opened fun _ => First.Won.thief F _ _) :=
  ⟨fun _ _ => ⟨Wins.onKem K X (shown_wins ν N _), Wins.onKem K X (First.Won.thief_wins panel N ν _ _)⟩,
    fun _ => ⟨Wins.onDeal K X (shown_wins ν N _), Wins.onDeal K X (First.Won.thief_wins panel N ν _ _)⟩⟩

end MoulinCores.Run.Bytewise
