import Graupel.Adaptive.Keygen.Proof.Step
import Graupel.Keygen.Whole.Proof.Front
/-! # The game with one party: all draws may be made before the run -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Held Names Drawn Draw Point Others handed)
open Graupel.Keygen.Whole.Early (known serve_early serve_abs_on maps_on whole_eq mean_unif_add)
open _root_.Graupel.Adaptive.Keygen.One
open scoped ENNReal
namespace Early
theorem maps_eq {α β γ : Type} {p : Code α} {f : α → β} {g : β → γ} {k : α → γ} (e : ∀ a, k a = g (f a)) : k <$> p = g <$> f <$> p :=
  (congrArg (· <$> p) (funext e)).trans (Functor.map_map ..).symm
variable (T N : ℕ) (h : Party) {E : Evaluator} (F : Primitives E) (c : Count) (w : Held) (K : Party × Party → Key)
/-- The state of the game, with the shares in it once they are named. -/
def shown (u : Stage T N F) : Bool × (solo T N h F c).S :=
  (u.1.isSome, K, { u.2.1 with held := u.1.elim 0 fun σ => handed N (others N h) σ w h }, u.2.2)
/-- Party h does not move before the shares are named. -/
def Waits (u : Stage T N F) : Prop := u.1 = none → u.2.1.round = 21
theorem answer_held (x : Solo.Call T N F) (s : Solo) (u) : Leaves (fun r => r.2.1.held = s.held) (Solo.answer T N h F K x (s, u)) := by
  rcases x with x | z | x | i | i | d
  · simp only [Solo.answer]
    split_ifs
    exacts [leaves_map _ fun _ => rfl, rfl]
  · exact fun _ => rfl
  · refine leaves_bind (P := fun y : _ × Solo => y.2.held = s.held) ?_ fun _ e => e
    by_cases l : s.round = 31
    · rw [step_last l]; rfl
    rcases e : s.view.take s.round x with _ | p
    · rw [step_none e]; rfl
    · rw [step_some l e]
      refine leaves_map _ fun v => ?_
      unfold One.after
      split_ifs
      exacts [note_held .., rfl]
  · rfl
  · rfl
  · obtain ⟨g, l⟩ := u
    simp only [Solo.answer]
    split_ifs <;> rfl
theorem take_waits {s : Solo} (e : s.round = 21) (x) : s.view.take s.round x = none := by rw [e]; cases x <;> rfl
/-- Before the shares are named no answer reads them or moves the state of h. -/
theorem answer_waits (x : Solo.Call T N F) {s : Solo} (e : s.round = 21) (u) (y : Held) : Solo.answer T N h F K x ({ s with held := y }, u) =
    (fun r => (r.1, { s with held := y }, r.2.2)) <$> Solo.answer T N h F K x (s, u) := by
  rcases x with x | z | x | i | i | d
  · have o : Solo.Open T N h F { s with held := y } x ↔ s.Open T N h F x := by cases x <;> rfl
    simp only [Solo.answer, o]
    split_ifs
    exacts [maps_eq fun _ => rfl, rfl]
  · rfl
  · simp only [Solo.answer]
    rw [step_none (take_waits e x), step_none (s := { s with held := y }) (take_waits e x)]; rfl
  · rfl
  · rfl
  · obtain ⟨g, l⟩ := u
    have no (y : Held) : ¬ Solo.Ready N h { s with held := y } := fun r => absurd (e.symm.trans r.2.1) (by decide)
    simp only [Solo.answer]
    rw [if_neg (no y), if_neg (no s.held)]; rfl
theorem fixed_waits (x u) (hu : Waits T N F u) : Leaves (fun r => Waits T N F r.2) (fixed T N h F w K x u) := by
  obtain ⟨n, s, u⟩ := u
  rcases n with _ | σ
  · rcases x with x | σ
    · show Leaves _ (_ <$> Solo.answer T N h F K x ({ s with held := _ }, u))
      rw [answer_waits T N h F K x (hu rfl), Functor.map_map]
      exact leaves_map _ fun _ _ => hu rfl
    · exact nofun
  · rcases x with x | σ
    · exact leaves_map _ fun _ => nofun
    · exact nofun
theorem fixed_shown (x u) (hu : Waits T N F u) : (fun r => (r.1, shown T N h F c w K r.2)) <$> fixed T N h F w K x u =
    known N (others N h) (solo T N h F c) w x (shown T N h F c w K u) := by
  obtain ⟨n, s, u⟩ := u
  rcases x with x | σ
  · rcases n with _ | σ
    · show _ <$> _ <$> Solo.answer T N h F K x ({ s with held := _ }, u) = _ <$> _ <$> Solo.answer T N h F K x ({ s with held := _ }, u)
      rw [answer_waits T N h F K x (hu rfl) u (handed ..), answer_waits T N h F K x (hu rfl) u (Option.elim ..)]
      simp only [Functor.map_map]
      refine Eq.trans ?_ (maps_eq fun _ => rfl)
      exact maps_eq fun _ => rfl
    · refine maps_on (answer_held T N h F K x (s.holding N h (some σ) w) u) ?_
      rintro ⟨a, ⟨_, _, _, _, _, _, _⟩, u⟩ e
      cases e
      rfl
  · rcases n with _ | σ <;> rfl

variable (B : (solo T N h F c).Adversary)
/-- The chance of a win for the sum w of all shares, the keys K and the first state s. -/
def wins (s : Solo) : ℝ≥0∞ := mean (lawWith (ro dist) (program T N h F c B w K s) fun _ => none) fun r => ind r.1.1
theorem chance_eq : .ofReal ((solo T N h F c).chance N (others N h) B) = mean Draw.law fun f => mean (unif _) fun x =>
    mean (unif _) fun K => mean Drawn.law fun d => wins T N h F c d.whole K B (.start f x 0) := by
  rw [Keygen.Whole.Host.chance, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ?_
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i f x K
  refine (mean_lawWith_seq _ _ ((B ()).serve ((solo T N h F c).ideal N (others N h)) (false, K, .start f x 0, first T N F, [])) _ _).trans ?_
  refine (serve_early N (others N h) (solo T N h F c) _ _ _ _ _).trans (congrArg _ (funext fun d => ?_))
  have := serve_abs_on (shown T N h F c d.whole K) (fixed_shown T N h F c d.whole K) (fixed_waits T N h F d.whole K) (B ())
    (none, .start f x 0, first T N F, []) fun _ => rfl
  refine (congrArg (fun p => mean (lawWith _ p _) _) this.symm).trans ((mean_lawWith_map ..).trans ?_)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (mean_lawWith_seq ..).symm
  exact (mean_lawWith_map _ (fun r : (Prop × Solo) × _ => ind r.1.1) (fun a => (a, _)) ((solo T N h F c).last r.1.1 (K, r.1.2.2)) r.2).symm
theorem mean_at {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ≥0∞) : mean (unif β) g = mean (unif (Party → β)) fun x => g (x h) := by
  rw [unif_pi, mean_each_update _ h]
  simp only [update_self, mean_const]
end Early
open Early
theorem front : Front := fun T N h E F c B _ => by
  have run (κ f ω R) : mean (outcome T N h F c B (fun _ => none) (Keygen.Whole.real κ f) ω R 0) (fun r => ind r.1) =
      wins T N h F c ((Keygen.Whole.real κ f).whole ω R) R.keys B (.start f (R.streams h) 0) := mean_map ..
  show _ = overall ..
  rw [Early.chance_eq, overall]
  simp only [run, whole_eq, Drawn.law, Others.law, mean_bind', mean_pure', mean_const]
  refine Eq.trans (congrArg _ (funext fun f => ?_)) (mean_comm ..)
  refine (mean_at h _).trans ?_
  simp only [mean_comm _ Keygen.Whole.Made.law]
  refine congrArg _ (funext fun κ => ?_)
  simp only [mean_comm _ (unif (Fin 4 → Keygen.Whole.Coin))]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun x => congrArg _ (funext fun K => mean_unif_add ..)))
end Graupel.Adaptive.Keygen
