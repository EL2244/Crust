import Rime.Proof.Adaptive.GuessBase
import Rime.Proof.Game.SimBase
import Rime.Reasons.Proof.Explain.Cost
import Rime.Reasons.Proof.Explain.Track
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

theorem on_eq {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (φ : σ → τ) (Inv : σ → Prop)
    (first : ∀ g, fixed g f' = (fixed g f).map (fun y => (y.1, φ y.2)) ∧ ∀ y ∈ (fixed g f).support, Inv y.2)
    (step : ∀ g x s, Inv s → fixed g (h' x (φ s)) = (fixed g (h x s)).map (fun y => (y.1, φ y.2)) ∧
      ∀ y ∈ (fixed g (h x s)).support, Inv y.2)
    (last : ∀ a s, l' a (φ s) = l a s) (A : I → Prog Q R α) : (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by
  refine le_antisymm (on_le ν (fun _ s t => t = φ s ∧ Inv s) (fun g F F' e => ?_) (fun g x s t F F' r e => ?_) (fun g a s t r => ?_) A)
    (on_le ν (fun _ t s => t = φ s ∧ Inv s) (fun g F F' e => ?_) (fun g x t s F F' r e => ?_) (fun g a t s r => ?_) A)
  · rw [(first g).1, avg_map]; exact avg_le_avg fun y m => e _ _ _ ⟨rfl, (first g).2 y m⟩
  · obtain ⟨rfl, i⟩ := r
    rw [(step g x s i).1, avg_map]; exact avg_le_avg fun y m => e _ _ _ ⟨rfl, (step g x s i).2 y m⟩
  · rw [r.1, last]
  · rw [(first g).1, avg_map]; exact avg_le_avg fun y m => e _ _ _ ⟨rfl, (first g).2 y m⟩
  · obtain ⟨rfl, i⟩ := r
    rw [(step g x s i).1, avg_map]; exact avg_le_avg fun y m => e _ _ _ ⟨rfl, (step g x s i).2 y m⟩
  · rw [r.1, last]
theorem bind_congr {α β : Type} {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [h a m]
  · rw [(PMF.apply_eq_zero_iff p a).2 m, zero_mul, zero_mul]

variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {read : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {D γ : Type}
  (τ : Tell ρ W D) (x : Tests)
theorem serve_shown (q : Prog Φ.O Φ.Rep γ) (t : Model.State ρ W) :
    (q.via fun o => call (Sum.inl o)).serve (host τ x Φ) t = (·, t) <$> q.via Φ.shown := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask o k ih =>
    show ((·, t) <$> Φ.shown o) >>= (fun r => ((k r.1).via fun o => call (Sum.inl o)).serve (host τ x Φ) r.2) =
      (·, t) <$> (Φ.shown o >>= fun r => (k r).via Φ.shown)
    rw [map_bind', bind_map']
    exact congrArg _ (funext fun r => ih r)
theorem serve_here (p : X (signer ρ W) γ) (t : Model.State ρ W) :
    (here read p).serve (host τ x Φ) t = (·, t) <$> p.via fun z => (read z).via Φ.shown := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show (((read z).via fun o => call (Sum.inl o)) >>= fun r => here read (k r)).serve (host τ x Φ) t =
      (·, t) <$> ((read z).via Φ.shown >>= fun r => (k r).via fun z => (read z).via Φ.shown)
    rw [serve_bind, serve_shown, map_bind', bind_map']
    exact congrArg _ (funext fun r => ih r)
theorem joint_move (y : Move ρ W) (e s : Model.State ρ W) : twice (explains read) (host (secrets W) x Φ) (.inr y) (e, s) =
    (answer (secrets W) x y s).via Φ.text >>= fun r =>
      (if refuses y r.1.1 then (whyFrom r.1.2 y e).run.via fun z => (read z).via Φ.shown else pure none) >>= fun w =>
        (fun s' => ((r.1.1, w), s'.getD e, r.2)) <$> (track y r.1.1 e).run.via fun z => (read z).via Φ.shown := by
  show _ <$> ((answer (secrets W) x y s).via Φ.text >>= fun r => Prog.serve _ _ r.2) = _
  rw [bind_map']
  refine congrArg _ (funext fun r => ?_)
  show _ <$> Prog.serve (host (secrets W) x Φ) ((if refuses y r.1.1 then here read (whyFrom r.1.2 y e).run else pure none) >>= fun w =>
    (fun s' => ((r.1.1, w), s'.getD e)) <$> here read (track y r.1.1 e).run) r.2 = _
  rw [serve_bind, bind_map']
  split
  · simp only [serve_here, Adaptive.serve_map, map_bind', map_map']
  · show _ <$> Prog.serve _ _ r.2 = _
    rw [Adaptive.serve_map, serve_here, map_map', map_map']; rfl
theorem follows_at (few : ρ.n ≤ 5) (st : Φ.Steady) (same : ∀ z, Plain z → (read z).via Φ.shown = Φ.text z) {α : Type}
    (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Player Φ (Option Why) α) :
    (Game.on Φ.ν (setup.via Φ.text) (host (reasons W) x Φ) last).chance A =
      (Game.on Φ.ν (setup.via Φ.text) (host (secrets W) x Φ) last).chance (explain read A) := by
  have := st.1
  have joint : (Game.on Φ.ν (setup.via Φ.text) (host (secrets W) x Φ) last).chance (explain read A) =
      (Game.on Φ.ν ((fun y => (y.1, opened y.1, y.2)) <$> setup.via Φ.text) (twice (explains read) (host (secrets W) x Φ))
        fun a u => last a u.2).chance A := by
    rw [chance_on, chance_on]
    congr 2
    unfold play explain
    simp only [map_bind', map_map', Adaptive.serve_map, serve_serve]
  rw [joint]
  refine on_eq Φ.ν (fun s => (blank s, s)) Inv (fun G => ?_) (fun G y s inv => ?_) (fun _ _ => by rfl) A
  all_goals choose g hg using fun z => Sim.Drawless.pure G (st.2.2 z)
  · rw [fixed_map, Sim.fixed_via hg]
    exact ⟨bind_congr fun y m => by simp only [comp_apply, (opens y m).2], fun y m => (opens y m).1⟩
  rcases y with o | y
  · refine ⟨?_, fun r m => ?_⟩
    · show fixed G (_ <$> (((·, s) <$> Φ.shown o) >>= _)) = (fixed G ((·, s) <$> Φ.shown o)).map _
      rw [← fixed_map, map_bind', bind_map', map_map']; rfl
    · rw [show host (reasons W) x Φ (.inl o) s = (·, s) <$> Φ.shown o from rfl, fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, -, rfl⟩ := m; exact inv
  have at' {β : Type} {p : Y (signer ρ W) β} (o : Only p) (n : Live.Sure p) :
      fixed G (p.run.via fun z => (read z).via Φ.shown) = .pure (Live.val g p) := by
    rw [via_only same o, Sim.fixed_via hg, Live.fixed_of_noDraw g n]; rfl
  have told : fixed G (host (reasons W) x Φ (.inr y) s) = _ :=
    (Sim.fixed_via hg _).trans (fixed_told g (reasons W) still_reasons x y s)
  refine ⟨?_, fun r m => ?_⟩
  · rw [told, joint_move, fixed_bind, Sim.fixed_via hg, fixed_told g (secrets W) still_secrets, PMF.bind_map, PMF.map_comp, PMF.map]
    refine bind_congr fun r m => ?_
    obtain ⟨-, next, only⟩ := tracks (g := g) few x y inv r m
    simp only [comp_apply, fixed_bind, fixed_map, at' only (sure_track ..), PMF.pure_map, next]
    split
    · rw [at' (only_whyFrom few _ y (s := blank s) inv.label) (sure_whyFrom ..), PMF.pure_bind, why_from g y inv]; rfl
    · exact PMF.pure_bind ..
  · rw [told, PMF.mem_support_map_iff] at m
    obtain ⟨r, m, rfl⟩ := m
    exact (tracks few x y inv r m).1
theorem follows : Follows := fun ρ hρ _ => (reads_same hρ).imp fun _ _ _ h x _ =>
  follows_at x ((allowed_sizes ρ hρ).1.2.2) h.1 h.2
end Rime.Reasons
