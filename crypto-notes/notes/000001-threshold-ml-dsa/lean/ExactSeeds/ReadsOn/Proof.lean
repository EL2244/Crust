import ExactSeeds.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace ExactSeeds.Joined.ReadsOn
open Classical Common Suite
open _root_.ReadsOn (passes accepts_pure passes_whole passes_fixed pr_imp pr_never)
open SeedEngine.Setup.Setting

theorem wired_eq {P : SeedEngine.Setup.Setting} {W : P.Wiring} {α : Type} (p : Network W α) :
    ∃ u : Prog Empty (fun _ => Unit) α, ∀ k : α → Prop, wired (k <$> p) = Env.closed.Pr (k <$> u) := by
  let u : Prog Empty (fun _ => Unit) α := do
    let keys ← sample (GyreHelped.Links.eachOf fun _ : P.H => W.κ.keygen)
    (aside (fun _ => unif P.K) ((·.1.1) <$> (p.serve (layer (onBytes fun j => (keys j).1)) fun _ => none).serve underBytes fun _ => .unused)).via fun
      | .link x => sample (W.κ.encaps (keys x.host).1)
      | .open j c => pure (W.κ.decaps (keys j).2 c)
  refine ⟨u, fun k => ?_⟩
  simp only [wired, client, aside, u, _root_.map_bind, serve_map, via_map, Functor.map_map]
  rfl
theorem wired_or {P : SeedEngine.Setup.Setting} {W : P.Wiring} {α : Type} (p : Network W α) {f g h : α → Prop} (i : ∀ a, f a → g a ∨ h a) :
    wired (f <$> p) ≤ wired (g <$> p) + wired (h <$> p) := by
  obtain ⟨u, e⟩ := wired_eq p
  rw [e, e, e]
  exact Env.pr_le_add_of_imp _ u fun a _ => i a
theorem step : Step := fun Γ G S Y P T F W C cap strong B => by
  have up {α : Type} (k : α → Prop) (p : Joint Y.keying P (Wire W) Wire.Ans α) : above T S.X F (k <$> p) = k <$> above T S.X F p := by
    simp [above, aside]
  have e (H) : winsAt Y T F W H H C cap strong B = wholeGame Y T F W H C cap strong B := by
    have y (a : Prop) : (pure a : Prog Empty (fun _ => Unit) Prop) = pure True ↔ a :=
      ⟨fun h => of_eq_true (Prog.ret.inj h), fun h => by rw [eq_true h]⟩
    have z (k m s) : accepts (LowerBounds.Exact.fixedHash H) 55 k m s = pure (passes H 55 k m s) := rfl
    simp only [winsAt, wholeGame, run, Suite.whole, Suite.Wins, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, accepts_pure, z, y, and_left_comm]
  refine ⟨e, fun X => e X.out ▸ ?_⟩
  have w (H') : winsAt Y T F W X.out H' C cap strong B =
    wired (above T S.X F ((fun o => passes H' 55 o.1.1 o.1.2.1 o.1.2.2 ∧ o.2) <$> run Y W X.out C cap strong B)) := rfl
  rw [w, w, finds, ends, up, up, up]
  exact wired_or _ fun a h => (passes_whole h.1).imp_left (⟨·, h.2⟩)
theorem lead_of (l : WholeUnforgeable) : Lead := fun X expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n a b c d e f g i j o =>
  let y := l X.out expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n a b c d e f g i j o
  let s (strong) := (step Γ G S Y P T F W C Q strong B).2 X
  ⟨(s false).trans (add_le_add y.1 le_rfl), (s true).trans (add_le_add y.2.1 le_rfl)⟩
theorem pins : Pins := fun Γ G S Y P T F W X C cap strong B => by
  have up {α : Type} (k : α → Prop) (p : Joint Y.keying P (Wire W) Wire.Ans α) : above T S.X F (k <$> p) = k <$> above T S.X F p := by
    simp [above, aside]
  have w (H') : winsAt Y T F W X.out H' C cap strong B =
    wired (above T S.X F ((fun o => passes H' 55 o.1.1 o.1.2.1 o.1.2.2 ∧ o.2) <$> run Y W X.out C cap strong B)) := rfl
  obtain ⟨u, e⟩ := wired_eq (above T S.X F (run Y W X.out C cap strong B))
  refine ⟨fun H' => ?_, fun h => ?_⟩
  · rw [w, ends, up, up, e, e]
    exact pr_imp _ u fun _ h => passes_fixed h.1
  · rw [finds, ends, up, e]
    exact pr_never _ u fun _ => h _
end ExactSeeds.Joined.ReadsOn
