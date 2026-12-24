import Rime.Mldsa87.Proof.Adaptive.GuessBase
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

abbrev Store.init : Store ρ W := ⟨fun _ => false, fun _ => none, fun _ => none⟩
structure Rel (s : State ρ W) (u : Kept ρ W × Model.State ρ W) : Prop where
  gone : u.1.gone = s.2.bad
  past : ∀ j ∈ W.C, u.1.past j = s.2.past j
  seedIn : ∀ j ∈ W.C, u.1.seed j = s.1.seed j
  seedOut : ∀ j ∉ W.C, u.2.seed j = s.1.seed j
  vk : u.1.vk = s.1.vk
  vkOut : ∀ j ∉ W.C, u.2.vk j = s.1.vk j
  params : u.1.params = s.1.description
  paramsOut : u.2.description = s.1.description
  runs : u.1.runs = s.1.runs.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none)
  runsOut : u.2.runs = s.1.runs.filter (·.1 ∉ W.C)
  procs : u.1.procs = s.1.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none)
  procsOut : u.2.processes = s.1.processes.filter (·.2.i ∉ W.C)
  keptIn : ∀ m, (∀ v ∈ s.1.processes[m]?, v.2.i ∈ W.C) → u.1.kept m = s.1.kept m
  keptOut : ∀ m v, s.1.processes[m]? = some v → v.2.i ∉ W.C → u.2.kept (there u.1.procs m) = s.1.kept m
  fresh : ∀ m, s.1.processes.length ≤ m → s.1.kept m = Store.init
  freshOut : ∀ m, u.2.processes.length ≤ m → u.2.kept m = Store.init
  log : u.2.log = s.1.log.filter (·.2.1 ∉ W.C)
def Out (s : State ρ W) : Prop := ¬ s.2.bad ⊆ W.C

section
variable {Z : Type} {V : Z → Type} {β γ δ : Type}
theorem avg_same (g : (z : Z) → V z) (p : Prog Z V β) (f : β → γ) (f' : β → δ) (F : γ → ℝ≥0∞) (F' : δ → ℝ≥0∞)
    (h : ∀ b ∈ (fixed g p).support, F (f b) ≤ F' (f' b)) : avg (fixed g (f <$> p)) F ≤ avg (fixed g (f' <$> p)) F' := by
  rw [fixed_map, fixed_map, avg_map, avg_map]
  exact avg_le_avg h
theorem fst_drawn (p : Prog Z V β) : Prod.fst <$> drawn p = p := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    exact congrArg (Prog.draw q) (funext fun b => (map_map' Prod.fst (fun r => (r.1, coin b :: r.2)) (drawn (k b))).trans (ih b))
  | ask z k ih => exact congrArg _ (funext ih)
theorem map_drawn (f : β → γ) (p : Prog Z V β) : f <$> p = (fun r => f r.1) <$> drawn p := by
  conv_lhs => rw [← fst_drawn p]
  exact map_map' ..
end
variable {Φ : Face (signer ρ W)} (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)
theorem serve_shown {γ : Type} (q : Prog Φ.O Φ.Rep γ) (t : Model.State ρ W) :
    (q.via fun o => call (Sum.inl o)).serve (Model.host x Φ) t = (fun b => (b, t)) <$> q.via Φ.shown := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask o k ih =>
    show ((Model.host x Φ (Sum.inl o) t).bind fun r => ((k r.1).via fun o => call (Sum.inl o)).serve (Model.host x Φ) r.2) =
      (fun b => (b, t)) <$> ((Φ.shown o).bind fun r => (k r).via Φ.shown)
    show ((fun r => (r, t)) <$> Φ.shown o) >>= (fun r => ((k r.1).via fun o => call (Sum.inl o)).serve (Model.host x Φ) r.2) =
      (fun b => (b, t)) <$> (Φ.shown o >>= fun r => (k r).via Φ.shown)
    rw [map_bind', bind_map']
    exact congrArg _ (funext fun r => ih r)
variable {tr}
theorem serve_here (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) {γ : Type} (p : X (signer ρ W) γ) (t : Model.State ρ W) :
    (here tr p).serve (Model.host x Φ) t = (fun b => (b, t)) <$> p.via Φ.text := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show (((tr z).via fun o => call (Sum.inl o)) >>= fun r => here tr (k r)).serve (Model.host x Φ) t =
      (fun b => (b, t)) <$> (Φ.text z >>= fun r => (k r).via Φ.text)
    rw [serve_bind, serve_shown, map_bind', bind_map', ← htr z]
    exact congrArg _ (funext fun r => ih r)
theorem serve_below (y : Move ρ W) (t : Model.State ρ W) :
    (below (Φ := Φ) y).serve (Model.host x Φ) t = (Model.answer x y t).via Φ.text := by
  show (Model.host x Φ (Sum.inr y) t).bind (fun r => Prog.ret (r.1, r.2)) = _
  show (Model.answer x y t).via Φ.text >>= (fun r => pure (r.1, r.2)) = _
  simp
end Rime.Mldsa87.MaskedForm.Model.Adaptive
