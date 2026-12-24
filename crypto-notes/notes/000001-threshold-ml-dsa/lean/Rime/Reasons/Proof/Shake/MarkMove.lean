import Rime.Proof.Shake.MarkRel
import Rime.Reasons.Statement.Shake.Reductions
open Rime.Model Rime.Reasons Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Shake.Mk
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
open Shared.Games.Roster.Core.Sim (lawWith_bind lawWith_map lawWith_call lawWith_via)
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (x : Tests) (C : Whole.Coding (signer ρ (marked W₀ lab σ)))
  (G : (z : Hash) → Ans C.L z) (S : Coded C.L VK σ)
namespace Shown
def mid : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Model.State ρ (marked W₀ lab σ) →
    Code C.L (Shown.Mid ρ (marked W₀ lab σ) σ C.L c × Model.State ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr y), s => (_root_.Rime.Reasons.answer (secrets _) x y s).via (text C)
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else
      text C (.h (.identity (s.seed j))) >>= fun xi => S.sign xi y.1 y.2 rnd
def lw (p : Shown.Under ρ (marked W₀ lab σ) σ C.L α) (t : Model.State ρ (marked W₀ lab σ)) :=
  lawWith (Sim.bare fun c t => fixed G (mid x C S c t)) p t
theorem lw_pure (a : α) (t) : lw x C G S (pure a) t = .pure (a, t) := rfl
theorem lw_bind (p : Shown.Under ρ (marked W₀ lab σ) σ C.L α) (f : α → Shown.Under ρ (marked W₀ lab σ) σ C.L β) (t) :
    lw x C G S (p >>= f) t = (lw x C G S p t).bind fun r => lw x C G S (f r.1) r.2 := Roster.Core.Sim.lawWith_bind ..
theorem lw_map (p : Shown.Under ρ (marked W₀ lab σ) σ C.L α) (f : α → β) (t) :
    lw x C G S (f <$> p) t = (lw x C G S p t).map fun r => (f r.1, r.2) := Roster.Core.Sim.lawWith_map ..
theorem lw_hashed {p : Code C.L α} (h : NoDraw p) (t) : lw x C G S (Shown.hashed p) t = .pure (ev G p, t) := by
  refine (lawWith_via (Sim.bare fun c t => fixed G (mid x C S c t)) (a := fun z => .ask (.inl (.inl (.inl z))) .ret) (g := G)
    (t := t) (fun z => PMF.pure_bind (G z, t) _) p).trans ?_
  rw [fixed_of_noDraw G h]; exact PMF.pure_map ..
theorem lw_moved (y t) : lw (α := no_index (Told ShownValues y)) x C G S (Shown.moved y) t = fixed (tab C G) (_root_.Rime.Reasons.answer (secrets _) x y t) :=
  (PMF.bind_pure _).trans (fixed_text C G _)
end Shown
variable {S} (h : S.Each Drawless)
include h
namespace Shown
theorem lw_wanted {j} (hj : j ∉ W₀.C) (mr t) : lw x C G S (Shown.wanted j mr) t =
    .pure (sg (W := marked W₀ lab σ) C G S (t.seed j) mr.1.1.1 mr.1.1.2 mr.1.2, t) := by
  refine (PMF.bind_pure _).trans ?_
  change fixed G ((·, t) <$> if j ∈ W₀.C then pure none else
      text C (.h (.identity (t.seed j))) >>= fun xi => S.sign xi mr.1.1.1 mr.1.1.2 mr.1.2) = _
  rw [if_neg hj, fixed_of_noDraw G (noDraw_map _ (noDraw_bind (noDraw_text C _) fun _ => noDraw_of (h.2.1 ..))), ev_map, ev_bind]
  rfl
theorem lw_settle {j} (hj : j ∉ W₀.C) (r o t) : lw x C G S (Shown.settle C j r o) t = .pure (settled C G S (t.seed j) r o, t) := by
  rcases o with _ | (_ | ⟨_, _⟩ | _ | _ | ⟨_, _, _, _⟩) <;> first
    | rfl
    | exact (lw_map ..).trans (by rw [lw_wanted x C G h hj, PMF.pure_map]; rfl)
end Shown
end Rime.Shake.Mk
