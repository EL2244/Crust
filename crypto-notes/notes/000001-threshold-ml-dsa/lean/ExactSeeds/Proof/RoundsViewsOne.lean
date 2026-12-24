import ExactSeeds.Statement.RoundsViews
import ExactSeeds.Proof.BatchRounds
/-! # The simulation of batches in rounds, on the views under one key -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {pk : Online.Key} {s : Pair}
  {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)}

/-- The state of the simulation before any step. -/
def Late.first (Δ : Dealing G) : Late Δ :=
  ⟨(firstSim Γ Δ).1, fun _ => none, State.start (Held.empty _), fun _ => none, fun _ => none⟩
theorem inv_first (A : Mat) : Inv A (Late.first Δ) := ⟨rfl, nofun, nofun, nofun⟩
theorem small_of_suits (h : Suits Γ G) : G.f ≤ 255 := by
  have := h.1.online; have := h.1.small; have := h.2.2.2; omega
/-- The simulator and the parties below it, as one host. -/
theorem serve_served {α : Type} (B : Player W Γ Δ α) (d : Desk Δ) (os) (st : State Γ.N (Held Δ.rule)) :
    (B.serve (steps pk.1.2 (simulator W Γ Δ)) (d, os)).serve (parties W Γ Δ C cap pk s) st =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> B.serve (steps pk.1.2 (served W Γ Δ C cap pk s)) (d, os, st) := by
  induction B using Prog.induction_do generalizing d os st with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, steps_serve, bind_map_left, ih]
    rfl
/-- Whole runs agree on each test that reads the result, the record of batches, the parties with their wires, and the world. -/
theorem views_agree (hG : G.Sound) (small : G.f ≤ 255) {α : Type} (B : Player W Γ Δ α) (e : E)
    (φ : α → Desk Δ → State Γ.N (Held Δ.rule) → E → ℝ≥0∞) :
    (mean (lawWith g (B.serve (steps pk.1.2 (circuits W Γ Δ C cap pk s)) (firstReal Γ Δ)) e)
      fun r => φ r.1.1 r.1.2.1 (wires Γ Δ r.1.2.2) r.2) =
    mean (lawWith g (B.serve (steps pk.1.2 (served W Γ Δ C cap pk s)) ((firstSim Γ Δ).1, fun _ => none, State.start (Held.empty _))) e)
      fun r => φ r.1.1 r.1.2.1 r.1.2.2.2 r.2 := by
  have key := mean_kernel (under g (steps pk.1.2 (circuits W Γ Δ C cap pk s))) (under g (steps pk.1.2 (served W Γ Δ C cap pk s)))
    (fun u : Late Δ × E => u.1.hid.map fun v => ((u.1.d, u.1.store v), u.2)) (fun u => ((u.1.d, u.1.os, u.1.st), u.2))
    (fun u => Inv pk.1.2 u.1) (fun x F F' hF u hu => by
      simp only [under, mean_map] at hF ⊢
      exact tied_steps hG small hu x _ _ (fun a t e h => hF a (t, e) h) u.2)
    (fun r => φ r.1 r.2.1.1 (wires Γ Δ r.2.1.2) r.2.2) (fun r => φ r.1 r.2.1.1 r.2.1.2.2 r.2.2)
    (fun a u _ => by rw [mean_map]; exact mean_const _ (φ a u.1.d u.1.st u.2)) B (Late.first Δ, e) (inv_first _)
  rw [mean_map] at key
  rw [mean_lawWith_serve, mean_lawWith_serve]
  exact Eq.trans (Eq.symm (mean_pure' (Late.first Δ).γ _)) key
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem views : Views := fun W Γ G Δ C cap pk s α B h E g e => ext_mean fun φ => by
  rw [inRounds, overIdeal, ← h.2.2.1, mean_lawWith_map, mean_lawWith_map]
  erw [serve_served, mean_lawWith_map]
  exact views_agree h.2.1 (small_of_suits h) B e fun a d st e => φ ((a, d, st), e)
end ExactSeeds.Proof
