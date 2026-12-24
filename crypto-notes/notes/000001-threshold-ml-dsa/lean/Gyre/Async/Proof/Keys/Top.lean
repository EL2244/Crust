import Gyre.Async.Proof.Keys.Count
import Gyre.Async.Proof.Keys.Level
import Gyre.Async.Proof.Signing.HideBase
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Hide Classical
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
def Engine : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a : ℕ) (test : Test), p.Ok → Bounded 𝒜 q a →
  (test = forged ∨ ∃ D : Forgery → Bool, test = fun _ _ f => pure (D f)) → ∀ᶠ S in Filter.atTop,
    Coin.Pr (p.real H Ex S 𝒜 test) ≤
           PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B) +
             (p.luck q a + q / 2 ^ 256)
variable {L} (p : Setup L) (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat) (S : Inputs L) (𝒜 : Adv L) {q a : ℕ}
theorem free (c : Ask → Bool) {cm cc co : ℕ} (hr : Rates c cm 0 0 cc co) (u) :
    (p.sim H S 𝒜 u).Calls c (cm * p.N + cc * p.NC + co * p.NG) := by
  simpa using sim_calls p H S 𝒜 hr (fun _ => false) 0 (by simp) (by simp) (n := 0) (fun u => calls_none _ (fun _ => rfl) _ _) u
theorem routed_counts (hb : Bounded 𝒜 q a) (i rho A t ws) :
    (routed Ex (p.sim H S 𝒜) i rho A t ws).Calls (· matches .hash _) (q + 8 * p.N + 3584 * a) ∧
      (routed Ex (p.sim H S 𝒜) i rho A t ws).Calls (· matches .message ..) p.N ∧
      (routed Ex (p.sim H S 𝒜) i rho A t ws).Calls (· matches .step _) (1792 * a + 3 * p.N) := by
  have h := routed_calls Ex (p.sim H S 𝒜) q p.N (1792 * a + 3 * p.N) i
    (fun u => Calls.mono (sim_calls (cm := 0) (cs := 0) (ch := 1) (cc := 0) (co := 0) p H S 𝒜 (by constructor <;> simp)
      (fun x => !(x matches .old (.act _))) 1 (by simp) (by simp) (fun u => (hb u).1) u) (by simp))
    (fun u => Calls.mono (free (cm := 1) (cc := 0) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp))
    (fun u => Calls.mono (sim_calls (cm := 0) (cs := 1) (ch := 0) (cc := 0) (co := 0) p H S 𝒜 (by constructor <;> simp)
      (· matches .old (.act _)) 1792 (by simp) (by simp) (fun u => (hb u).2) u) (by simp)) rho A t ws
  exact ⟨Calls.mono h.1 (by omega), h.2⟩
attribute [local irreducible] Setup.sim routed world
theorem counts_holds : Counts L := fun p H Ex 𝒜 _ _ i S rho A t ws hb => routed_counts p H Ex S 𝒜 hb i rho A t ws
theorem to_uniform {test : Test} (h : Coin.Pr (p.real H Ex S 𝒜 test) ≤ PrH H (do
      let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B) + (p.luck q a + q / 2 ^ 256)) :
    Coin.Pr (p.real H Ex S 𝒜 test) - p.cost H Ex S 𝒜 test q a ≤
           PrH H (do world (fun _ => none) Ex (p.sim H S 𝒜) test (← Coin.unif Com)) := by
  have h1 := hide_chain H Ex (p.sim H S 𝒜) test p.NC fun u =>
    Calls.mono (free (cm := 0) (cc := 1) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp)
  unfold Setup.cost
  linarith
theorem simulates_of (h : Engine L) : Simulates L := fun p H Ex 𝒜 q a i D hp hb =>
  (h p H Ex 𝒜 q a _ hp hb (Or.inr ⟨D, rfl⟩)).mono fun S hS => (to_uniform p H Ex S 𝒜 hS).trans (route_view H Ex _ D i).le
theorem unforgeable_of (h : Engine L) : Unforgeable L := fun p H Ex 𝒜 q a hp hb =>
  (h p H Ex 𝒜 q a _ hp hb (Or.inl rfl)).mono fun S hS => (to_uniform p H Ex S 𝒜 hS).trans (route_forged H Ex _ p.NG fun u =>
    Calls.mono (free (cm := 0) (cc := 0) (co := 1) p H S 𝒜 _ (by constructor <;> simp) u) (by simp))
end Gyre.Async.Game
