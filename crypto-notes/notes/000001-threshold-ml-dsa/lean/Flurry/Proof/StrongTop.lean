import Flurry.Proof.StrongTwin
import Flurry.Proof.Through
import Flurry.Proof.Top
import Common.Tools.Calls
/-! # The one-more form from the steps of the plan -/
noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function
variable {G : Setting} {w : ℕ}

/-- The last step for the wrapper. -/
def Ends : Prop := ∀ (G : Setting) (w : ℕ) (𝒜 : Player G (Many G w)) τ, #G.C < G.T → 0 < G.P → 64 ≤ G.π1 →
  (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) (wonAt Past τ) (wrap 𝒜)).toReal ≤
    World.rom.stmsis65 (toSis 𝒜 τ) + G.U ^ 2 / 2 ^ 1000
theorem after_calls {o : Call G → Bool} {k : ℕ} (h : ∀ y, (o (.h y)).toNat ≤ k) (rho A) (f : Many G w) :
    (after rho A f).Calls o (7 * k * w) := by
  have a (y) : (askH (G := G) y).Calls o k := ((Prog.Calls.call _).mono (h y)).map
  have m : f.m * (4 * k) + (f.m * (3 * k) + 0) ≤ 7 * k * w := by
    have := Nat.mul_le_mul_right (7 * k) f.few; linarith
  exact ((Prog.Calls.each fun _ => Prog.Calls.verify a ..).bind fun _ =>
    (Prog.Calls.each fun _ => Prog.Calls.recompute a ..).bind fun _ => .pure _ 0).mono m
theorem sends_wrap {𝒜 : Player G (Many G w)} {qS qD v : ℕ} (h : Sends 𝒜 qS qD v) : Sends (wrap 𝒜) qS qD v := fun rho A =>
  have k {o : Call G → Bool} {n} (e : ∀ y, o (.h y) = false) (u : (𝒜 rho A).Calls o n) : (wrap 𝒜 rho A).Calls o n :=
    u.bind_le (fun f => after_calls (k := 0) (fun y => by simp [e]) rho A f) (by simp)
  ⟨k (fun _ => rfl) (h rho A).1, k (fun _ => rfl) (h rho A).2.1, k (fun _ => rfl) (h rho A).2.2⟩
theorem obeys_wrap {𝒜 : Player G (Many G w)} {qS qD v : ℕ} (h : Sends 𝒜 qS qD v) {r : Rules} (hr : Obeys r 𝒜) :
    Obeys (r.under id (7 * w)) (wrap 𝒜) := by
  have := bounds_through (first := fun i : Rho × Mat => pure (i, i)) (host := fun x s => (·, s) <$> call x)
    (last := fun f s => after s.1 s.2 f) (a := 0) (b := 0) (c := 7 * w) (o' := Call.isHash)
    (fun x _ hx => ⟨x, id, hx, rfl⟩) (fun _ => trivial) (fun x _ hx => ⟨by simp [hx], fun _ => trivial⟩)
    (fun f s => ((after_calls (k := 1) (fun _ => Bool.toNat_le _) s.1 s.2 f).mono (by omega)).law)
    (fun i => (h i.1 i.2).1.law) hr (n := 7 * w) (by omega)
  refine (congrArg ((r.under id (7 * w)).Bounds Call.isHash) (funext fun i => ?_)).mp this
  show (𝒜 i.1 i.2).serve _ i >>= _ = _
  rw [serve_still, via_self, wrap_eq]; simp
theorem idealBound_of (s : Top.Steps) (hN : Ends) : IdealBound := fun G _ _ _ fit keeps w 𝒜 _ _ _ _ hs hr =>
  (split 𝒜).trans (add_le_add le_rfl (s.all (wrap 𝒜) Past (fun _ _ _ h => h.1) fit keeps (sends_wrap hs)
    (Top.resists (obeys_wrap hs hr) ..) fun τ => hN G w 𝒜 τ fit.few.1 fit.small.2 fit.spread))
end Flurry.Strong
