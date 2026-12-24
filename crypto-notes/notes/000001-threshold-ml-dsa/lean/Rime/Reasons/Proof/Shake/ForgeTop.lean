import Rime.Proof.Shake.ForgeTop
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
namespace Shown
theorem tied_of (a : Shake.Plan.Shown.Marks) (b : Shake.Plan.Shown.PassedUp) (c : Shake.Plan.Shown.GuardUp) (d : Shake.Plan.Shown.Turns) (e : Shake.Plan.Shown.GuardDown) (p : Passed) : Tied :=
  fun ρ hρ W₀ VK σ lab w S k hw ok x n least weak A v N hv hN => by
    obtain ⟨b1, b2⟩ := b ρ hρ W₀ VK σ lab w S k hw ok A v N hN
    obtain ⟨p1, p2⟩ := p ρ hρ W₀ VK σ lab w S k hw ok A v N hN
    have h1 := a ρ hρ W₀ VK σ lab w S k hw ok x n least weak A
    have h2 := c ρ hρ W₀ VK σ lab w S k hw ok x n least weak _ _ _ (b1 hv) b2
    have h3 := d ρ hρ W₀ VK σ lab w S k hw ok x n least weak ((marker (code w) S).run A)
    have h4 := e ρ hρ W₀ VK σ lab w S k hw ok x n least weak _ _ (2 * N) (p1 hv) fun i => Law.calls_mono (p2 i) (by omega)
    rw [composes] at h4 ⊢
    have : stray (marked W₀ lab σ) k v N = 2 * Plan.seldom (marked W₀ lab σ) k (v.under id (own ρ k N)) (2 * N) := rfl
    have := h3.trans h4
    linarith
theorem forgers_of (a : Shake.Plan.Shown.Grounds) (b : Shake.Plan.Shown.Swings) (c : Shake.Plan.Shown.Forges) : Forgers := fun ρ hρ W₀ VK σ lab w S k hw ok A i => by
  have h (use) : (lowProbe (code w) use i).chance ((lift (code w) S).run A) ≤ forges S use i A := by
    rw [composes]; exact (b ρ hρ W₀ VK σ lab w S k hw ok use i _).trans (c ρ hρ W₀ VK σ lab w S k hw ok use i A)
  obtain ⟨u, u'⟩ := a ρ hρ W₀ VK σ lab w S k hw ok ((lift (code w) S).run A) i
  exact ⟨u.trans (h false), u'.trans (h true)⟩
theorem bound_of (t : Tied) (p : Passed) (f : Full) (g : Forgers) : Bound :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A fit oy ox u ⟨pos, hv⟩ hN => by
    obtain ⟨p1, p2⟩ := p ρ hρ W₀ VK σ lab w S c hw ok A v N hN
    have q := under_pos pos id (own ρ c N)
    refine (t ρ hρ W₀ VK σ lab w S c hw ok x k False weak A v N hv hN).trans ((add_comm _ _).trans_le (add_le_add le_rfl
      ((f ρ hρ _ C' ld y fit oy x k weak _ N ox u w hw _ q (p1 hv) p2).trans ?_)))
    have q₁ := under_pos q (max · 1) 0
    have q₃ := under_pos (under_pos q₁ (· + 1) 0) (Whole.weight true) 0
    refine root_mono (add_le_add (add_le_add le_rfl (add_le_add ((terms_eq ..).trans_le (keyed_mono q₃ ?_))
      (headed_mono (G := setting ρ (marked W₀ lab σ)) q₃ ?_))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok A i).1
    · exact sum_le_sum fun i _ => (g ρ hρ W₀ VK σ lab w S c hw ok A i).2
theorem counted_of (H : Bound) : Counted := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N A fit oy ox u ⟨q, e, h⟩ =>
  H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N A fit oy ox u (e ▸ ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q h⟩)
theorem quantum_of (H : Bound) : Quantum := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ fit oy ox u ⟨F, q, d, h, e, e', m⟩ =>
  H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ fit oy ox u (e ▸ e' ▸ ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h m⟩)
theorem claims_of (fl : Full) (p : Passed) (a : Plan.Shown.Marks) (b : Plan.Shown.PassedUp) (c : Plan.Shown.GuardUp)
    (d : Plan.Shown.Turns) (e : Plan.Shown.GuardDown) (gr : Plan.Shown.Grounds) (sw : Plan.Shown.Swings) (fo : Plan.Shown.Forges) : Claims :=
  have t := tied_of a b c d e p
  have g := forgers_of gr sw fo
  have bd := bound_of t p fl g
  ⟨t, p, fl, g, bd, counted_of bd, quantum_of bd⟩
end Shown
end Rime.Shake
