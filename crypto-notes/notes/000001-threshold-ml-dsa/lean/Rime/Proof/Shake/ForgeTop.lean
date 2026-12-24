import Rime.Proof.Bound.Fit
import Rime.Proof.Shake.Plan
import Rime.Proof.Tools.All
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
theorem tied_of (a : Plan.Marks) (b : Plan.PassedUp) (c : Plan.GuardUp) (d : Plan.Turns) (e : Plan.GuardDown) (p : Passed) : Tied :=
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
theorem forgers_of (a : Plan.Grounds) (b : Plan.Swings) (c : Plan.Forges) : Forgers := fun ρ hρ W₀ VK σ lab w S k hw ok A i => by
  have h (use) : (lowProbe (code w) use i).chance ((lift (code w) S).run A) ≤ forges S use i A := by
    rw [composes]; exact (b ρ hρ W₀ VK σ lab w S k hw ok use i _).trans (c ρ hρ W₀ VK σ lab w S k hw ok use i A)
  obtain ⟨u, u'⟩ := a ρ hρ W₀ VK σ lab w S k hw ok ((lift (code w) S).run A) i
  exact ⟨u.trans (h false), u'.trans (h true)⟩
theorem root_mono {x x' X : ℝ} (h : x ≤ x') (p : 0 ≤ X) : (√x + X) ^ 2 ≤ (√x' + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) p) (add_le_add (Real.sqrt_le_sqrt h) le_rfl) 2
theorem under_pos {v : Gains} (h : Pos v) (c n) : Pos (v.under c n) := fun _ _ => h _ _
theorem keyed_mono {G : Setting} {T : Signer G} {c C' ld w A} {v : Gains} {N x e e'} (h : Pos v) (l : e ≤ e') :
    keyed T c C' ld w A v N x e ≤ keyed T c C' ld w A v N x e' :=
  root_mono (by linarith) ((h _ _).1 _ (by positivity)).1
theorem headed_mono {G : Setting} {v : Gains} {n e e'} (h : Pos v) (l : e ≤ e') : headed G v n e ≤ headed G v n e' :=
  add_le_add le_rfl (root_mono (by linarith) ((h _ _).1 _ (by positivity)).1)
theorem terms_eq {ρ : Row} {W : World ρ.n} (C' : PieceSet (setting ρ W)) (ld y weak B v N) : termsMasked solvers C' y (Model.claim weak) ld B v N =
    keyed (signer ρ W) (Model.claim weak) C' ld (Share.work ρ) B v N (fun r => masked C' y weak ((toDealt (signer ρ W) C' ld r).run B)
      (v.under (max · (width (setting ρ W))) ((Share.work ρ + 1) * (N + 2))) (N + 2))
      (∑ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run B))) := by
  have e (z : ℝ) : (if Model.claim weak = .strong then z else 0) = 0 := by cases weak <;> simp [Model.claim]
  have e' : decide (Model.claim weak = .weak) = weak := by cases weak <;> simp [Model.claim]
  unfold termsMasked Bound.whole
  simp only [e, e', add_zero]
  rfl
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
theorem claims_of (cv : Covers) (fl : Full) (p : Passed) (mt : Met) (h : Host) (a : Plan.Marks) (b : Plan.PassedUp) (c : Plan.GuardUp)
    (d : Plan.Turns) (e : Plan.GuardDown) (gr : Plan.Grounds) (sw : Plan.Swings) (fo : Plan.Forges) : Claims :=
  have t := tied_of a b c d e p
  have g := forgers_of gr sw fo
  have bd := bound_of t p fl g
  ⟨cv, t, p, fl, g, bd, counted_of bd, quantum_of bd, h, mt⟩
end Rime.Shake
