import Flurry.Proof.SampledGame
import Flurry.Proof.SetupCalls
/-! # The calls of the solvers with samplers, for classical adversaries -/
noncomputable section
open Common
namespace Flurry.Sampled
open Classical Flurry.Count
variable {Q α : Type} {R : Q → Type} {f : Sampler} {ε : ℝ}

theorem redraw_calls (n : f.Near ε) {o : Q → Bool} {p : Prog Q R α} : ∀ {m}, Law.Calls o p m → Law.Calls o (redraw f p) m := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b hb => ih b (h b ((n _ q).2 hb))
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve_calls_law {Q' σ : Type} {R' : Q' → Type} {m : Q → Bool} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {a b : ℕ} (hh : ∀ x s, Law.Calls o (h x s) (if m x then a else b)) {p : Prog Q R α} {q n : ℕ} (hq : Law.Calls m p q)
    (hn : p.Calls (!m ·) n) (s : σ) : Law.Calls o (p.serve h s) (a * q + b * n) := by
  induction p generalizing q n s with
  | ret _ => trivial
  | draw _ k ih => exact fun y hy => ih y (hq y hy) (hn y) s
  | ask x k ih =>
    refine Law.calls_mono (calls_add (hh x s) fun r => ih r.1 (hq.2 r.1) (hn.2 r.1) r.2) ?_
    have h1 := hq.1; have h2 := hn.1
    cases hx : m x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 h2 ⊢
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
      simp [Nat.mul_add]; omega
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp [Nat.mul_add]; omega
theorem simulate_calls_law {G : Setting} {Z : Type} {V : Z → Type} {o : Z → Bool} {A : Mat} {core : Core G V}
    (h : Count.Parts (below o G) (sim A core) 1 0 1) {𝒜 : Player G (Forgery G)} {q qS qD v : ℕ}
    (hq : ∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) (hs : Sends 𝒜 qS qD v) {β : Type}
    (E : Forgery G → Prop → Read → Mem G → Kept G → β) : Law.Calls o (simulate A core 𝒜 E) (q + 3 * qS + 7) :=
  aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
    (serve_calls_law (fun x s => h.guard.step rho A x s) (hq rho A) (hs rho A).1 _) fun _ =>
    calls_add (b := 0) (h.reading A E rho _ _) fun _ => trivial) (by omega))
theorem samplerCalls : SamplerCalls := by
  refine fun G f ε n q qS qD v τ a t => ⟨fun Γ a1 a2 E 𝒜 hq hs => ⟨?_, fun x _ => beside_calls _ ?_ _⟩, fun w 𝒜 hq hs => ?_⟩
  · exact fun _ _ => beside_calls _ (simulate_calls_law (leaking_parts a.2 τ _) hq hs _) _
  · have h := leaking_parts (G := G) a.2 τ (t + image a.2 x.1)
    exact aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
      (serve_calls_law (fun x s => redraw_calls n (h.guard.step rho a.2 x s)) (hq rho a.2) (hs rho a.2).1 _) fun _ =>
      calls_add (b := 0) (h.reading a.2 _ rho _ _) fun _ => trivial) (by omega))
  · have h := solo_parts (G := G) a.2 (target a.2 t τ)
    exact aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
      (serve_calls_law (fun x s => redraw_calls n (h.guard.step rho a.2 x s)) (hq rho a.2) (hs rho a.2).1 _) fun _ =>
      calls_add (b := 0) (Setup.reading_all h a.2 _ rho _ _) fun _ => trivial) (by omega))
end Flurry.Sampled
