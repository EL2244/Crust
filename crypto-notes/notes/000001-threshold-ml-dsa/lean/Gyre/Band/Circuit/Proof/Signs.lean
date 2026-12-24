import Gyre.Band.Circuit.Proof.Finish
import Gyre.Circuit.Proof.Signs
/-! # Every signature of the circuit with wide masks verifies -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset
open Gyre.Circuit (keyPrepare keyFinish Circ Generates material_of one_of_bind size_key)
attribute [local irreducible] prepare keyPrepare finish keyFinish Circ.run outcome openings attempt accepts

/-- Each prepared attempt is the attempt of some draw. -/
theorem ready_of (hP : Prepares) {A : Mat} {τ : Tape Fq} {r : Ready Fq} (h : (prepare A τ).run.2 = some r) :
    ∃ (δ : Draw) (d : Vec 6 Fq), r = δ.ready A d := by
  obtain ⟨Φ, hΦ⟩ := hP A
  obtain ⟨⟨τ₀, δ⟩, e⟩ := Φ.surjective (τ, (0, (fun _ => 0, fun _ => 0), 0))
  have := hΦ τ₀ δ
  rw [e] at this
  have h2 := (Prod.ext_iff.1 this).2
  simp only [h] at h2
  obtain ⟨r₀, -, h3⟩ := Option.map_eq_some_iff.1 h2.symm
  exact ⟨δ, r₀.d, h3.symm⟩
theorem result_of {α : Type} {c c' : Circ Fq α} {o} {x y : α} (e : c = c') (h : c'.run = (o, x)) (k : c.run.2 = y) : x = y := by
  rw [← k, e, h]
theorem accepted (hS : Band.Signs) (H : Bytes → Out) (a : Rho × Mat) {k : Pair} (k₁ : size k.1 ≤ 4) (k₂ : size k.2 ≤ 4) {d m δ s}
    (ho : (outcome H a.2 k d (take 64 (H (take 64 (H (PK.of a (Common.image a.2 k)).encode) ++ m))) δ).2 = some s) :
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (PK.of a (Common.image a.2 k)) m s) = 1 := by
  have h := hS H a k d m k₁ k₂
  set pk := PK.of a (Common.image a.2 k)
  have hd : digest (LowerBounds.Exact.fixedHash H) pk m = pure (take 64 (H (take 64 (H pk.encode) ++ m))) := rfl
  change (LowerBounds.Exact.law (digest (LowerBounds.Exact.fixedHash H) pk m >>= fun mu =>
    attempt (LowerBounds.Exact.fixedHash H) a.2 k d mu >>= fun r =>
      r.2.elim (pure True) (accepts (LowerBounds.Exact.fixedHash H) 55 pk m)) True).toReal = 1 at h
  rw [hd, pure_bind, Online.law_bind, attempt_law, PMF.bind_map, ENNReal.toReal_eq_one_iff] at h
  have h1 := one_of_bind h (PMF.mem_support_uniformOfFintype δ)
  rw [Function.comp_apply, ho] at h1
  exact (ENNReal.toReal_eq_one_iff _).2 h1
theorem signs_of (hP : Prepares) (hG : Generates) (hS : Band.Signs) : Signs := by
  intro H E κ τ k r m s hk
  obtain ⟨k₀, rfl⟩ := material_of hG hk
  rw [hG.2 E k₀]
  intro hr hs
  obtain ⟨δ, d, rfl⟩ := ready_of hP hr
  exact accepted hS H (k₀.2.2, E k₀.2.2) (size_key k₀).1 (size_key k₀).2 (result_of rfl (finish_run H _ k₀.key d _ δ) hs)
end Gyre.Band.Circuit
