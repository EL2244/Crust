import Gyre.Circuit.Proof.Finish
/-! # Every signature of the circuits verifies -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {α β : Type}
attribute [local irreducible] prepare keyPrepare finish keyFinish Circ.run

theorem one_of_bind {p : PMF α} {f : α → PMF β} {x : β} (h : p.bind f x = 1) {a : α} (ha : a ∈ p.support) : f a x = 1 := by
  rw [PMF.apply_eq_one_iff] at h ⊢
  refine Set.Nonempty.subset_singleton_iff (f a).support_nonempty |>.1 fun y hy => ?_
  rw [← h, PMF.mem_support_bind_iff]
  exact ⟨a, ha, hy⟩
/-- Each result of key preparation is the material of some draw. -/
theorem material_of (hG : Generates) {κ : KeyTape Fq} {k : Material Fq} (h : (keyPrepare κ).run.2 = some k) :
    ∃ k₀ : KeyDraw, k = k₀.material := by
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := hG
  obtain ⟨⟨κ₀, k₀⟩, e⟩ := Ψ.surjective (κ, (fun _ => 0, fun _ => 0, fun _ => 0))
  have := hΨ κ₀ k₀
  rw [e] at this
  have h2 := (Prod.ext_iff.1 this).2
  simp only [h] at h2
  obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2.symm
  exact ⟨k₀, h3.symm⟩
/-- Each prepared attempt is the attempt of some draw. -/
theorem ready_of (hP : Prepares) {A : Mat} {τ : Tape Fq} {r : Ready Fq} (h : (prepare A τ).run.2 = some r) :
    ∃ (δ : Draw) (d : Vec 6 Fq), r = δ.ready A d := by
  obtain ⟨Φ, hΦ⟩ := hP A
  obtain ⟨⟨τ₀, δ⟩, e⟩ := Φ.surjective (τ, (0, fun _ => 0, fun _ => 0, 0))
  have := hΦ τ₀ δ
  rw [e] at this
  have h2 := (Prod.ext_iff.1 this).2
  simp only [h] at h2
  obtain ⟨r₀, -, h3⟩ := Option.map_eq_some_iff.1 h2.symm
  exact ⟨δ, r₀.d, h3.symm⟩
theorem size_key (k : KeyDraw) : size k.key.1 ≤ 4 ∧ size k.key.2 ≤ 4 :=
  ⟨Finset.sup_le fun i _ => by have := (k.1 i).2; show (-4 + ((k.1 i).val : ℤ)).natAbs ≤ 4; omega,
    Finset.sup_le fun i _ => by have := (k.2.1 i).2; show (-4 + ((k.2.1 i).val : ℤ)).natAbs ≤ 4; omega⟩

theorem signs_of (hP : Prepares) (hG : Generates) (hS : Online.Signs) : Signs := by
  intro H E κ τ k r m s hk
  obtain ⟨k₀, rfl⟩ := material_of hG hk
  rw [hG.2 E k₀]
  intro hr hs
  set pk := PK.of (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key) with hpk
  obtain ⟨δ, d, rfl⟩ := ready_of hP hr
  have hf := finish_run H (E k₀.2.2) k₀.key d (take 64 (H (take 64 (H pk.encode) ++ m))) δ
  have ho : (outcome H (E k₀.2.2) k₀.key d (take 64 (H (take 64 (H pk.encode) ++ m))) δ).2 = some s :=
    (congrArg Prod.snd hf).symm.trans hs
  have h := hS H (k₀.2.2, E k₀.2.2) k₀.key d m (size_key k₀).1 (size_key k₀).2
  have hd : digest (LowerBounds.Exact.fixedHash H) pk m = pure (take 64 (H (take 64 (H pk.encode) ++ m))) := rfl
  change (LowerBounds.Exact.law (digest (LowerBounds.Exact.fixedHash H) pk m >>= fun mu =>
    Online.attempt (LowerBounds.Exact.fixedHash H) (E k₀.2.2) k₀.key d mu >>= fun r =>
      r.2.elim (pure True) (accepts (LowerBounds.Exact.fixedHash H) 55 pk m)) True).toReal = 1 at h
  rw [hd, pure_bind, Online.law_bind, attempt_law, PMF.bind_map, ENNReal.toReal_eq_one_iff] at h
  have h1 := one_of_bind h (PMF.mem_support_uniformOfFintype δ)
  rw [Function.comp_apply, ho] at h1
  exact (ENNReal.toReal_eq_one_iff _).2 h1
end Gyre.Circuit
