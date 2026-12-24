import Refine.MoulinUnaided.Statement.Game
import Moulin.Proof.Engine.BaseSampler
/-! # Drawn dithers fit the code -/
namespace Refine.MoulinUnaided
open Common _root_.Moulin

theorem each_mem {α : Type} : ∀ {n} {f : Fin n → PMF α} {v}, v ∈ (each n f).support → ∀ i, v i ∈ (f i).support
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, h, i => by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (each_mem hw) i
theorem wide_small {d : ℕ × ℕ} {n} {v : Fin n → ℤ} (h : v ∈ (each n fun _ => Sampler.wide d).support)
    (few : 155 * (Sampler.weights d.1 d.2).sum ≤ 2 ^ 62) : size v ≤ 2 ^ 62 := Finset.sup_le fun i _ =>
  (Engine.Base.foldl_size _ 155 (fun _ => Engine.draw_size) _ (pure 0) 0
    (fun y hy => by rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl) _ (each_mem h i)).trans (by rwa [zero_add])
theorem fitting : Fitting := fun k e he => by
  obtain ⟨a, ha, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨b, hb, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain rfl := (PMF.mem_support_pure_iff ..).1 he
  exact ⟨wide_small ha (by cases k <;> decide +kernel), wide_small hb (by cases k <;> decide +kernel)⟩
end Refine.MoulinUnaided
