import Seed.Proof.LazyEpochReal
import Seed.Proof.LazyRules
/-! # One reduction of the epoch over the real layers in its lazy form, at real sizes -/
noncomputable section
namespace Seed.Witness.LazyEpochReal
open Classical Finset Common Seed.Keys Seed.EpochReal Seed.EpochReal.World
/-- At N = 128, 1,960 rows, 16 keyed views, 2^40 processes and parties, 2^64 calls and 2^43 rounds, toOpen equals a lazy
reduction that draws nothing but the cells it reads, with 2^78 calls and reads at most. -/
theorem open_lazy (w : Seed.EpochReal.World) (seeds : Bool) (hN : ∀ s, #(w.p.committee s) ≤ 128)
    (hV : Fintype.card w.V = 1960) (hR : Fintype.card w.R = 16) (hP : Fintype.card (w.Pr ⊕ w.P) ≤ 2 ^ 40) :
    ∃ L : Lazy w.seedCells _ _ _ _ _ _, (∃ c e, L.Brief c e) ∧ ∀ 𝒜 : w.Adversary, (toOpen seeds 𝒜).Same (L.run 𝒜) ∧
      (𝒜.Calls (· matches .seed (.signed (.round ..)) | .round ..) (2 ^ 43) → 𝒜.Calls (fun _ => true) (2 ^ 64) →
        (L.reader 𝒜).Calls (fun _ => true) (2 ^ 78)) := by
  obtain ⟨-, r2, -, r4, -⟩ := Lz.rules w.Seeds w.Call (KeysOpen.Call w.Lb w.keys w.Dg) Bool (Bool × Bool) Call.Reply
    (KeysOpen.Call.Reply w.Sd w.Cn) w.seedCells
  obtain ⟨L, hb, hs⟩ := r2 _ _ _ _ ((Lz.ER.real w 128 (by norm_num) hN).2.1 seeds)
  refine ⟨L, ⟨_, _, hb⟩, fun 𝒜 => ⟨(hs 𝒜).2 (.refl _), fun h1 h2 => ?_⟩⟩
  have e : w.reads 128 = cost (· matches .seed (.signed (.round ..)) | .round ..)
      (4 * Session.Real.roundReads w.V Zp + 8720) 8720 := funext fun x => by
    simp only [reads, cost, hR]; split <;> simp_all
  rw [e] at hb
  refine (r4 L _ _ _ _ _ _ 𝒜 hb h1 h2).1.mono ?_
  have k : Fintype.card (Phase.KeyV w.R) = 16 * 8268 := by simp [Phase.KeyV, hR]
  have z : Fintype.card Zp = 3329 := ZMod.card _
  simp only [opening, Session.Real.roundReads, hV, k, z]
  omega
end Seed.Witness.LazyEpochReal
