import Refine.SeedEngine.Proof.Family
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Witness.Keys
/-! # Keys on families exist -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine

theorem missesOn_holds : Kin.MissesOn := fun t F K S z two U hU => by
  obtain ⟨V, -, s⟩ := S
  rw [if_pos z] at s
  have := K.sizes
  have : F.size.val = t.f.val := by rw [s]
  rw [show Kin.crewsOn t (some F) = covers { t with f := F.f } from if_pos z]
  exact missed' { t with f := F.f } (by unfold Valid at V; dsimp only; omega) V.2.2.1 two U hU

theorem dealt_some (W : Words64) {t F} (K : Kin.Ok F) (S : Kin.Serves t (some F)) : ∃ k, FitOn F k ∧ k.terms = t := by
  obtain ⟨r, -, h⟩ := spec_imp_exists (dealsOn W t F (Array.repeat 64#usize 0#u8) (Array.repeat 64#usize 1#u8) K)
  cases r with
  | none => exact absurd ⟨S, ones_differ⟩ h
  | some all =>
    have := S.valid.2.1
    have l : 0 < all.val.length := by rw [h.2.1]; omega
    exact ⟨_, (h.2.2 0 l).1, (h.2.2 0 l).2.1⟩

/-- Six holders, degree two and one cheater, on the three pairs {0, 1}, {2, 3} and {4, 5}, with the signers 0, 1 and 2. -/
theorem kinMet_holds : Kin.Met := fun W => by
  have V : Valid (Witness.terms 6#usize 2#usize 2#usize) := by simp [Valid, Witness.terms]; decide
  obtain ⟨r, -, h⟩ := spec_imp_exists (coverings_holds W 6#usize 1#usize 2#usize (Array.make 3#usize [3#u32, 12#u32, 48#u32]).to_slice)
  have e : nats (Array.make 3#usize [3#u32, 12#u32, 48#u32]).to_slice.val = [3, 12, 48] := by simp [nats]
  dsimp only at h
  rw [e] at h
  cases r with
  | none => exact absurd ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp; decide +kernel, by simp; decide +kernel⟩ h
  | some F =>
    obtain ⟨-, K, a1, a2, a3, a4, -⟩ := h
    obtain ⟨r, -, h⟩ := spec_imp_exists (forSigners_holds W 6#usize 1#usize 2#usize 7#u32)
    have c : (members (7#u32 : U32).val).card = 3 := by simp; decide +kernel
    dsimp only at h
    rw [c] at h
    cases r with
    | none => exact absurd (by simp) h
    | some G =>
      obtain ⟨-, K', b1, b2, b3, b4, -⟩ := h
      have z : G.signers.val ≠ 0 := by rw [b4]; simp
      obtain ⟨k, f, t⟩ := dealt_some W K (t := Witness.terms 6#usize 2#usize 2#usize) ⟨V, a1.symm, by rw [if_pos a4, a3]; rfl⟩
      obtain ⟨k', f', t'⟩ := dealt_some W K' (t := Witness.terms 6#usize 2#usize 2#usize)
        ⟨V, b1.symm, by rw [if_neg z, b4, c, b3]; simp [Witness.terms]⟩
      exact ⟨F, G, k, k', f, a4, by rw [t, a2]; simp [Witness.terms], by rw [t]; simp [Witness.terms], f', z, t'.trans t.symm,
        by rw [f.tag.2.1, b2]; exact a2.symm⟩

end Refine.SeedEngine.Proof
