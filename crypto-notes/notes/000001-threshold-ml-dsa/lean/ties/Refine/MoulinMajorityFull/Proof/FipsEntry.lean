import Common.Hops.Proof.ExpandA.Fill
import Refine.MoulinMajorityFull.Proof.FipsShake
import Refine.MoulinMajorityFull.Proof.FipsWide
open Common.ExpandA
namespace Refine.MoulinMajorityFull.Tables
open Shared.Games Shared.Games.Rust
open Common.ExpandA (rej taken)

theorem entryBytes_injective : Function.Injective entryBytes := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at h2
  have := r.isLt; have := s.isLt; have := r'.isLt; have := s'.isLt
  exact Prod.ext (List.ofFn_injective h1) (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
variable (X : Tables) (p : Spot)
theorem shake128_spot (i : Fin 1344) : X.shake128 (entryBytes p) i = X.entryStream p i := by
  have h : (∃ p', entryBytes p = entryBytes p') ∧ i.val < 1344 := ⟨⟨p, rfl⟩, i.isLt⟩
  rw [shake128, dif_pos h, ← entryBytes_injective h.1.choose_spec]
theorem spot_full : 256 ≤ (taken (X.entryStream p)).length := by
  rw [entryStream, taken_fill]; exact (X.ux p).2
theorem rej_spot : rej (X.entryStream p) = Ntt.ntt (X.ora (.a p.1) p.2.1 p.2.2) := by
  rw [entryStream, rej_fill, Fips.wide_ntt]
end Refine.MoulinMajorityFull.Tables
