import Refine.Serac.Statement.View
import Refine.Serac.Proof.Profile
/-! # The window is the model's -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (atCore onLine lines block wideChain)
open Refine.NunatakCores.Proof (kap plusOf minusOf kappas_eq wideRows)
variable {p : Profile}

theorem ranges_pos (h : Row p) (l : ℕ) : 0 ≤ (atCore p.cores l).block.1 ∧ 0 ≤ (atCore p.cores l).block.2 := by
  have w := h.wide
  have hr := h.cores.line_lt (Nat.mod_lt l (by have := h.cores.block_eq; omega : 0 < block p.cores))
  have b : p.cores.block_digits.val ∈ [18, 19] := by have := w.numbers; simp; omega
  rw [lines, w.chain_eq] at hr
  rw [atCore, onLine, if_pos w.form, kappas_eq, kappas_eq, w.chain_eq]
  exact (by decide +kernel : ∀ x ∈ wideRows, ∀ r < (wideChain x.2).lines.length, ∀ b ∈ [18, 19], let c := wideChain x.2
    0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) b).1 + 16 ∧ 0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) b).2) _ w.numbers.1 _ hr _ b
/-- The ranges are under 2^12. -/
theorem ranges_small (h : Row p) (l : ℕ) : |(atCore p.cores l).block.1| < 2 ^ 12 ∧ |(atCore p.cores l).block.2| < 2 ^ 12 :=
  h.cores.block_small (h.cores.line_lt (Nat.mod_lt l (by have := h.cores.block_eq; omega)))
theorem windowCell_eq {r k : ℕ} (hk : k ≤ r) (hr : r ≤ 13) : (q - 1) / 2 ^ r * 2 ^ (r - k) = (q - 1) / 2 ^ k :=
  (by decide : ∀ r ≤ 13, ∀ k ≤ r, (q - 1) / 2 ^ r * 2 ^ (r - k) = (q - 1) / 2 ^ k) r hr k hk

theorem windows_holds : Windows := fun p h => ⟨ranges_pos h, fun π s J i hr hb hJ => by
  have z := h.sizes
  have e : (((s.low[i.val]! : ℕ) : Common.Fq) + 16 * π.moved J i).val = lowPart p s i.val := by
    have : ((s.low[i.val]! : ℕ) : Common.Fq) + 16 * π.moved J i =
        ((s.low[i.val]! + 16 * ((q - 1) / 2 ^ kept p) * s.difference[i.val]! : ℕ) : Common.Fq) := by
      rw [← windowCell_eq (r := π.r) (k := kept p) (by omega) (by omega), MoulinCores.Profile.moved, hJ]
      push_cast
      ring
    rw [this, ZMod.val_natCast, lowPart]
  rw [InWindow, MoulinCores.Profile.Inside, e, ← hb]
  have : (Common.q : ℤ) = q := rfl
  dsimp only
  omega⟩

end Refine.Serac.Proof
