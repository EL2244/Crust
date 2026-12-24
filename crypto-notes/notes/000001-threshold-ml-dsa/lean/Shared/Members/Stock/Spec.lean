import Shared.Games.Bridge.StockSpec
import Shared.Members.Game
open Common
noncomputable section
namespace Shared.Games.Roster.Stock
open Classical Finset Function
open Shared.Games.Groups.Stock (padded padded_head field_padded)
open Standards.Fips204 (ML_DSA_87 pkDecode)

/-- pkDecode (Algorithm 23), with the matrix that `expand` gives for ρ. -/
def decode (expand : (Fin 32 → Fin 256) → Fin 8 → Fin 7 → Fin 256 → Fq) (x : Bytes) : Groups.Stock.Key :=
  let pk := Seal.wrap (pkDecode (P := ML_DSA_87) (padded _ x))
  let rho : Fin 32 → Fin 256 := fun i => pk.1[i].toFin
  (rho, expand rho, fun i => .ofNat 1024 (Standard.flat pk.2 i).toNat)

theorem decode_form (expand) (x : Bytes) : decode expand x = let rho : Fin 32 → Fin 256 := fun i => x.getD i 0
    (rho, expand rho, fun i => Fin.ofNat 1024 (number (x.drop 32) / 2 ^ (10 * i.val))) := by
  obtain ⟨a, b⟩ := Agree.MlDsa.pkDecode_eq (P := ML_DSA_87) (padded _ x)
  simp only [decode, Seal.wrap_eq]
  generalize pkDecode (P := ML_DSA_87) (padded _ x) = pk at a b ⊢
  have r : (fun i : Fin 32 => pk.1[i].toFin) = fun i : Fin 32 => x.getD i 0 := funext (padded_head a)
  rw [r, b]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.ext ?_))
  have l : i.divNat.val < 8 := i.divNat.isLt
  have m := i.modNat.isLt
  have e : 8 * (320 * i.divNat.val) + i.modNat.val * 10 = 10 * i.val := by rw [Fin.coe_divNat, Fin.coe_modNat]; omega
  simp only [Standard.flat, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast, Fin.val_ofNat]
  rw [field_padded x (le_of_le_of_eq (b := 2592) (by omega) (by decide +kernel)) (by omega), e, Nat.mod_mod_of_dvd _ (by decide)]; rfl
end Shared.Games.Roster.Stock
