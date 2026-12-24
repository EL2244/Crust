import SpongeKem.RouteDef
import SpongeJoin.LawA
import Moulin.JUnboxA
/-! The laws of answers and tables. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
attribute [local irreducible] unifT unif Perm.points iid

theorem big_oct (G : Bytes → Rat) : (unif (univ Big)).E (fun b => G (bytesOf b.y)) = (octets 64).E G :=
  (E_bigY fun y => G (bytesOf y)).trans (by rw [← y_unif]; exact unifT_bytes 64 G)
theorem oct_point (m : Nat) (z : Bytes) : (octets m).E (fun b => ind (decide (b = z))) ≤ 1 / 2 ^ (8 * m) := by
  rw [← unifT_bytes]
  exact Rat.le_trans (le_of_eq' (E_congr _ fun y => (SB.I_eq _).symm)) (SB.bytes_point m z)
theorem oct_drop (G : Bytes → Rat) : (octets 64).E (fun b => G (b.drop 32)) = (octets 32).E G := by
  refine (iid_add (unifNat 256) 32 32 _).trans ((E_congr_supp (g := fun _ => (octets 32).E G) fun a h => ?_).trans (E_one (octets_mass 32) _))
  simp only [List.drop_left' (iid_supp h).1]
  rfl
theorem laws : Laws (univ Big) Perm.tables (1 / 2 ^ 512) (1 / 2 ^ 256) where
  mass := prodF_mass _ (fun _ => y_mass) _
  again x F := by
    rw [E_bigY fun y => Perm.tables.E fun j => F (setAt j (pt x.1) y), ← y_unif]
    exact prodF_anew y_mass _ x.2.mem F
  pos := ⟨SB.w_nonneg 512, SB.w_nonneg 256⟩
  all z := Rat.le_trans (le_of_eq' (big_oct fun b => ind (decide (b = z)))) (oct_point 64 z)
  take z := Rat.le_trans (le_of_eq' ((big_oct fun b => ind (decide (b.take 32 = z))).trans
    (iid_take (PF.unifNat_mass (by decide)) (by decide) fun b => ind (decide (b = z))))) (oct_point 32 z)
  drop z := Rat.le_trans (le_of_eq' ((big_oct fun b => ind (decide (b.drop 32 = z))).trans (oct_drop fun b => ind (decide (b = z))))) (oct_point 32 z)
end Threshold.Moulin.Ora.Rt
