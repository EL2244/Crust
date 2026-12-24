import Orc.Plant
/-! Laws of mass one. -/
namespace Problems.PF
open Skel Skel.Dist
theorem draws_mass {α : Type} {d : Dist α} (hd : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 :=
  prodF_mass _ (fun _ => hd) _
theorem unifT_mass {α : Type} [FinSum.FinT α] [Nonempty α] : (unifT α).mass = 1 := mass_unif univ_ne
theorem matLaw_mass : matLaw.mass = 1 := (mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)
theorem xaLaw_mass : xaLaw.mass = 1 := prodF_mass _ (fun _ => matLaw_mass) _
end Problems.PF
namespace MlDsa.Orc
open Skel
theorem padLaw_mass : padLaw.mass = 1 := prodF_mass _ (fun _ => iid_mass (octets_mass _) _) _
end MlDsa.Orc
