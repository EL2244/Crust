import Model.PF2.Gen
namespace E2E.AW
open Skel Skel.Prog Skel.Dist Classical
variable {U P X Q A α β : Type}

def Pres (D : Dist U) (t : U → U) : Prop := ∀ G, D.E (fun u => G (t u)) = D.E G

theorem E_split (D : Dist U) (k : U → Dist β) : ∃ cov : List β, ∀ (w : U → Rat) (F : U → β → Rat),
    D.E (fun u => w u * (k u).E (F u)) = Skel.lsum cov fun y => D.E fun u => w u * (k u).pmf y * F u y := by
  obtain ⟨cov, hn, hc⟩ := exists_cover (D.atoms.flatMap fun x => (k x.1).atoms.map Prod.fst)
  refine ⟨cov, fun w F => ?_⟩
  rw [← E_lsum]
  refine E_congr_supp fun u ⟨a, ha, _⟩ => ?_
  rw [(k u).E_eq_sum_pmf hn fun y ⟨b, hb, _⟩ => hc y (List.mem_flatMap.2 ⟨_, ha, List.mem_map.2 ⟨_, hb, rfl⟩⟩), ← Skel.lsum_mul_left]
  exact Skel.lsum_congr fun _ _ => (Rat.mul_assoc _ _ _).symm

end E2E.AW
