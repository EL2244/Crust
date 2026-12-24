import Model.AK.Count
import Model.AX.BudL
namespace E2E.AK
open Skel Skel.Prog Ct E2E.RO
variable {K : Kem1}

theorem Ct.kem_bud (cd : Codec) (t u : Nat) {c : OQ K → Nat} (hc : ∀ q, c q ≤ q.isTest * t + q.isUse * u) {T : AP K Bool} {n : Nat}
    (h : Budget (price 0 0 t u) T n) : Budget c (kemProgA cd T) n :=
  bud_map (Budget.via (c := fun q => match q with | .inl _ => 0 | .inr q => c q) (fun s q => by
    rcases q with (_ | _ | _) | q
    · trivial
    · trivial
    · exact fun _ _ => trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩)
    (run_bud (on := False) (M := 0) ⟨fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.zero_le _,
      fun _ _ _ => Nat.le_refl _, hc⟩ cd true T 0 n 0 _ sz0 False.elim h) _) _
theorem hopBudA (K : Kem1) : StmtBud K := fun cd T n =>
  ⟨fun h => ⟨AX.onL_call h, AX.onL_own h, kem_bud cd 1 0 (fun q => by omega) (cheaper (fun q => by simp only [price, calls]; omega) h)⟩,
    fun h => AX.onL_check h, fun h => kem_bud cd 0 1 (fun q => by omega) (cheaper (fun q => by simp only [price]; omega) h)⟩

end E2E.AK
