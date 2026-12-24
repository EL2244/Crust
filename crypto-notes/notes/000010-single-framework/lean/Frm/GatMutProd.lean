import Frm.GatMutLayer
namespace Frm.Mut
open Lean.Grind Frm.Lss Frm.Sum

variable {Pt R K L : Type} [Field K]
/-- The sum among W that opens the product of records 0 and 1. -/
def prodSum (lab : L) (W : List Pt) : GReq Pt L K K := ⟨⟨lab, W, [0, 1], fun v => v 0 * v 1⟩, [], false⟩
abbrev pw (x : K) : Nat → K × K := fun g => (x, if g = 0 then x else 0)
variable (cor : Pt → Bool) (W : List Pt)
abbrev qb (cor : Pt → Bool) : BoxPar Pt K K := ⟨cor, fun _ => False, fun _ _ => True, 0⟩
variable (S : Par Pt R K) (co : List Pt → Pt × R → K)
variable {cor W S co}
theorem weights_sum (hS : S.Hides cor) {c : Nat} (hc : ∀ j ∈ W, S.com j = c) (h : S.Recovers c (allRows S W) (co W)) :
    msum K (W.filter fun i => !cor i) (weight S co W) = 1 := by
  have e : msum K W (weight S co W) = 1 := by
    rw [← h.row (1 : K) fun j => 0 + Mod.smul (S.κ c j) 1, allRows, msum_flat]
    refine msum_congr fun i m => ?_
    rw [msum_map]
    refine msum_congr (K := K) fun k _ => ?_
    rw [← row_ell, row_zero, hc i m]
    show _ = co W (i, k) * (0 + S.ell c k * 1)
    grind
  rw [← e, msum_split (K := K) W cor, msum_congr (K := K) (l := W.filter cor) (f := weight S co W) (g := fun _ => 0) fun i m =>
    (ksum_congr fun k hk => by rw [hS i (List.mem_filter.1 m).2 k hk]; grind).trans (msum_zero (K := K) _), msum_zero, madd_zero]

end Frm.Mut
