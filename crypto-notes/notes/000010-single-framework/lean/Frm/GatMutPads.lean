import Frm.GatMutIdeal
import Frm.PadsAll
namespace Frm.Mut
open Skel Lean.Grind Frm.Lss Frm.Sum
variable {Pt R K L : Type} [Field K]

/-- The sum among W that opens record 0. -/
def plainSum (lab : L) (W : List Pt) : GReq Pt L K K := ⟨⟨lab, W, [0], fun v => v 0⟩, [], false⟩
def weight (S : Par Pt R K) (co : List Pt → Pt × R → K) (W : List Pt) (i : Pt) : K :=
  ksum (S.rows i) fun k => co W (i, k) * S.ell (S.com i) k
variable {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt K K}
theorem row_zero (c : Nat) (k : R) : S.row c (0 : K) (fun _ => 0) k = 0 := by
  simp only [Par.row, smul_zero, msum_zero, madd_zero]
theorem some_weight (hS : S.Hides B.cor) {W : List Pt} {c : Nat} (hc : ∀ j ∈ W, S.com j = c) (h : S.Recovers c (allRows S W) (co W)) :
    ∃ i ∈ W, B.cor i = false ∧ weight S co W i ≠ 0 := by
  refine Classical.byContradiction fun no => Field.zero_ne_one (α := K) ?_
  rw [← h.row (1 : K) fun j => 0 + Mod.smul (S.κ c j) 1, allRows, msum_flat]
  refine (msum_zero (K := K) W).symm.trans (msum_congr fun i m => ?_)
  have e : weight S co W i = 0 := by
    cases o : B.cor i with
    | false => exact Classical.byContradiction fun x => no ⟨i, m, o, x⟩
    | true => exact (ksum_congr fun k hk => by rw [hS i o k hk]; grind).trans (msum_zero (K := K) _)
  rw [msum_map]
  refine e.symm.trans ?_
  show msum K _ _ = _
  refine msum_congr (K := K) fun k _ => ?_
  rw [← row_ell, row_zero, hc i m]
  show _ = co W (i, k) * (0 + S.ell c k * 1)
  grind
/-- Activate party i and return its message divided by c, or 0 if there is none. -/
def firstMsg {A C : Type} (i : Pt) (r : GReq Pt L K K) (c : K) :
    Prog ((Dlv Pt R L K K ⊕ (Pt × GReq Pt L K K)) ⊕ A) ((Bool ⊕ Option K) ⊕ C) K :=
  .ask (.inl (.inr (i, r))) fun a => .ret (match a with | .inl (.inr (some m)) => c⁻¹ * m | _ => 0)

end Frm.Mut
