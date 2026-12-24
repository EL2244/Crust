import Frm.GatMutPads
namespace Frm.Mut
open Skel Comp Lean.Grind Frm.Lss Frm.Sum
variable {Pt R K L : Type} [Field K]

/-- The pads of padsAll for the request r, given out for every request. -/
noncomputable def samePads (cor : Pt → Bool) (d : Dist K) (r : GReq Pt L K K) : Res (Pt × GReq Pt L K K) K (Naming Pt L K K) Unit :=
  { padsAll K cor d with hon := fun s q => (padsAll K cor d).hon s (q.1, r) }
/-- The sum among W that opens the zero map on record 0. -/
def zeroSum (lab : L) (W : List Pt) : GReq Pt L K K := ⟨⟨lab, W, [0], fun _ => 0⟩, [], false⟩
/-- Activate party i for two requests and divide the difference of its messages by c. -/
def twoMsgs {A C : Type} (i : Pt) (r r' : GReq Pt L K K) (c : K) :
    Prog ((Dlv Pt R L K K ⊕ (Pt × GReq Pt L K K)) ⊕ A) ((Bool ⊕ Option K) ⊕ C) K :=
  .ask (.inl (.inr (i, r))) fun a => .ask (.inl (.inr (i, r'))) fun a' => .ret (match a, a' with
    | .inl (.inr (some m)), .inl (.inr (some m')) => c⁻¹ * (m - m') | _, _ => 0)
variable {S : Par Pt R K} {co : List Pt → Pt × R → K} {lab : L} {W : List Pt}
theorem sums_ne : zeroSum (Pt := Pt) (K := K) lab W ≠ plainSum lab W := fun e =>
  Field.zero_ne_one (α := K) (congrFun (congrArg (·.r.fn) e) fun _ => 1)
theorem piece_zero (i : Pt) (y : Nat → R → K) : piece S co W i (S.ent i (zeroSum lab W).r y) = 0 :=
  (msum_congr fun k hk => by simp only [Par.ent, zeroSum, hk, if_true, smul_zero]).trans (msum_zero (K := K) _)

end Frm.Mut
