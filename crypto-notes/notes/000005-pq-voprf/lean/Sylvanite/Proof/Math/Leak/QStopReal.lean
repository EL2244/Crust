import Sylvanite.Proof.Math.Leak.QStop
import Sylvanite.Proof.Math.Leak.QRedBase
import Sylvanite.Proof.Math.Quantum.SimMain
/-! The two searches and the thin simulator, with leakage. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrfL
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting Seeding Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {α : Type} {kept : Kept C N}

section
variable (κ : T.PrfKit) (ρ E Y c pub)

variable (L kept) in
/-- `run` is the search on `B` that stops at one of the first `m` queries or requests. -/
abbrev StopsL (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) (two : Bool) (m : ℕ+)
    (run : Run C N) : Prop :=
  (T.thin ρ E Y c pub).Realizes (fun Λ => afterK L T kept (standIn κ.π)
    (family T (standIn κ.π) (κ.X (u + 1)) (restFromL L T Λ B) two m)) run

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b cc cv : ℕ} (ho : OuterL L T b)
  (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv) (hy : KeyHyp L T kept)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (hU : (T.thin ρ E Y c pub).KeyHyp K)
include ho h hy hX hU

theorem sums_thin {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {qH qL u qU qE qF qV qS qN l : ℕ}
    (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN) (hL : Lite wLite B qL)
    (wl : qL + 2 ^ 11 * qE + 2 ^ 3 * (qF + qV) + 2 ^ 12 * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
    {two} {m : ℕ+} (hm : qE ≤ m) {r} (hr : StopsL L kept κ ρ E Y c pub u B two m r) :
    Sums L κ K u B l two m (hardSum P ((T.thin ρ E Y c pub).playWith r)) := by
  obtain ⟨_, _, -, -, -, hk, -⟩ := h.key
  obtain ⟨z, z1, hz⟩ := hy.step
  have li := lightFromL ho hB hL
  have n1 := Nat.mul_le_mul_right qS ho.cores.main.2
  have hl : qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN + 2 ^ 9 * (qE + 1) +
      2 * (qF + qV + P.nMain * qS) ≤ l := by omega
  have a1 : (u + 1) * z + (qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN + qE) + 256 ≤
      l + 2 ^ 43 * (u + 1) := by
    have := Nat.mul_le_mul_left (u + 1) z1
    rw [mul_comm (u + 1) (2 ^ 43)] at this
    generalize 2 ^ 43 * (u + 1) = y at *
    omega
  have f := fun Λ => family_lite (T := T) (d := standIn κ.π) (hX (u + 1)) (li Λ).lite (li Λ).eval (li Λ).value
    h.spread h.fold two m hm
  rw [Sums, ← restFromL_nil, sumP_eq]
  exact total_atK h hz (family_like (hX _) two m) (fun ks i => (f [] ks i).1) a1 (Thin.steps hU hr
    (fun Λ => afterK_bounded hz (fun ks i => (f Λ ks i).1) (family_sym (hX _) two m (li Λ).eval))
    (fun Λ => after_ideal (single_ideal (d := standIn κ.π) fun ks i => (f Λ ks i).2))
    (le_of_add_le_left a1) (counts_le hk.slots (Nat.add_le_add_right hl (2 ^ 43 * (u + 1)))).1
    (guess_few h hl two m))
end

theorem ops_tell {Q Λ Λ' : Type} {R : Q → Type} {M' : Model Q R} (ρ : Retell Q R Λ Λ') (w)
    {A : M'.Adv Srv (Srv.Ans Λ') α} {n} (h : Cost (TS.onOps w) A n) (s) :
    Cost (TS.onOps w) (ρ.tell s A) n := by
  have v : ∀ q, Cost (TS.onOps w) (srv (M := M') (Leak := Λ) q) 0 := fun _ => Cost.ask _
  refine (Cost.sim ?_ h _).map _
  rintro (x | q) t
  · exact ((Cost.ask _).map _).mono (by rcases x with _ | _ <;> exact le_rfl)
  cases q
  case value => exact (TS.ops_hon ..).bind (m := 0) fun _ => (v _).map _
  case check => exact (TS.ops_hon ..).bind (m := 0) fun _ => (v _).map _
  all_goals exact (v _).map _

end Sylvanite.Final.QPrfL
