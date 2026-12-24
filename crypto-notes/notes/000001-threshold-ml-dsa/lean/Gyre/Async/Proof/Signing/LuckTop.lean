import Gyre.Async.Proof.Signing.LuckAgree
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
variable {L : Type} [Field L] [Algebra Fq L] {τ τ' : Tb L}

theorem eq_of_take {α : Type} {l l' : List α} (hl : l'.length = l.length) (h : l'.take l.length = l.take l.length) : l' = l := by
  rwa [List.take_length, ← hl, List.take_length] at h
def SameD (τ τ' : Tb L) (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L))))
    (v : List (V L)) : Prop :=
  τ' (zD s i prev N ro) = τ (zD s i prev N ro) ∧ τ' (oD s i prev N ro) = τ (oD s i prev N ro) ∧ (v.length ≤ 56 →
    (∀ b, 2 * b + 2 < v.length →
      τ' (rD s i prev N ro (v.take (2 * b + 2))) = τ (rD s i prev N ro (v.take (2 * b + 2)))) ∧
    τ' (lD s i prev N ro v) = τ (lD s i prev N ro v))
theorem sameD_off (h : ∀ s i n y, τ' (.deal s i n y) = τ (.deal s i n y)) (s i prev N ro v) : SameD τ τ' s i prev N ro v :=
  ⟨h .., h .., fun _ => ⟨fun _ _ => h .., h ..⟩⟩
theorem sameD_upto (ho : OffBy isD τ τ') {s i prev N ro v} (h : ∀ y ∈ upto preD (topD (s, i, prev, N, ro, v)), τ' y = τ y) :
    SameD τ τ' s i prev N ro v := by
  simp only [upto_topD, List.forall_mem_cons] at h
  refine ⟨h.1, h.2.1, fun hv => ?_⟩
  rw [if_pos hv] at h
  exact ⟨fun b hb => tail_rnd (rp := rD s i prev N ro) (j := b + 1) (fun _ h => h.2.trans (by omega)) ho
    (fun y hy => h.2.2 y (List.mem_of_mem_take hy)) hb b.lt_succ_self,
    tail_last (lp := lD s i prev N ro) (fun _ h => h.2.trans (by omega)) ho h.2.2⟩
end Gyre.Async.Base.Luck
