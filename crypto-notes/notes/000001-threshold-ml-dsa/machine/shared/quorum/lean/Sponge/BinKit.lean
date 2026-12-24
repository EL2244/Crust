import Sponge.PermDef
import Small.BinKit
/-! The checks on the place of keccak_f. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

def apartFrom (k span : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | a, p :: l => (k ≤ a || a + p.1 ≤ k + span) && apartFrom k span (a + p.1) l
theorem apartFrom_at {k span : Nat} : ∀ {l : List (Nat × Nat)} {a j n v : Nat}, apartFrom k span a l = true → l[j]? = some (n, v) →
    k ≤ a + ((l.take j).map (·.1)).sum ∨ a + ((l.take j).map (·.1)).sum + n ≤ k + span
  | p :: l, a, 0, n, v, h, e => by
    cases e
    simp only [apartFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | p :: l, a, j + 1, n, v, h, e => by
    simp only [apartFrom, Bool.and_eq_true] at h
    have := apartFrom_at (j := j) h.2 e
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega
def Data.permOk (D : Data) (k : Nat) : Bool :=
  (D.tbl kf).any (fun i => i.at_ == k && 16 ≤ i.room && 1 ≤ i.cost && k < (D.parts.map (·.1)).sum) &&
  D.info.all (fun x => x.1 == kf || x.2.at_ != k) && apartFrom k D.T.span 0 D.parts
theorem Data.permOk_of {D : Data} {S : Source} {k : Nat} (look : S.H.lookup kf = some Kp.keccak_f) (h : D.permOk k = true) :
    D.PermOk S k := by
  simp only [Data.permOk, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨i, hi, h3⟩, h4⟩, h6⟩ := h
  refine ⟨look, ⟨i, hi, h3.1.1.1, h3.1.1.2, h3.1.2, (length_unpack D.parts).symm ▸ h3.2⟩, fun f i e n => ?_, fun j n v e => ?_⟩
  · exact (h4 _ (mem_of_lookup e)).resolve_left n
  · have := apartFrom_at h6 e
    simpa only [Nat.zero_add, Data.off] using this
end Small
