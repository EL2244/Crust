import Proof.Dsa.Routines
import Proof.Dsa.C.State
/-! # The C functions that are proved separately from their callers occur in the text of each target -/
namespace PQ.Dsa
open Top NistP.Edge

def extends_ (P Q : Program) : Bool := Q.funcs.all (fun x => P.funcs.lookup x.1 == some x.2) && Q.data.zipIdx.all fun x => P.data[x.2]? == some x.1

theorem Build.apart {B : Build} {P : Program} {f a64 s} (h : (extends_ P C.plain && extends_ P (C.msgFor f) && (P.funcs.lookup f).isNone) = true)
    (one : (f, Family.absorbs a64 s 17) ∈ B.pool)
    (quiet : ∀ {X}, Tame X [f] [] → ∀ e ∈ [("message_state", ([] : List Nat))], Quiet (C.msgFor f) X e.1 e.2 [f]) : B.Apart P := by
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  refine ⟨.of_check h.1.1, fun g like => ?_⟩
  have o : ∀ (w : B.World) n, 1 ≤ n → n ≤ 12 → Obeys w.X f (@C.one w.π a64 s n) ∧ Shows w.Λ f (@C.one w.π a64 s n) := fun w n a b => letI := w.π
    w.ok _ _ (.pool (e := (f, .one a64 17 n, s)) (List.mem_flatMap.2 ⟨_, one, List.mem_map.2 ⟨(.one a64 17 n, s),
      List.mem_map.2 ⟨n, by simp only [Keccak.counts, List.mem_cons]; omega, rfl⟩, rfl⟩⟩))
  exact (C.message_only (.of_check h.1.2) h.2 quiet (fun w n a b => (o w n a b).1) g like).follow fun w => letI := w.π
    C.follows (fun n a b => (o w n a b).1) fun n a b => (o w n a b).2

end PQ.Dsa
