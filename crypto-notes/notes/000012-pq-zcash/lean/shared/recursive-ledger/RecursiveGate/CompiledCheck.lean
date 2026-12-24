import RecursiveGate.KeyedFileCheck
import RecursiveGate.RootCheck
import RecursiveGate.KeyRegistry
/-! The compiled Check of the files that the key hashes gives a run that the registry of these files accepts. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep LedgerRules.BackendDecider LedgerRules.ChainCircuits LedgerRules.RecursiveRows
variable {key : W4} {k : ByteArray} {S : Array LedgerRules.BackendDecider.Sp} {kids : ℕ → List (List ℕ)} (t : okR key k S kids = true) {g : Rgy} {i r top one many : ℕ} {B : TowerProofs.Log Wi TowerProofs.ChildLayoutSteps.Cell}
local notation "R" => rgOf key k S kids
theorem vfS_eq (h V) : vfS key k S h V = Vf h (R) V := rfl
include t
/-- any listed id is fine; a narrow one has its verifier -/
theorem fine {s} (m : s ∈ S) : Fine (R) s.id ∧ (s.wide = false → ∀ rk, (vr key k S s.id rk).Ok (R) s.id) := by
  obtain ⟨-, b, c, -⟩ := okB_id (okR_b t) m
  refine ⟨⟨⟨ids_mem.2 ⟨s, m, rfl⟩, c.2.1, c.2.2.1⟩, okB_k (okR_b t), b.1, fun j _ => b.2.1 j⟩, fun n rk => ?_⟩
  obtain ⟨-, -, -, N, q, f, e, -⟩ := okR_root t m n
  have := narrow_ok q f (okB_k (okR_b t)) (kf2 (keys (encW key) (spOf s.e).dm rk)) (s.e[6]! / 2 ^ 32)
  rw [e, show N.nb = s.e[0]! from congrArg (·.nb) e] at this
  rw [vr, show rowOf S s.id = s from spec_mem (regOk_sp (okB_sp (okR_b t)).1).2.2.2 m]; exact this
theorem top_ok (b : topB key S g i r = true) : Top (R) (vr key k S) g i ∧ 128 < g.n ∧ g.n ≤ 256 := by
  simp only [topB, Bool.and_eq_true, decide_eq_true_eq, Array.any_eq_true', Bool.not_eq_true'] at b
  obtain ⟨⟨⟨s, m, rfl⟩, n⟩, a, c, d, e, -⟩ := b
  rw [show rowOf S s.id = s from spec_mem (regOk_sp (okB_sp (okR_b t)).1).2.2.2 m] at n
  exact ⟨⟨(fine t m).1, (fine t m).2 n, a, c, by omega⟩, d, e⟩
variable (b : rootB key k S top one many = true) {o : LedgerRules.Ops W4} {blk : Bool} {s e : List UInt8}
include b
/-- any oracle h -/
theorem checkT_ok {h} : let g := rgy key k S top one; let V := vr key k S; checkT key k S one many h o g (tab3 top one many V g.rk) blk s e = true → ∃ a ws, parse s = some (a, ws) ∧ form o g blk a ws e = true ∧
    ∀ B, (∀ x ∈ calls h (R) V e o g one many blk a ws, Has h B x) → let n := name h (R) V e o g one many blk a ws; n.id = idH g one many blk ws ∧ (R).Acc B n ∧ (R).Tru n := fun c => by
  simp only [rootB, Bool.and_eq_true] at b
  rw [checkT, look3_eq] at c
  exact check_ok (List.forall_mem_cons.2 ⟨(top_ok t b.1.1.1).1, List.forall_mem_cons.2 ⟨(top_ok t b.1.1.2).1, List.forall_mem_singleton.2 (top_ok t b.1.2).1⟩⟩) c
/-- real BLAKE3 -/
theorem Check_ok (c : Check key k S top one many o blk s e = true) : let g := rgy key k S top one; let V := vr key k S; let h := xof realC; ∃ a ws, parse s = some (a, ws) ∧ form o g blk a ws e = true ∧
    ∀ B, (∀ x ∈ calls h (R) V e o g one many blk a ws, B (wi x, xo realC (wi x))) → let n := name h (R) V e o g one many blk a ws; n.id = idH g one many blk ws ∧ (R).Acc B n ∧ (R).Tru n :=
  checkT_ok t b (by rwa [Check, cF_eq] at c)
omit t in
/-- the block form is nodeR on any pack that opens to the statement -/
theorem Check_node {P p} (q : parse s = some (anc o p, opens o P p)) (u : p.all (·.2.2 == anc o p) = true) :
    Check key k S top one many o true s e = nodeR o P (rgy key k S top one) true e (vfS key k S (xof realC) (vr key k S)) p := by
  simp only [rootB, topB, Bool.and_eq_true, decide_eq_true_eq] at b
  rw [Check, checkT, look3_eq, cF_eq, check, q, Option.any_some, checkW, digest_eq ⟨b.1.1.1.2.2.2.1, b.1.1.1.2.2.2.2.1⟩, nodeR, u]; rfl
#print axioms Check_ok
#print axioms Check_node
end RecursiveGate.RootCheck
