import LedgerRules.LeafRelations
import TowerProofs.LiftedTopKind
/-! The call of the top's lift is the model's H_it. -/
namespace CompiledCircuits
open TowerField Leaf TowerProofs TowerProofs.SlotProgramsModel TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL LedgerRules.ChainCircuits
theorem len_rounds : ∀ n s m, (_root_.BlakeCompression.rounds n s m).length = s.length
  | 0, _, _ => rfl
  | n + 1, s, m => (len_rounds n _ _).trans (by simp [_root_.BlakeCompression.round, _root_.BlakeCompression.g])
theorem hsh_real {k D A u : Dg} (h : Hsh Nt.RealB (pq k) (pq D) (pq A) (pq u)) : u = cmpC realC 64 10 k D A := by
  obtain ⟨o, e, h⟩ := h; obtain rfl : o = Rows.E (mkIn ..) := e
  simp only [pq, mkIn, out4, q2_add', dq, d2, List.getD_cons_zero, List.getD_cons_succ, lo_q2, hi_q2, Rows.E, Rows.D.l, Rows.D.of] at h
  rw [cmpC, realC, Leaf.cmp, _root_.BlakeCompression.compress, _root_.BlakeCompression.compressIV]
  generalize e : _root_.BlakeCompression.rounds 7 _ _ = s at h
  have l : s.length = 16 := e ▸ len_rounds ..
  rw [show _root_.BlakeCompression.rounds 7 _ _ = s from Eq.trans (by congr 1) e]
  match s, l with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    have x : ∀ a b c d : BitVec 32, ((a ++ b : K) ^^^ (c ++ d : K)) = (a ^^^ c) ++ (b ^^^ d) := fun _ _ _ _ => BitVec.xor_append
    simp only [RowChecker.unflat, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, x, Rows.D.mk.injEq] at h
    cases u; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
theorem hsh_it {I : Inst} {D A : W4} {u} (n : I.cv DomainTagNumber.it ≠ Z) (h : Hsh Nt.RealB (pq (I.cv DomainTagNumber.it)) (pq (encW D)) (pq (encW A)) (pq u)) : u = encW (I.o.H DomainTagNumber.it [D, A]) :=
  (hsh_real h).trans (congrArg encW (I.real.H DomainTagNumber.it [encW D, encW A] rfl (Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 n, rfl⟩))).symm
#print axioms hsh_it
end CompiledCircuits
