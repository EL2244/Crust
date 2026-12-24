import ListChild.OmTestCompiled
import ListChild.OmPolynomialExtensionTest
import ListChild.TiesValueLemmas
namespace CompiledCircuits.BinaryPolyTest
theorem primes_eq : primes = BinaryPolyCompare.PR := List.filter_congr fun n _ => by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.prime_def_lt']; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ => ⟨fun h m a b => (h m b).resolve_left (by omega), fun h m b => (Nat.lt_or_ge m 2).imp_right (h m · b)⟩
theorem nv_eq {M} (b op) (h) : nv (M := M) b op h = LedgerRules.ChainCircuits.ChildRowRelation.nv b op h := by
  induction h using Nat.strong_induction_on with
  | _ h ih => rw [nv, LedgerRules.ChainCircuits.ChildRowRelation.nv, show nd h = LedgerRules.ChainCircuits.ChildRowRelation.nd h by rw [nd, LedgerRules.ChainCircuits.ChildRowRelation.nd]]; exact dite_congr rfl (fun c => by have := ih _ c.2.1; have := ih _ c.2.2.1; simp only [show nd h = LedgerRules.ChainCircuits.ChildRowRelation.nd h by rw [nd, LedgerRules.ChainCircuits.ChildRowRelation.nd], *]) fun _ => rfl
theorem paired_eq : ∀ l, paired l = BinaryPolyCompare.paired l
  | [] | [_] => rfl
  | _ :: _ :: l => by rw [paired, BinaryPolyCompare.paired, paired_eq l]
theorem sp_eq (n) : @SP ⟨n, @BinaryPolyCompare.atm, LedgerRules.ChainCircuits.ChildRowRelation.nv⟩ = BinaryPolyCompare.SP := by delta SP BinaryPolyCompare.SP; krfl
theorem op_eq (n S) : @OP ⟨n, @BinaryPolyCompare.atm, LedgerRules.ChainCircuits.ChildRowRelation.nv⟩ S = BinaryPolyCompare.OP S := by delta OP BinaryPolyCompare.OP; krfl
theorem unf (P S) : @omG' P S = (512 ≤ P.n && paired (List.mergeSort (@OP P S + @SP P : Po) Nat.ble)) := by delta omG'; krfl
theorem omOk_eq (S) : omOk S = BinaryPolyCompare.omOk S := by
  rw [omOk, show @nv (ℕ → Po) = _ from funext₃ nv_eq, show (fun s i e => [prA.getD (32 * s + i) 0 ^ e] : ℕ → ℕ → ℕ → Po) = @BinaryPolyCompare.atm from funext₃ fun s i e => by rw [BinaryPolyCompare.atm, BinaryPolyCompare.PA, prA, primes_eq],
    unf, sp_eq, op_eq, paired_eq, primes_eq, BinaryPolyCompare.omOk]; generalize BinaryPolyCompare.OP S = x; generalize BinaryPolyCompare.SP = y; generalize BinaryPolyCompare.paired = z; generalize BinaryPolyCompare.PR = w; krfl
#print axioms omOk_eq
end CompiledCircuits.BinaryPolyTest
