import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Time
import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Claims.Lists
import Sylvanite.Spec.Sponge.SharpClaims
import Sylvanite.Spec.Code.Final.Perm
import Sylvanite.Spec.Traced.Final.QRedClaims
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineKeccak
import Sylvanite.Proof.Impl.ReduceSharpSuites
import Sylvanite.Proof.Impl.ReduceSpongeSharp
import Sylvanite.Proof.HeadlineQLists
import Sylvanite.Proof.HeadlineQRed
import Sylvanite.Proof.HeadlineUcQRed
import Sylvanite.Proof.HeadlineQTraced
/-!
The cost of the reductions (Spec/Cost).

Conditions and limits.
- Steps are bounded, memory is not. The bounds hold at a larger count T and within limits on the adversary's calls and
  strings. Over Keccak-f, `d` bounds the blocks of hash inputs.
- The timed reductions, for each key one against the PRF and one against Module-LWE for each column of the public matrices,
  run under a driver written in Lean and are not the programs of Rom.lean.
- The steps of the adversary are counted as it announces them.
- For passwords the adversary comes with a program that draws the password itself. The reductions draw only uniform words if
  that program does, and then the distributions of passwords are dyadic.
- No bound on steps is given with traces or for the simulators of the ideal worlds.
- In the QROM queries, tables and operations are counted, and one operation may scan a list. Classical work, gates and time
  are not counted.
-/
namespace Sylvanite.Claim
open Final Impl Code Cost Aeneas.Std sylvanite_core ENNReal
set_option maxRecDepth 8000

open Model Scheme Quantum Seeding Bridge QPrf in
private theorem onLists {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) (T : Setting C N) (M) :
    OnLists U T M K₁ K₂ where
  uses κ₁ κ₂ _ _ _ _ _ _ h m := ⟨(Headline.q_red_runs κ₁ κ₂ h m).1, fun A mat => ⟨h.start A mat, h.quiet A mat⟩,
    fun k => ⟨(h.queries k).mono_weight (by rintro (((o | _) | _) | _) <;> first | exact le_rfl | (cases o <;> exact le_rfl)),
      (h.ops k).mono_weight (by rintro (((o | _) | _) | _) <;> first | exact le_rfl | (cases o <;> exact le_rfl)),
      (h.meas k).mono_weight (by rintro (((_ | _) | _) | _) <;> exact le_rfl), h.syms k⟩⟩
  frugal κ₁ κ₂ _ _ _ _ _ _ _ _ _ h m := Headline.q_lists_prf fun k L => (Headline.q_lists_runs κ₁ κ₂ (h.counts k) m L).1
  stops _ _ _ κ₁ κ₂ _ _ _ _ _ _ _ _ _ h _ two m :=
    Headline.q_lists_prf fun k _ => (Headline.q_lists_runs_prf κ₁ κ₂ (h.counts two m k) ..).1
  table _ h := Headline.q_lists_table h
  runs κ₁ κ₂ _ _ _ _ _ h m L := (Headline.q_lists_runs κ₁ κ₂ h m L).2
  searches κ₁ κ₂ _ _ a _ b m₁ m₂ L := (Headline.uc_red_runs κ₁ κ₂ a b m₁ m₂ L).2

open Suites in
/-- In the ROM and over a random permutation, bounds of the form of `omu` and `prf` hold with reductions built from Rust
programs (code/reduce) under a driver written in Lean, each of which returns within the steps of the adversary plus an
overhead. In the QROM, the counts in `qomu` and `qprf` bound the PRF queries, tables and operations of the programs whose
advantages appear in the bounds, and what computing the traces of `traced` adds to them is bounded.
About: source. Model: ROM, Keccak-f, QROM. -/
theorem time (s : SuiteId) : let S := s.row; let id := S.rust.id
    -- random oracle, at two sets of step costs
    (∀ twice h r, r = S.rates ∨ r = S.rates.long → S.D.Sharp r id s.conf noAttempt (S.game twice h) S.plain) ∧
    -- random permutation
    (∀ twice (d : Usize), 2 ^ 15 ≤ d.val → 136 * d.val < 2 ^ 30 →
      Data.SharpP S.rates.long d S.D id s.conf noAttempt (permPlay S.D id twice) S.plain) ∧
    -- quantum random oracle; operations and hash calls added by computing the traces
    ∀ (M : Quantum.Reg Bytes) pk, (∀ K₁ K₂ [LinearOrder K₁] [LinearOrder K₂], OnLists (s.q.thin pk) s.q.T M K₁ K₂) ∧
      ∀ [Leak.Dict] cx, S.Loads cx →
        QBriskT cx S.lo S.hi (2 ^ 20) M (s.q.thin pk) S.P S.D.forgerL ∧ QAddsT cx S.lo S.hi (2 ^ 20) M S.P := by
  rw [show s.conf = confOf s.gauss s.gaussBits by cases s <;> rfl]
  exact ⟨fun t h _ r => (congrArg (s.D.Sharp _ _ _ noAttempt · _)
      (apiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) t h)).mpr (s.sharpRates r _),
    fun t d a b => (s.sharpRates (.inr rfl) _).imp fun _ h => ⟨h.1, Sharp.perm b (carries s.fits s.proofFits s.small
      s.lazyFits s.lazySizes (by cases s <;> decide) _ _ a fun π => @SuiteId.code _ (Hashing.perm π) s _ t)
      (exactPrice_le (by cases s <;> decide)) (fun _ _ _ _ => le_rfl) h.2⟩,
    fun M pk => ⟨fun _ _ _ _ => onLists .., fun [_] _ e => ⟨s.q_final_ops e pk M, s.q_final_adds e M⟩⟩⟩

end Sylvanite.Claim
