import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.NizkKeyNormForge
import Sylvanite.Witness.NizkKeyChecks
/-! Clients whose key verifier skips the test on the norm of `z` accept a key without a witness. -/
namespace Sylvanite.Witness.Cheat
open Nizk Suites Final
set_option maxRecDepth 8000

/-- The key verifier without the test on the norm of `z`. -/
noncomputable def keyNoNorm {P : Params} (C : Consts P) (k : KeyCfg P) : KeyVerifier C k :=
  fun A => whole (widthOnly k C.hashes A).iop

open Classical in
theorem qbound_widthOnly {P : Params} {H : Hashes P} {k : KeyCfg P} (s : KeySmall k) (A pk W) :
    (forger (widthOnly k H A).iop pk W).QBound (2 ^ 33) := by
  refine (qbound_forger _).mono ?_
  change 2 * 2 ^ k.logD + 2 * 3 + 2 ^ 32 + 1 ≤ _
  have := Nat.pow_le_pow_right two_pos s.logD
  omega

theorem KeyReady.noNorm {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {T : Setting C (proofs C.hashes c k)}
    (r : KeyReady T) {col v} (h : Wraps k.toKeyLayout v)
    (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨longKey col v, A⟩ ∧ T.Good w) :
    KeyTaken T (keyNoNorm C k) :=
  keyTaken r.W r.fits r.proofFits r.small r.toA r.card
    (keyNorm_forges r.key.ok.choose_spec r.key.g r.key.n r.key.l col h _ ·)
    (fun _ => qbound_widthOnly r.key ..) hm

/-- The long entry of the key, as head and tail, and the bounds `a`, `b`, `d` of `longKey_noWitness`. -/
@[reducible] protected def _root_.Sylvanite.SuiteId.longEntry : SuiteId → (ℤ × List ℤ) × ℤ × ℤ × ℤ
  | .P192T => ((num(longX_P192T), [num(longY_P192T)]), num(rootV_P192T), num(rootK_P192T), num(longD_P192T))
  | .V192 => ((num(longX_V192), [num(longY_V192)]), num(rootV_V192), num(rootK_V192), num(longD_V192))
  | .V192T => ((num(longX_V192T), [num(longY_V192T)]), num(rootV_V192T), num(rootK_V192T), num(longD_V192T))
  | .B192 => ((num(longX_B192), [num(longY_B192)]), num(rootV_B192), num(rootK_B192), num(longD_B192))

protected theorem _root_.Sylvanite.SuiteId.wraps (s : SuiteId) :
    Wraps s.key.toKeyLayout (Neg.ofList s.P.N (s.longEntry.1.1 :: s.longEntry.1.2)) :=
  ⟨by cases s <;> decide +kernel, by simp only [Neg.nsq, coeff_ofList]; cases s <;> decide +kernel,
    by cases s <;> decide +kernel, by simp only [coeff_ofList]; cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.long_noWitness (s : SuiteId) (A) : ¬ ∃ w : s.P.PkWit,
    w.Encrypts ⟨longKey s.col (Neg.ofList s.P.N (s.longEntry.1.1 :: s.longEntry.1.2)), A⟩ ∧ s.priv.Good w := by
  have t : Neg.nsq s.P.t = if s.verifiable then num(t64Sq) else num(t256Sq) := by
    cases s; exacts [nsq_t256, nsq_t64, nsq_t64, nsq_t64]
  rw [ofList_cons]
  exact longKey_noWitness _ (a := s.longEntry.2.1) (b := s.longEntry.2.2.1) (d := s.longEntry.2.2.2)
    (by rw [t]; cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by rw [t]; simp only [Neg.nsq, coeff_ofList]; cases s <;> decide +kernel)
    (by cases s <;> decide) (by cases s <;> (erw [coeff_ofList]; decide +kernel)) A

protected theorem _root_.Sylvanite.SuiteId.keyNoNorm (s : SuiteId) : KeyTaken s.setting (keyNoNorm s.C s.key) :=
  s.keyReady.noNorm s.wraps s.long_noWitness

end Sylvanite.Witness.Cheat
