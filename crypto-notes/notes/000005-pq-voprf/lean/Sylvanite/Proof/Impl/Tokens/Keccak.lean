import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Spec.Tokens.Keccak
/-! The claims of Spec/Tokens/Keccak.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok.Keccak
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Sylvanite.Tok.Whole Final.Model Final.Scheme Code Served Engine

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8)

/-- What the drivers give for each hash function. -/
structure Points : Prop where
  holds : ∀ O h, @Holds O h id D.spec
  refines : ∀ O h, @ApiRefines O h id D.spec

variable {D id} (t : Points D id) {k : Kind} {M : Model Bytes (Bridge.RB Bytes Block)}
include t

section
variable {σ} {i : PMF σ} {st} {O} (h : Hashing O) (hM : (M.re i st).Fixed O)
include hM

omit t in
theorem served_eq {T K St Sk E Leak : Type} {I : scheme.Scheme T K St Sk E} {code} {S S' : Scheme Bytes (Bridge.RB Bytes Block) Leak}
    {hold : Holding S Sk E} (run : ∃ ρ : Runs I code S O, hold.Runs ρ) (ref : S.Refines S' O) {G : Foreign Sk E}
    (hF : G.True I) (home) (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) :
    Served.ledger (M := M.re i st) I hold k G home A = S'.real (M := M.re i st)
      (Prod.snd <$> wrap (M := M) (namedServers S' k home) (naming (relayed k G A)) {}) := by
  obtain ⟨ρ, g⟩ := run
  rw [served_named (M := M.re i st) hM g hF, namedLedger, named_congr (S' := S') ref.consts.2.2.2.2, named_re, wrap_re,
    relayed_re, naming_re]
  exact ref.real hM _

theorem plain_eq (tw home A) : Served.ledger (M := M.re i st) (withTables Impl.Scheme.plain) (holdPlain id tw D.spec).left k .tables home A =
    (D.spec.mapLeak noAttempt).real (M := M.re i st)
      (Prod.snd <$> wrap (M := M) (namedServers (D.spec.mapLeak noAttempt) k home) (naming (relayed k .tables A)) {}) :=
  served_eq h hM ((t.holds O h tw O).elim fun _ g => ⟨_, left_runs g⟩) (t.refines O h tw).some tables_true home A
end

omit t in
/-- A model with one function remembers its answers. -/
def fixedMemory {Q R} {M : Model Q R} {H} (h : M.Fixed H) : Tok.Memory M where
  knows _ q r := r = H q
  mono _ _ _ _ _ _ e := e
  learns q s o ho := by rw [h q s] at ho; cases (PMF.mem_support_pure_iff _ _).1 ho; rfl
  same q r s e o ho := by rw [h q s] at ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact e.symm

theorem onceAlways {n} (l : Tok.Laws (D.spec.mapLeak noAttempt) n) (m : Tok.Matches k (D.spec.mapLeak noAttempt)) :
    OnceAlways D id k := by
  intro O h N hN tw home S
  have key : ∀ B : N.Adv NQ (NQ.Ans (Option Bool)) Unit, Pr (S.real (Prod.snd <$> wrap (namedServers S k home) B {}))
      Ledger.Twice ≤ S.real (collides S k home B) true := fun B => by
    classical
    have := named_spent_once S (fixedMemory hN) l.verify m.kind home B
    rw [collAdv, ← real_true] at this
    exact this.trans_eq (by unfold collides; congr!)
  exact fun A => (congrArg (Pr · _) (plain_eq (M := N) (i := N.init) (st := N.step) t h hN tw home A)).trans_le (key _)

end Sylvanite.Impl.Tok.Keccak
