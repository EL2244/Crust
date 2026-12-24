import Sylvanite.Proof.Math.Tokens.SuiteKind
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Headline
import Sylvanite.Proof.Impl.Final.QClaims
import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.PrfSuites
import Sylvanite.Proof.Impl.Tokens.ClientSame
import Sylvanite.Proof.Impl.Tokens.ClientStore
import Sylvanite.Proof.Impl.Tokens.KindsApi
import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Proof.Impl.Tokens.VisitSuites
import Sylvanite.Proof.Impl.Tokens.ClosedServers
import Sylvanite.Proof.Impl.Tokens.ClosedFree
import Sylvanite.Proof.Impl.Tokens.Matches
/-! Steps towards the claims of Challenge/Tokens.lean, which states their limits. -/
open ENNReal
namespace Sylvanite.Headline
open Final Suites Impl Impl.Tok sylvanite_core
set_option maxRecDepth 8000

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {D : Data C N} [Nonempty (Fin (C.suite N).P.m)]
  {Leak : Type} {f : ℕ → Leak} {k : Tok.Kind} {x : Numbers} (l : Tok.Laws D.spec (2 ^ 31)) (m : Tok.Matches k D.spec)
  (e : Gate.Each D.spec Tok.MacRom.wZero 0)
include l m e

private theorem classical (s : D.Secure f ((D.spec.mapLeak f).play D.good Rom) x)
    (v : D.Verifiable f ((D.spec.mapLeak f).play D.good Rom) x) :
    Tok.Classical D f k x ((D.spec.mapLeak f).play D.good Rom) (Tok.freePlay (D.spec.mapLeak f) Rom) :=
  have l := l.mapLeak f
  have m := Matches.mapLeak m f
  have u := unlinkable .rom l m (.rom s v) D.good
  ⟨m, forgesOprf .rom l m _, unforgeable l m s, spentOnce .rom l m _, u, ungated .rom l u, macTerms_rom (Each.mapLeak e f)⟩

private theorem quantal {X w} (p : D.QPrivate (D.qplay f X) x w f)
    (v : D.QVerifiable (D.qplay f X) x w f) :
    Tok.Quantal D f k x (D.qplay f X) (Tok.freePlay (D.spec.mapLeak f) (Qrom X)) w :=
  have l := l.mapLeak f
  have m := Matches.mapLeak m f
  have u := unlinkable (.qrom ..) l m (.qrom p v) D.good
  ⟨forgesOprf (.qrom X) l m _, spentOnce (.qrom X) l m _, u, ungated (.qrom ..) l u, macTerms_qrom (Each.mapLeak e f) X⟩
end

/-! ### Without assumptions on the OPRF -/

theorem tokens_one_key {s g} (h : s + g ≤ 86400) : Tok.Keys.OneKey s g := one_key h
/-- Refills in the same period blind under the same key. -/
theorem tokens_same_key : Tok.Runs.SameKey := Cl.same_key
theorem tokens_show_once : Tok.Shared.ShowOnce := Cl.showOnce
theorem tokens_budget : Tok.Shared.Budget := Cl.budget
/-- The store accepts a nonce again only under a later expiry, through crashes and restarts. -/
theorem tokens_store : type_of% @spent_once := @spent_once
/-- The lengths in the table of types follow the formulas of `schemes` (Proof/Impl/Scheme); `kind_spec` ties the table to the Rust. -/
theorem tokens_kinds : type_of% @kinds_api := @kinds_api

protected theorem _root_.Sylvanite.SuiteId.tokLaws (s : SuiteId) (hv : s.verifiable) : Tok.Laws s.D.spec (2 ^ 31) :=
  s.data ▸ Tok.plain_laws (T := s.setting) s.clientLaws

protected theorem _root_.Sylvanite.SuiteId.tokQuiet (s : SuiteId) (hv : s.verifiable) : Gate.Each s.D.spec Tok.MacRom.wZero 0 := s.data ▸ Gate.quiet s.setting _

protected theorem _root_.Sylvanite.SuiteId.tokFits (s : SuiteId) (hv : s.verifiable) : Tok.Matches s.kind s.D.spec :=
  plain_matches s.setting (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> rfl) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.tokens_shipped (s : SuiteId) (hv : s.verifiable) : Ships s.D s.rust.id s.kind s.plain :=
  ships (s.host hv) (s.on hv)
    (classical (D := s.D) (s.tokLaws hv) (s.tokFits hv) (s.tokQuiet hv) (s.secure _) ((s.verifiable' hv) _))

/-- **Correctness.** Spec/Tokens/Trial.lean. -/
protected theorem _root_.Sylvanite.SuiteId.tokens_correct (s : SuiteId) (hv : s.verifiable) : Visits s.D s.rust.id s.kind (1 / 2 ^ (s.blindBits - 1)) :=
  (s.visits hv) (s.tokFits hv)

protected theorem _root_.Sylvanite.SuiteId.q_tokens_shipped (s : SuiteId) (hv : s.verifiable) (M) : QShips s.D s.rust.id s.kind s.plain M 12 :=
  qships (s.host hv) (s.on hv) (quantal (D := s.D) (s.tokLaws hv) (s.tokFits hv) (s.tokQuiet hv)
    (s.qprivate _ M) ((s.qverifiable hv) _ M))

protected theorem _root_.Sylvanite.SuiteId.tokens (s : SuiteId) (hv : s.verifiable) : Tok.Classical s.D id s.kind s.plain
    ((s.D.spec.mapLeak id).play s.D.good Rom) (Tok.freePlay (s.D.spec.mapLeak id) Rom) :=
  classical (D := s.D) (s.tokLaws hv) (s.tokFits hv) (s.tokQuiet hv) (s.secure _) (s.verifiable' hv _)

end Sylvanite.Headline
