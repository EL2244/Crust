import Sylvanite.Proof.Math.Tokens.SuiteKind
import Sylvanite.Proof.HeadlineLeak
import Sylvanite.Proof.Math.Quantum.QSuites
import Sylvanite.Proof.Impl.Tokens.ClosedServers
import Sylvanite.Proof.Impl.Tokens.ClosedFree
import Sylvanite.Proof.Impl.Tokens.LeakLaws
/-! Steps towards the claims of Challenge/Tokens.lean, which states their limits. -/
open ENNReal
namespace Sylvanite.Headline
open Final Suites Impl Impl.Tok Tok
set_option maxRecDepth 8000

section
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p))
  [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] (k : Kind) (x : Numbers)

/-- As `Tok.Classical`, without `link`. -/
def LeakTokens : Prop :=
  let Γ := D.specL.play D.good Rom
  Matches k D.specL ∧ ForgesOprf Γ D.specL k ∧ SpentOnce Γ D.specL k ∧
  Unforgeable (Z := C.suite _) D.specL k x Γ (D.setup fun _ _ => pure (Data.emptyTag, [])) D.redL.own ∧
  Ungated (freePlay D.specL Rom) D.specL k (2 ^ 14) (fun n => x.client n.start) (fun r _ => r / 2 ^ x.e) ∧
  MacTerms D.specL Rom k MacRom.roMac fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits)

variable {D k x} (l : Laws D.specL (2 ^ 31)) (m : Matches k D.specL) (e : Impl.Tok.Gate.Each D.specL MacRom.wZero 0)
include l m e

private theorem leaking (s : D.SecureL (D.specL.play D.good Rom) x) (v : D.VerifiableL (D.specL.play D.good Rom) x) :
    LeakTokens D k x :=
  ⟨m, forgesOprf .rom l m _, spentOnce .rom l m _, unforgeable l m s,
    ungated .rom l (unlinkable .rom l m (.rom s v) D.good), macTerms_rom e⟩

end

protected theorem _root_.Sylvanite.SuiteId.tokLawsL (s : SuiteId) (hv : s.verifiable) : Laws s.D.specL (2 ^ 31) :=
  s.data ▸ leak_laws (T := s.setting) (plain_laws s.clientLaws)
protected theorem _root_.Sylvanite.SuiteId.tokFitsL (s : SuiteId) (hv : s.verifiable) : Matches s.kind s.D.specL :=
  s.data ▸ leak_matches (T := s.setting) (plain_matches s.setting (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide)
    (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> rfl) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel)) (s.leak_results hv).1
protected theorem _root_.Sylvanite.SuiteId.tokQuietL (s : SuiteId) (hv : s.verifiable) : Impl.Tok.Gate.Each s.D.specL MacRom.wZero 0 := s.data ▸ Gate.quiet s.setting _

protected theorem _root_.Sylvanite.SuiteId.leak_tokens (s : SuiteId) (hv : s.verifiable) : LeakTokens s.D s.kind s.traced :=
  leaking (D := s.D) (s.tokLawsL hv) (s.tokFitsL hv) (s.tokQuietL hv) s.leakSpec (s.leak_verifiable hv).1

end Sylvanite.Headline
