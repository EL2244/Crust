import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Leak.Code.Keys
import Sylvanite.Proof.Leak.Code.Client
import Sylvanite.Proof.Leak.Code.Serve
import Sylvanite.Proof.Leak.Code.TailA
import Sylvanite.Proof.Leak.Code.TailB
import Sylvanite.Proof.Leak.Code.Api
import Sylvanite.Proof.Leak.Code.Split
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Impl.Api
/-! In each suite, the code declassifies what Spec/Leak says. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Nizk Consts Suites

theorem coreShows (E : Env) {L : E.N.Shows} (hL : L.Ok) (hN : NizkShows E.nz L) : CoreShows E L :=
  ⟨generateShows E hN hL, loadSkShows E, loadEkShows E, blindShows E hL hN, finalizeShows E,
    evaluateShows E, verifyShows E⟩

/-- The code of suite `s` refines the specification and shows its leakage. -/
def Shows (s : params.Suite) {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ cx.s = s ∧ ∃ (wf : Ctx.WF cx C) (L : Link wf h f),
    L.env.Refines ∧ CoreShows L.env (shows C.hashes c k) ∧ ApiShows cx ∧ num(digestWords) < P.N

theorem shows_of {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
    [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)] {c : ClientCfg P (Kx e β)}
    {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (hnew : params_ctx.Ctx.new s ⦃ cx => cx.s = s ∧ Ctx.WF cx C ⦄) (ha : ClAgrees s c)
    (hs : clWords c ≤ 2 ^ 20 ∧ c.nCoins * 256 ≤ 17 * C.B) (hp : PkAgrees s suites.COS_T k)
    (ok : PkLinkOk C k) (a : Api.Refines s n) (hN : num(digestWords) < P.N) : Shows s C h f := by
  obtain ⟨cx, e, rfl, wf⟩ := WP.spec_imp_exists hnew
  let L := nizkLink wf h f ha hs.1 hs.2 (keyVerifyOk wf h f hp ok) (keyProveOk wf h f hp ok)
  exact ⟨cx, e, rfl, wf, L, L.env.refines, coreShows L.env (shows_ok C.hashes c k)
    ⟨client_prove_dec wf ha h f hs.2, keyProveShows wf h f hp ok⟩, apiShows_of a e, hN⟩

protected theorem _root_.Sylvanite.SuiteId.codeShows (s : SuiteId) : Shows s.rust s.C s.fits s.proofFits :=
  shows_of s.new s.clAgrees s.clSize s.pkAgrees s.pkLinkOk s.api (by cases s <;> decide)

end Sylvanite.LeakCode
