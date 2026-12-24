import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Lemmas.Math.Final.Via
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Lemmas.Math.Protocol.KeySuites
import Sylvanite.Spec.Lemmas.Math.Nizk.WireLink
/-! The facts about a suite on which the laws of `typed` rest, and the model in which it runs. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Consts Nizk
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

variable (C N) in
structure Setting where
  fits : C.Fits
  E : ProofBytes N
  wcl : N.cl.Proof → List Word
  hwcl : Function.Injective wcl
  Good : P.PkWit → Prop
  (cp cv cpk cvk wMax βMax : ℕ)
  Dcl : PMF (C.seeding N).CCl
  Dpk : PMF (C.seeding N).CPk
  ε : ℝ≥0∞
  faithful : (C.seeding N).Faithful Dcl Dpk ε
  supported : (C.seeding N).Supported
  detCl : ∀ st K w m r, (N.proveCl st K w m r).Det
  detPk : ∀ st A w m r, (N.provePk st A w m r).Det
  costCl : (C.suite N).cl.Costs cp cv
  costPk : (C.suite N).pk.Costs cpk cvk
  completeCl : (C.suite N).cl.Complete fun _ _ _ => True
  completePk : (C.suite N).pk.Complete (C.suite N).HonPk
  noWrap : P.NoWrap
  bounded : (C.suite N).Bounded wMax βMax
  determined : (C.suite N).KeyDetermined Good

namespace Setting
variable (T : Setting C N)

noncomputable def W : (C.suite N).Codec := C.codec N T.wcl T.E.w
noncomputable def β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R := Consts.bridge T.fits T.E

/-- The random oracle on strings, asked by strings and by typed queries. -/
noncomputable abbrev model : Model (TQ C N) (TR C N) :=
  romT T.β

/-- Keys and simulated requests are not cut. -/
structure Lens : Prop where
  pk : ∀ H seed a sk, ((C.seeding N).keyGen seed).val H = some (some (a, sk)) →
    cut (T.W.pk (sk.pk, sk.π)) = T.W.pk (sk.pk, sk.π)
  dummy : ∀ H ck t n r z, (n, some (r, z)) ∈ (((C.suite N).dummyBlind ck t).eval H).support →
    cut (T.W.req r) = T.W.req r

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

noncomputable def of (h : C.Fits) (f : ProofFits c k) (hc : c.Ok) {lam a} (hk : k.Ok lam a) {ε}
    (hf : (C.seeded c k).Faithful (C.coinsCl c k) (C.coinsPk c k) ε) (hN : P.NoWrap) {w b}
    (hB : (C.full c k).Bounded w b) {Good} (hG : (C.full c k).KeyDetermined Good) :
    Setting C (proofs C.hashes c k) where
  fits := h
  E := proofBytes h f
  wcl := (C.clCodec c).words
  hwcl := cl_words_inj h f
  Good := Good
  cp := c.cp
  cv := c.cv
  cpk := k.cp
  cvk := k.cv
  wMax := w
  βMax := b
  Dcl := C.coinsCl c k
  Dpk := C.coinsPk c k
  ε := ε
  faithful := hf
  supported := C.full_supported c k
  detCl _ _ _ _ _ := det_prove ..
  detPk _ _ _ _ _ := det_prove ..
  costCl := hc.costs
  costPk := KeyCfg.sys_costs hk C.hashes
  completeCl := hc.complete
  completePk := KeyCfg.sys_complete hk C.hashes
  noWrap := hN
  bounded := hB
  determined := hG

end Setting
end Sylvanite.Final

namespace Sylvanite.Suites
open Final Nizk

protected noncomputable def _root_.Sylvanite.SuiteId.setting (s : SuiteId) : Setting s.C (proofs s.C.hashes s.cl s.key) :=
  .of s.fits s.proofFits s.clOk s.keyOk s.faithful s.noWrap s.bounded
    s.keyDetermined
end Sylvanite.Suites
