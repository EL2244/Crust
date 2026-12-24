import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.Final.OptionsSuites
import Sylvanite.Proof.Impl.Final.Options
import Sylvanite.Proof.Impl.Final.Claims
/-! The claims about the API hold under every option of Spec/Code/Final/ApiWith.lean. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Hash Nizk Consts Suites

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

variable {D id} in
theorem allOptions (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec)
    (w : ∀ o O (h : Hashing O), Nonempty ((apiOf D id o h).Refines (D.spec.mapLeak noAttempt) O)) :
    AllOptions D id := fun o =>
  ⟨fun O h => ⟨w o O h, play_fixed_eq (w o O h) _⟩, fun twice h =>
    (playMean_eq (fun O => w o O (h O)) D.good).trans (apiPlay_eq r twice h).symm⟩
end

variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

def WithRefines (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  ∀ o, Nonempty (((apiWith id o).scheme S).Refines (S.mapLeak noAttempt) hashFn)

theorem withRefines_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) {lam a₀} (hk : k.Ok lam a₀) (a : Api.Refines s n)
    (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good) :
    WithRefines s.id (spec (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words)
      Good (bridge h (proofBytes h f))) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, -, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env, ← hs]
  exact fun o => ⟨with_refines (E := L.env)
    ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩
    (fun _ _ _ _ _ => det_prove ..) (KeyCfg.sys_costs hk C.hashes).det o⟩

protected theorem _root_.Sylvanite.SuiteId.with (s : SuiteId) (Good) : WithRefines s.rust.id (spec s.codec Good s.bridge) :=
  withRefines_of s.verified s.keyOk s.api (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) Good

end Sylvanite.Impl.Code
