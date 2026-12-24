import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsLaw
import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsCorrectMore
import Sylvanite.Spec.Math.Protocol.Bytes.FactsExpand
import Sylvanite.Spec.Math.Protocol.ConcreteLaws
import Sylvanite.Spec.Math.Nizk.Key
/-! The seeded suite with the proof systems of SPEC 7 and 8 is supported and faithful. -/
open ENNReal PMF
namespace Sylvanite.Consts
open Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

/-- The suite with these constants. -/
noncomputable abbrev full : Suite := C.suite (proofs C.hashes c k)
noncomputable abbrev seeded : Seeding (C.full c k) := C.seeding (proofs C.hashes c k)

theorem full_supported : (C.seeded c k).Supported :=
  @supported P C (proofs C.hashes c k) (inferInstanceAs (Fintype (TailA.Coins ..)))
    (inferInstanceAs (Nonempty (TailA.Coins ..))) (inferInstanceAs (Fintype k.Coins))
    (inferInstanceAs (Nonempty k.Coins)) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- Uniform prover coins. -/
noncomputable def coinsCl : PMF (C.seeded c k).CCl := U (TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η)
noncomputable def coinsPk : PMF (C.seeded c k).CPk := U k.Coins
noncomputable def fullResample : (C.full c k).P.MatA → PMF (C.full c k).H.RA := C.resample

variable {C c k} {lam a : ℕ}

theorem full_faithful (hc : c.Ok) (hk : k.Ok lam a) (hL : C.Long (c.nCoins * 256) (k.nCoins * 256))
    {n : ℕ} (h₁ : c.nCoins ≤ n) (h₂ : k.nCoins ≤ n) :
    (C.seeded c k).Faithful (C.coinsCl c k) (C.coinsPk c k) (n * (2 ^ 256)⁻¹) :=
  C.faithful (proofs C.hashes c k) hL c.reads_coins (reads_readCoins _ _)
    (hc.coins_close.mono (by gcongr))
    ((readCoins_close k.coinsOf hk.num.q_le hk.num.le_q hk.num.bits_le).mono (by gcongr))
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

end Sylvanite.Consts
