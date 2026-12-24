import Sylvanite.Proof.Math.Protocol.Correct
import Sylvanite.Proof.Math.Privacy.Ideal
import Sylvanite.Spec.Math.Protocol.KeyUnique
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Protocol.KeyUnique
/-! An honest public key has one PRF key: every short witness decrypts to the key of KeyGen. -/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Suite
variable {S : Suite} {Good : S.P.PkWit → Prop}

variable (h : S.KeyDetermined Good) {sk : S.ServerKey} (hc : S.cert sk.coins.wit)
  (hK : sk.coins.K2) (hm : sk.pk.mat = sk.coins.pub sk.A)
include h hc hK hm

/-- The key that an honest public key defines is the server's key. -/
theorem KeyDetermined.keyOf : S.keyOf Good sk.full = sk.coins.k := by
  have e : sk.full = ⟨sk.coins.pub sk.A, sk.A⟩ := by rw [ServerKey.full, hm]
  have ex : ∃ w : S.P.PkWit, w.Encrypts sk.full ∧ Good w :=
    ⟨_, e ▸ encrypts_pub _ _, h.cert _ hc⟩
  rw [Suite.keyOf, dif_pos ex]
  exact h.unique _ _ _ hK (by rw [← e]; exact ex.choose_spec.1) ex.choose_spec.2

end Suite
end Sylvanite
