import Sylvanite.Spec.Math.Protocol.KeyUnique
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
import Sylvanite.Spec.Math.Privacy.Suites
/-! The four suites meet `KeyDetermined`. -/
namespace Sylvanite.Suites
open Nizk Suite

set_option maxRecDepth 4000 in
theorem P192T_keyDetermined : suite_P192T.KeyDetermined Privacy.cP192T.Good where
  cert _ h := Privacy.good_P192T (P := P192T) ▸ Math.PkCert.KeyCert.Test.good keyFits_P192T h
  unique _ _ _ hK h g :=
    haveI : Nonempty (Fin P192T.m) := ⟨⟨0, by decide⟩⟩
    Params.key_unique_K1s (P := P192T) hK h g (by
      rw [show Neg.nsq P192T.t = _ from nsq_t256]; unfold Params.KeyNoWrap; decide +kernel)

set_option maxRecDepth 4000 in
theorem V192_keyDetermined : suite_V192.KeyDetermined Privacy.cV192.Good where
  cert _ h := Privacy.good_V192 (P := V192) ▸ Math.PkCert.KeyCert.Test.good keyFits_V192 h
  unique _ _ _ hK h g :=
    haveI : Nonempty (Fin V192.m) := ⟨⟨0, by decide⟩⟩
    Params.key_unique_K1s (P := V192) hK h g (by
      rw [show Neg.nsq V192.t = _ from nsq_t64]; unfold Params.KeyNoWrap; decide +kernel)

set_option maxRecDepth 4000 in
theorem V192T_keyDetermined : suite_V192T.KeyDetermined Privacy.cV192T.Good where
  cert _ h := Privacy.good_V192T (P := V192T) ▸ Math.PkCert.KeyCert.Test.good keyFits_V192T h
  unique _ _ _ hK h g :=
    haveI : Nonempty (Fin V192T.m) := ⟨⟨0, by decide⟩⟩
    Params.key_unique_K1s (P := V192T) hK h g (by
      rw [show Neg.nsq V192T.t = _ from nsq_t64]; unfold Params.KeyNoWrap; decide +kernel)

set_option maxRecDepth 4000 in
theorem B192_keyDetermined : suite_B192.KeyDetermined Privacy.cB192.Good where
  cert _ h := Privacy.good_B192 (P := B192) ▸ Math.PkCert.KeyCert.Test.good keyFits_B192 h
  unique _ _ _ hK h g :=
    haveI : Nonempty (Fin B192.m) := ⟨⟨0, by decide⟩⟩
    Params.key_unique_K1s (P := B192) hK h g (by
      rw [show Neg.nsq B192.t = _ from nsq_t64]; unfold Params.KeyNoWrap; decide +kernel)

end Sylvanite.Suites
