import Sylvanite.Spec.Code.Pw.Stores
import Sylvanite.Proof.Impl.Pw.Host
/-! A cache that is a map in memory, `mapCache`, meets `CacheSpec` for records below 2^20 bytes. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw

theorem mapCache_spec {c : Bytes → Option Bytes} (h : ∀ id, ∀ r ∈ c id, r.length < 2 ^ 20) :
    CacheSpec mapCache c c := fun _ => (WP.spec_ok _).2 (Coins.map_buf (h _))

end Sylvanite.Impl.Pw
