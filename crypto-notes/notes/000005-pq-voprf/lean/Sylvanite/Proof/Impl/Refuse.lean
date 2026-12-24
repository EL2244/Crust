import Sylvanite.Proof.Impl.Erase
import Sylvanite.Gen.Client
/-! `client.refuse` returns the error it is given, whatever the inputs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

theorem refuse_eq (xs e) : client.refuse xs e = .ok (.Err e) := by
  obtain ⟨_, h, -⟩ := WP.spec_imp_exists (Api.erase_strings_spec xs.slice)
  simp [client.refuse, lift, alloc.vec.Vec.deref_mut, h]

end Sylvanite.Impl
