import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Decode.Top
import Refine.Aggregate.Proof.Load.Clone
import Refine.Aggregate.Proof.Load.Listed
import Refine.Aggregate.Proof.Tests.Each

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify

theorem calls [aggregate_verify.Ext] : Sys.Calls where
  words b := spec_mono (Check.words_spec b) fun r h => by
    rintro v rfl
    exact h.2
  dec b := spec_mono (Dec.decode2_spec b) fun r h => by
    rintro t rfl
    exact ⟨h.1, good_of_formed h.2.1 h.2.2.1 h.2.2.2⟩
  clone := terms_clone_spec
  key := key_holds_spec
  list := list_test_spec
  each := each_test_spec

end Refine.Aggregate.Load
