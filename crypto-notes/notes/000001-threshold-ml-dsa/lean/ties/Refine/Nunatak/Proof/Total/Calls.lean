import Refine.Nunatak.Proof.Total.CallProofs
/-! # The calls of a batch -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

variable [nunatak.Ext] {Now Live} (w : Words64) (D : Defined) (E : EngineOk Now Live) {x : nunatak.party.Party}
  (G : Good Live x)
include w D E G
theorem begin_total (plan seed clock) :
    nunatak.party.Party.begin x plan seed clock ⦃ r x' => Opening x plan seed clock r x' ∧ Good Live x' ⦄ :=
  begin_total' D G plan seed clock
theorem join_total (roles msg seed clock) (s : Short msg) : nunatak.party.Party.join x roles msg seed clock
    ⦃ r x' => Joining x roles msg seed clock r x' ∧ Good Live x' ⦄ :=
  join_total' D G roles msg seed clock s
theorem ask_total (n2) : nunatak.party.Party.ask x n2 ⦃ r x' => Asking x n2 r x' ∧ Good Live x' ⦄ :=
  ask_total' w D G n2
theorem deal_total (roles rq) (s : Short rq) : nunatak.party.Party.deal x roles rq ⦃ r => Dealing x roles rq r ⦄ :=
  deal_total' w E G roles rq s
theorem dealt_total (hn : Room x) (now : ∀ y ∈ x.preparing, Now (planIn y)) (reply) (s : Short reply) :
    nunatak.party.Party.dealt x reply ⦃ r x' => Taking x reply r x' ∧ Good Live x' ⦄ :=
  dealt_total' w D E G hn now reply s
theorem exchange_total (hn : Room x) (now : ∀ y ∈ x.preparing, Now (planIn y)) (msg) (s : Short msg) :
    nunatak.party.Party.exchange x msg ⦃ r x' => Exchanging x msg r x' ∧ Good Live x' ⦄ :=
  exchange_total' w D E G hn now msg s

end Refine.Nunatak
