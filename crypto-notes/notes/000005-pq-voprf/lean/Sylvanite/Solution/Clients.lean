import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Suite
import Sylvanite.Proof.HeadlineInd
import Sylvanite.Proof.HeadlineIndShipped
namespace Sylvanite.Claim
open Ind Impl.Code Headline
set_option maxRecDepth 8000

/-- Any program that calls the clients of api.rs, with their traces, is within ε_cl(Q) + ε_cl(0) of its run over simulated
clients (`Ind.core`), for Q sessions. If a classical client machine over simulated clients is within ε_tie, under every hash
function, of a simulator that sees only its leakage, then over api.rs it is within ε_tie + ε_cl(Q) + ε_cl(0) of that
simulator, and clients with equal leakage can be exchanged at twice that loss. If the machine reveals outputs, the suite must
be verifiable, the clients must stop after R rejected responses in total, and R p_max is added to the distance, so 2 R p_max
to the loss of an exchange.
About: source. Model: ROM, QROM, Keccak-f. -/
theorem ind (s : SuiteId) {cx} (e : s.row.Loads cx) : let S := s.row; let c := 2 ^ 20
    (∀ [Leak.Dict], IndT Blinding S.traced S.verifiable S.D cx S.lo S.hi c) ∧
    (∀ [Leak.Dict] M, QIndT Blinding S.qtraced S.verifiable S.D cx S.lo S.hi c 12 M) ∧
    -- Keccak-f is a random permutation, and hash inputs fit in `l` blocks
    ∀ l, 2 ^ 17 ≤ l → IndP Blinding S.traced S.verifiable S.D cx S.lo S.hi c l :=
  ⟨fun [_] => s.ind e, fun [_] => s.q_ind e, s.perm_ind e⟩

/-- The library's client (code/bridge/src/holder.rs on api.rs) is within ε_cl(Q) + ε_cl(0) of the ideal client of
Spec/Ind/Shipped.lean, whose simulator is not given the inputs or the client's name. One new object with inputs of equal
lengths can be exchanged once between two clients at twice that loss, if their clocks are coupled, neither client stops, faults
of the store follow the object, and both counts of rejected responses, without what that object adds, are below limit − burst
and no Finalize on another object can bring them to it. If outputs are revealed, the suite must be verifiable and R p_max is
added to the distance, so 2 R p_max to the loss of an exchange, for R the sum of all limits over all periods; the outputs of
exchanged jobs are revealed only for both clients together, under one key and tag.
About: source, in a model of the untranslated code. Model: ROM, QROM. -/
theorem client (s : SuiteId) : let S := s.row
    Shipped.ShipsRom S.D S.rust.id S.verifiable S.plain ∧ ∀ M, Shipped.ShipsQrom S.D S.rust.id S.verifiable S.plain 12 M :=
  ⟨s.shipped_ind, s.q_shipped_ind⟩

end Sylvanite.Claim
