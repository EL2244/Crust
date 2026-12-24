import MoulinMajority.Proof.Packed.FlowCausal
import MoulinMajority.Proof.Packed.FlowSteps
import MoulinMajority.Proof.Packed.ShapeAll
namespace MoulinMajority.Packed
open Classical
theorem stages : Stages := Frame.stages_of shapes
theorem causal : Causal := Frame.causal_of shapes
theorem lock_next {G : Setup} (hG : G.Ok) {d : Transcript G} (ht : d.task.Ok) (hk : d.task.slots ≠ 0) {P : Plan} {i : Party G}
    (hn : d.past.length = 17) {s k} (h : (P.party d.task i).after d.gots = .send s k) (r : Broadcast G) (l : Party G → Vals) :
    k r l = if i ∈ d.task.signers then .done (ended d.task d.reply) else .fail := Frame.lock_next_of shapes hG ht hk hn h r l
end MoulinMajority.Packed
