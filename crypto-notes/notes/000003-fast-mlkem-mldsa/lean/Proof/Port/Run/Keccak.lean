import Proof.Port.Run.One136_1
import Proof.Port.Run.One136_2
import Proof.Port.Run.One136_3
import Proof.Port.Run.One136_4
import Proof.Port.Run.One136_5
import Proof.Port.Run.One136_6
import Proof.Port.Run.One136_7
import Proof.Port.Run.One136_8
import Proof.Port.Run.One136_9
import Proof.Port.Run.One136_10
import Proof.Port.Run.One136_11
import Proof.Port.Run.One136_12
import Proof.Port.Run.One168_1
import Proof.Port.Run.One168_2
import Proof.Port.Run.One168_3
import Proof.Port.Run.One168_4
import Proof.Port.Run.One168_5
import Proof.Port.Run.One168_6
import Proof.Port.Run.One168_7
import Proof.Port.Run.One168_8
import Proof.Port.Run.One168_9
import Proof.Port.Run.One168_10
import Proof.Port.Run.One168_11
import Proof.Port.Run.One168_12
namespace PQ.Port
theorem one136 : ∀ c ∈ Keccak.counts, Absorbing "fastpq_keccak_one136_portable" 17 c := List.forall_mem_cons.2 ⟨one136_1.steady, List.forall_mem_cons.2 ⟨one136_2.steady, List.forall_mem_cons.2 ⟨one136_3.steady, List.forall_mem_cons.2 ⟨one136_4.steady, List.forall_mem_cons.2 ⟨one136_5.steady, List.forall_mem_cons.2 ⟨one136_6.steady, List.forall_mem_cons.2 ⟨one136_7.steady, List.forall_mem_cons.2 ⟨one136_8.steady, List.forall_mem_cons.2 ⟨one136_9.steady, List.forall_mem_cons.2 ⟨one136_10.steady, List.forall_mem_cons.2 ⟨one136_11.steady, List.forall_mem_cons.2 ⟨one136_12.steady, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem one168 : ∀ c ∈ Keccak.counts, Absorbing "fastpq_keccak_one168_portable" 21 c := List.forall_mem_cons.2 ⟨one168_1.steady, List.forall_mem_cons.2 ⟨one168_2.steady, List.forall_mem_cons.2 ⟨one168_3.steady, List.forall_mem_cons.2 ⟨one168_4.steady, List.forall_mem_cons.2 ⟨one168_5.steady, List.forall_mem_cons.2 ⟨one168_6.steady, List.forall_mem_cons.2 ⟨one168_7.steady, List.forall_mem_cons.2 ⟨one168_8.steady, List.forall_mem_cons.2 ⟨one168_9.steady, List.forall_mem_cons.2 ⟨one168_10.steady, List.forall_mem_cons.2 ⟨one168_11.steady, List.forall_mem_cons.2 ⟨one168_12.steady, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Port
