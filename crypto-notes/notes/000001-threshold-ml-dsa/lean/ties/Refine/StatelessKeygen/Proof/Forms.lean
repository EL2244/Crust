import Refine.StatelessKeygen.Statement
import Refine.StatelessKeygen.Proof.ReadDisk
import Refine.StatelessKeygen.Proof.ReadTop
import Refine.StatelessKeygen.Proof.Write
import Refine.StatelessKeygen.Proof.WriteDisk
import Refine.StatelessKeygen.Proof.WriteReply
/-! # The claims on the byte forms and on the disk -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless

theorem forms : Forms :=
  ⟨request_decode_spec, request_encode_spec, reply_decode_named_spec, fun a v => reply_named_spec a v, delivery_decode_spec,
    delivery_encode_spec, published_decode_spec, published_encode_spec⟩
theorem disks [Outside] {C : Calls} (law : Laws C) : Disks C := ⟨disk_encode_spec law, disk_head_spec law, disk_decode_spec law⟩

end Refine.StatelessKeygen
