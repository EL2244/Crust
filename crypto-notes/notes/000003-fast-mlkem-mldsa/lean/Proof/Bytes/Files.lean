import Gen.Asm.Objects
import Proof.Top.Watched
import Proof.Bytes.dsa_avx2
import Proof.Bytes.dsa_avx512
import Proof.Bytes.dsa_avx512y
import Proof.Bytes.edge_avx512
import Proof.Bytes.edge_x86
import Proof.Bytes.keccak_avx2
import Proof.Bytes.keccak_avx512
import Proof.Bytes.keccak_avx512y
import Proof.Bytes.keccak_zen
import Proof.Bytes.kem_avx2
import Proof.Bytes.kem_avx512
import Proof.Bytes.kem_avx512y
import Proof.Bytes.dsa_neon
import Proof.Bytes.dsa_sample_neon
import Proof.Bytes.dsa_wide
import Proof.Bytes.dsa_windows
import Proof.Bytes.edge_a64
import Proof.Bytes.keccak_apple
import Proof.Bytes.keccak_neon
import Proof.Bytes.keccak_sha3
import Proof.Bytes.keccak_v2
import Proof.Bytes.kem_neon
namespace PQ.Bytes
theorem checked : ∀ x ∈ Top.objects, Checked x := by
  have h := Top.watched
  simp only [Top.x86Files, Top.a64Files, Top.objects, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  obtain ⟨hdsa_avx2, hdsa_avx512, hdsa_avx512y, hedge_avx512, hedge_x86, hkeccak_avx2, hkeccak_avx512, hkeccak_avx512y, hkeccak_zen, hkem_avx2, hkem_avx512, hkem_avx512y, hdsa_neon, hdsa_sample_neon, hdsa_wide, hdsa_windows, hedge_a64, hkeccak_apple, hkeccak_neon, hkeccak_sha3, hkeccak_v2, hkem_neon⟩ := h
  exact ⟨dsa_avx2.checked hdsa_avx2, dsa_avx512.checked hdsa_avx512, dsa_avx512y.checked hdsa_avx512y, edge_avx512.checked hedge_avx512, edge_x86.checked hedge_x86, keccak_avx2.checked hkeccak_avx2, keccak_avx512.checked hkeccak_avx512, keccak_avx512y.checked hkeccak_avx512y, keccak_zen.checked hkeccak_zen, kem_avx2.checked hkem_avx2, kem_avx512.checked hkem_avx512, kem_avx512y.checked hkem_avx512y, dsa_neon.checked hdsa_neon, dsa_sample_neon.checked hdsa_sample_neon, dsa_wide.checked hdsa_wide, dsa_windows.checked hdsa_windows, edge_a64.checked hedge_a64, keccak_apple.checked hkeccak_apple, keccak_neon.checked hkeccak_neon, keccak_sha3.checked hkeccak_sha3, keccak_v2.checked hkeccak_v2, kem_neon.checked hkem_neon⟩
end PQ.Bytes
