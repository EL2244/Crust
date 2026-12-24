import Proof.Top.Backs
import Proof.Edge.Wipe
/-! # The routines that clear memory -/
namespace PQ.Top
open PQ.Code

theorem wipe_has {p name a64} (h : Edge.Wipes p name a64) (real : (List.range 2049).all (fun k => (Edge.wipe a64 k).real p) = true) {n}
    (h0 : 0 < n) (h1 : n % 64 = 0) (h2 : n ≤ 131072) :
    Callable p name ((Common.wipe a64 n).meaning 0).sig ∧ PQ.Acts p name ((Common.wipe a64 n).meaning 0) := by
  refine ⟨?_, wipe_acts h 0 h0 h1 (by omega)⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 64 * k := ⟨n / 64, by omega⟩
  exact Sig.callable _ (List.all_eq_true.1 real k (List.mem_range.2 (by omega)))

theorem wipe_avx2_has {n} : 0 < n → n % 64 = 0 → n ≤ 131072 → Callable edge_x86 "fastpq_edge_wipe_avx2" ((Common.wipe false n).meaning 0).sig ∧
    PQ.Acts edge_x86 "fastpq_edge_wipe_avx2" ((Common.wipe false n).meaning 0) := wipe_has Edge.wipe_avx2 (by decide +kernel)
theorem wipe_avx512_has {n} : 0 < n → n % 64 = 0 → n ≤ 131072 → Callable edge_avx512 "fastpq_edge_wipe_avx512" ((Common.wipe false n).meaning 0).sig ∧
    PQ.Acts edge_avx512 "fastpq_edge_wipe_avx512" ((Common.wipe false n).meaning 0) := wipe_has Edge.wipe_avx512 (by decide +kernel)
theorem wipe_neon_has {n} : 0 < n → n % 64 = 0 → n ≤ 131072 → Callable edge_a64 "fastpq_edge_wipe_neon" ((Common.wipe true n).meaning 0).sig ∧
    PQ.Acts edge_a64 "fastpq_edge_wipe_neon" ((Common.wipe true n).meaning 0) := wipe_has Edge.wipe_neon (by decide +kernel)

end PQ.Top
