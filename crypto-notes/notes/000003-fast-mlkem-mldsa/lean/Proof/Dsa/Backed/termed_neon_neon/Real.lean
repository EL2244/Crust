import Proof.Dsa.Backs
import Gen.Code.dsa_windows
namespace PQ.Dsa
theorem termed_neon_neon.eq : termed "neon" = [("fastpq_dsa_prepare_t0_neon", .prepareT0), ("fastpq_dsa_windows2_neon", .windows 2), ("fastpq_dsa_windows4_neon", .windows 4), ("fastpq_dsa_hint44_neon", .hint 44 0), ("fastpq_dsa_hint44_neon", .hint 44 1600), ("fastpq_dsa_hint44_neon", .hint 44 3200), ("fastpq_dsa_hint44_neon", .hint 44 4800), ("fastpq_dsa_r0_44_neon", .r0 44 3328), ("fastpq_dsa_r0_44_neon", .r0 44 4160), ("fastpq_dsa_r0_44_neon", .r0 44 4992), ("fastpq_dsa_r0_44_neon", .r0 44 5824), ("fastpq_dsa_z_44_neon", .z 44 0), ("fastpq_dsa_z_44_neon", .z 44 832), ("fastpq_dsa_z_44_neon", .z 44 1664), ("fastpq_dsa_z_44_neon", .z 44 2496), ("fastpq_dsa_hint65_neon", .hint 65 0), ("fastpq_dsa_hint65_neon", .hint 65 1600), ("fastpq_dsa_hint65_neon", .hint 65 3200), ("fastpq_dsa_hint65_neon", .hint 65 4800), ("fastpq_dsa_hint65_neon", .hint 65 6400), ("fastpq_dsa_hint65_neon", .hint 65 8000), ("fastpq_dsa_r0_65_neon", .r0 65 4160), ("fastpq_dsa_r0_65_neon", .r0 65 4992), ("fastpq_dsa_r0_65_neon", .r0 65 5824), ("fastpq_dsa_r0_65_neon", .r0 65 6656), ("fastpq_dsa_r0_65_neon", .r0 65 7488), ("fastpq_dsa_r0_65_neon", .r0 65 8320), ("fastpq_dsa_z_65_neon", .z 65 0), ("fastpq_dsa_z_65_neon", .z 65 832), ("fastpq_dsa_z_65_neon", .z 65 1664), ("fastpq_dsa_z_65_neon", .z 65 2496), ("fastpq_dsa_z_65_neon", .z 65 3328), ("fastpq_dsa_hint87_neon", .hint 87 0), ("fastpq_dsa_hint87_neon", .hint 87 1600), ("fastpq_dsa_hint87_neon", .hint 87 3200), ("fastpq_dsa_hint87_neon", .hint 87 4800), ("fastpq_dsa_hint87_neon", .hint 87 6400), ("fastpq_dsa_hint87_neon", .hint 87 8000), ("fastpq_dsa_hint87_neon", .hint 87 9600), ("fastpq_dsa_hint87_neon", .hint 87 11200), ("fastpq_dsa_r0_87_neon", .r0 87 5824), ("fastpq_dsa_r0_87_neon", .r0 87 6656), ("fastpq_dsa_r0_87_neon", .r0 87 7488), ("fastpq_dsa_r0_87_neon", .r0 87 8320), ("fastpq_dsa_r0_87_neon", .r0 87 9152), ("fastpq_dsa_r0_87_neon", .r0 87 9984), ("fastpq_dsa_r0_87_neon", .r0 87 10816), ("fastpq_dsa_r0_87_neon", .r0 87 11648), ("fastpq_dsa_z_87_neon", .z 87 0), ("fastpq_dsa_z_87_neon", .z 87 832), ("fastpq_dsa_z_87_neon", .z 87 1664), ("fastpq_dsa_z_87_neon", .z 87 2496), ("fastpq_dsa_z_87_neon", .z 87 3328), ("fastpq_dsa_z_87_neon", .z 87 4160), ("fastpq_dsa_z_87_neon", .z 87 4992)] := by decide +kernel
theorem termed_neon_neon.real0 : (Own.meaning (neon).target 160 (.prepareT0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real1 : (Own.meaning (neon).target 160 (.windows 2)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real2 : (Own.meaning (neon).target 160 (.windows 4)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real3 : (Own.meaning (neon).target 160 (.hint 44 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real4 : (Own.meaning (neon).target 160 (.hint 44 1600)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real5 : (Own.meaning (neon).target 160 (.hint 44 3200)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real6 : (Own.meaning (neon).target 160 (.hint 44 4800)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real7 : (Own.meaning (neon).target 160 (.r0 44 3328)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real8 : (Own.meaning (neon).target 160 (.r0 44 4160)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real9 : (Own.meaning (neon).target 160 (.r0 44 4992)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real10 : (Own.meaning (neon).target 160 (.r0 44 5824)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real11 : (Own.meaning (neon).target 160 (.z 44 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real12 : (Own.meaning (neon).target 160 (.z 44 832)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real13 : (Own.meaning (neon).target 160 (.z 44 1664)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real14 : (Own.meaning (neon).target 160 (.z 44 2496)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real15 : (Own.meaning (neon).target 160 (.hint 65 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real16 : (Own.meaning (neon).target 160 (.hint 65 1600)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real17 : (Own.meaning (neon).target 160 (.hint 65 3200)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real18 : (Own.meaning (neon).target 160 (.hint 65 4800)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real19 : (Own.meaning (neon).target 160 (.hint 65 6400)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real20 : (Own.meaning (neon).target 160 (.hint 65 8000)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real21 : (Own.meaning (neon).target 160 (.r0 65 4160)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real22 : (Own.meaning (neon).target 160 (.r0 65 4992)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real23 : (Own.meaning (neon).target 160 (.r0 65 5824)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real24 : (Own.meaning (neon).target 160 (.r0 65 6656)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real25 : (Own.meaning (neon).target 160 (.r0 65 7488)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real26 : (Own.meaning (neon).target 160 (.r0 65 8320)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real27 : (Own.meaning (neon).target 160 (.z 65 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real28 : (Own.meaning (neon).target 160 (.z 65 832)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real29 : (Own.meaning (neon).target 160 (.z 65 1664)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real30 : (Own.meaning (neon).target 160 (.z 65 2496)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real31 : (Own.meaning (neon).target 160 (.z 65 3328)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real32 : (Own.meaning (neon).target 160 (.hint 87 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real33 : (Own.meaning (neon).target 160 (.hint 87 1600)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real34 : (Own.meaning (neon).target 160 (.hint 87 3200)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real35 : (Own.meaning (neon).target 160 (.hint 87 4800)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real36 : (Own.meaning (neon).target 160 (.hint 87 6400)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real37 : (Own.meaning (neon).target 160 (.hint 87 8000)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real38 : (Own.meaning (neon).target 160 (.hint 87 9600)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real39 : (Own.meaning (neon).target 160 (.hint 87 11200)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real40 : (Own.meaning (neon).target 160 (.r0 87 5824)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real41 : (Own.meaning (neon).target 160 (.r0 87 6656)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real42 : (Own.meaning (neon).target 160 (.r0 87 7488)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real43 : (Own.meaning (neon).target 160 (.r0 87 8320)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real44 : (Own.meaning (neon).target 160 (.r0 87 9152)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real45 : (Own.meaning (neon).target 160 (.r0 87 9984)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real46 : (Own.meaning (neon).target 160 (.r0 87 10816)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real47 : (Own.meaning (neon).target 160 (.r0 87 11648)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real48 : (Own.meaning (neon).target 160 (.z 87 0)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real49 : (Own.meaning (neon).target 160 (.z 87 832)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real50 : (Own.meaning (neon).target 160 (.z 87 1664)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real51 : (Own.meaning (neon).target 160 (.z 87 2496)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real52 : (Own.meaning (neon).target 160 (.z 87 3328)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real53 : (Own.meaning (neon).target 160 (.z 87 4160)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real54 : (Own.meaning (neon).target 160 (.z 87 4992)).sig.real Code.dsa_windows = true := by decide +kernel
theorem termed_neon_neon.real : ∀ e ∈ termed "neon", (e.2.meaning (neon).target 160).sig.real Code.dsa_windows = true :=
  termed_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨termed_neon_neon.real0,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real1,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real2,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real3,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real4,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real5,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real6,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real7,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real8,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real9,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real10,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real11,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real12,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real13,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real14,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real15,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real16,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real17,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real18,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real19,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real20,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real21,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real22,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real23,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real24,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real25,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real26,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real27,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real28,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real29,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real30,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real31,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real32,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real33,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real34,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real35,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real36,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real37,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real38,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real39,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real40,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real41,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real42,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real43,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real44,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real45,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real46,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real47,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real48,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real49,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real50,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real51,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real52,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real53,
  List.forall_mem_cons.2 ⟨termed_neon_neon.real54,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa
