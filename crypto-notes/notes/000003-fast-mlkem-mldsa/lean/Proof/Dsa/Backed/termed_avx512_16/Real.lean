import Proof.Dsa.Backs
import Gen.Code.dsa_avx512
namespace PQ.Dsa
theorem termed_avx512_16.eq : termed "avx512" = [("fastpq_dsa_prepare_t0_avx512", .prepareT0), ("fastpq_dsa_windows2_avx512", .windows 2), ("fastpq_dsa_windows4_avx512", .windows 4), ("fastpq_dsa_hint44_avx512", .hint 44 0), ("fastpq_dsa_hint44_avx512", .hint 44 1600), ("fastpq_dsa_hint44_avx512", .hint 44 3200), ("fastpq_dsa_hint44_avx512", .hint 44 4800), ("fastpq_dsa_r0_44_avx512", .r0 44 3328), ("fastpq_dsa_r0_44_avx512", .r0 44 4160), ("fastpq_dsa_r0_44_avx512", .r0 44 4992), ("fastpq_dsa_r0_44_avx512", .r0 44 5824), ("fastpq_dsa_z_44_avx512", .z 44 0), ("fastpq_dsa_z_44_avx512", .z 44 832), ("fastpq_dsa_z_44_avx512", .z 44 1664), ("fastpq_dsa_z_44_avx512", .z 44 2496), ("fastpq_dsa_hint65_avx512", .hint 65 0), ("fastpq_dsa_hint65_avx512", .hint 65 1600), ("fastpq_dsa_hint65_avx512", .hint 65 3200), ("fastpq_dsa_hint65_avx512", .hint 65 4800), ("fastpq_dsa_hint65_avx512", .hint 65 6400), ("fastpq_dsa_hint65_avx512", .hint 65 8000), ("fastpq_dsa_r0_65_avx512", .r0 65 4160), ("fastpq_dsa_r0_65_avx512", .r0 65 4992), ("fastpq_dsa_r0_65_avx512", .r0 65 5824), ("fastpq_dsa_r0_65_avx512", .r0 65 6656), ("fastpq_dsa_r0_65_avx512", .r0 65 7488), ("fastpq_dsa_r0_65_avx512", .r0 65 8320), ("fastpq_dsa_z_65_avx512", .z 65 0), ("fastpq_dsa_z_65_avx512", .z 65 832), ("fastpq_dsa_z_65_avx512", .z 65 1664), ("fastpq_dsa_z_65_avx512", .z 65 2496), ("fastpq_dsa_z_65_avx512", .z 65 3328), ("fastpq_dsa_hint87_avx512", .hint 87 0), ("fastpq_dsa_hint87_avx512", .hint 87 1600), ("fastpq_dsa_hint87_avx512", .hint 87 3200), ("fastpq_dsa_hint87_avx512", .hint 87 4800), ("fastpq_dsa_hint87_avx512", .hint 87 6400), ("fastpq_dsa_hint87_avx512", .hint 87 8000), ("fastpq_dsa_hint87_avx512", .hint 87 9600), ("fastpq_dsa_hint87_avx512", .hint 87 11200), ("fastpq_dsa_r0_87_avx512", .r0 87 5824), ("fastpq_dsa_r0_87_avx512", .r0 87 6656), ("fastpq_dsa_r0_87_avx512", .r0 87 7488), ("fastpq_dsa_r0_87_avx512", .r0 87 8320), ("fastpq_dsa_r0_87_avx512", .r0 87 9152), ("fastpq_dsa_r0_87_avx512", .r0 87 9984), ("fastpq_dsa_r0_87_avx512", .r0 87 10816), ("fastpq_dsa_r0_87_avx512", .r0 87 11648), ("fastpq_dsa_z_87_avx512", .z 87 0), ("fastpq_dsa_z_87_avx512", .z 87 832), ("fastpq_dsa_z_87_avx512", .z 87 1664), ("fastpq_dsa_z_87_avx512", .z 87 2496), ("fastpq_dsa_z_87_avx512", .z 87 3328), ("fastpq_dsa_z_87_avx512", .z 87 4160), ("fastpq_dsa_z_87_avx512", .z 87 4992)] := by decide +kernel
theorem termed_avx512_16.real0 : (Own.meaning (x86 16).target 64 (.prepareT0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real1 : (Own.meaning (x86 16).target 64 (.windows 2)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real2 : (Own.meaning (x86 16).target 64 (.windows 4)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real3 : (Own.meaning (x86 16).target 64 (.hint 44 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real4 : (Own.meaning (x86 16).target 64 (.hint 44 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real5 : (Own.meaning (x86 16).target 64 (.hint 44 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real6 : (Own.meaning (x86 16).target 64 (.hint 44 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real7 : (Own.meaning (x86 16).target 64 (.r0 44 3328)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real8 : (Own.meaning (x86 16).target 64 (.r0 44 4160)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real9 : (Own.meaning (x86 16).target 64 (.r0 44 4992)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real10 : (Own.meaning (x86 16).target 64 (.r0 44 5824)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real11 : (Own.meaning (x86 16).target 64 (.z 44 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real12 : (Own.meaning (x86 16).target 64 (.z 44 832)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real13 : (Own.meaning (x86 16).target 64 (.z 44 1664)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real14 : (Own.meaning (x86 16).target 64 (.z 44 2496)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real15 : (Own.meaning (x86 16).target 64 (.hint 65 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real16 : (Own.meaning (x86 16).target 64 (.hint 65 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real17 : (Own.meaning (x86 16).target 64 (.hint 65 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real18 : (Own.meaning (x86 16).target 64 (.hint 65 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real19 : (Own.meaning (x86 16).target 64 (.hint 65 6400)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real20 : (Own.meaning (x86 16).target 64 (.hint 65 8000)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real21 : (Own.meaning (x86 16).target 64 (.r0 65 4160)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real22 : (Own.meaning (x86 16).target 64 (.r0 65 4992)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real23 : (Own.meaning (x86 16).target 64 (.r0 65 5824)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real24 : (Own.meaning (x86 16).target 64 (.r0 65 6656)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real25 : (Own.meaning (x86 16).target 64 (.r0 65 7488)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real26 : (Own.meaning (x86 16).target 64 (.r0 65 8320)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real27 : (Own.meaning (x86 16).target 64 (.z 65 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real28 : (Own.meaning (x86 16).target 64 (.z 65 832)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real29 : (Own.meaning (x86 16).target 64 (.z 65 1664)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real30 : (Own.meaning (x86 16).target 64 (.z 65 2496)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real31 : (Own.meaning (x86 16).target 64 (.z 65 3328)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real32 : (Own.meaning (x86 16).target 64 (.hint 87 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real33 : (Own.meaning (x86 16).target 64 (.hint 87 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real34 : (Own.meaning (x86 16).target 64 (.hint 87 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real35 : (Own.meaning (x86 16).target 64 (.hint 87 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real36 : (Own.meaning (x86 16).target 64 (.hint 87 6400)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real37 : (Own.meaning (x86 16).target 64 (.hint 87 8000)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real38 : (Own.meaning (x86 16).target 64 (.hint 87 9600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real39 : (Own.meaning (x86 16).target 64 (.hint 87 11200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real40 : (Own.meaning (x86 16).target 64 (.r0 87 5824)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real41 : (Own.meaning (x86 16).target 64 (.r0 87 6656)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real42 : (Own.meaning (x86 16).target 64 (.r0 87 7488)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real43 : (Own.meaning (x86 16).target 64 (.r0 87 8320)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real44 : (Own.meaning (x86 16).target 64 (.r0 87 9152)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real45 : (Own.meaning (x86 16).target 64 (.r0 87 9984)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real46 : (Own.meaning (x86 16).target 64 (.r0 87 10816)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real47 : (Own.meaning (x86 16).target 64 (.r0 87 11648)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real48 : (Own.meaning (x86 16).target 64 (.z 87 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real49 : (Own.meaning (x86 16).target 64 (.z 87 832)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real50 : (Own.meaning (x86 16).target 64 (.z 87 1664)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real51 : (Own.meaning (x86 16).target 64 (.z 87 2496)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real52 : (Own.meaning (x86 16).target 64 (.z 87 3328)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real53 : (Own.meaning (x86 16).target 64 (.z 87 4160)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real54 : (Own.meaning (x86 16).target 64 (.z 87 4992)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem termed_avx512_16.real : ∀ e ∈ termed "avx512", (e.2.meaning (x86 16).target 64).sig.real Code.dsa_avx512 = true :=
  termed_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨termed_avx512_16.real0,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real1,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real2,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real3,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real4,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real5,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real6,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real7,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real8,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real9,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real10,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real11,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real12,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real13,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real14,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real15,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real16,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real17,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real18,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real19,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real20,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real21,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real22,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real23,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real24,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real25,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real26,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real27,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real28,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real29,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real30,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real31,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real32,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real33,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real34,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real35,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real36,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real37,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real38,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real39,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real40,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real41,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real42,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real43,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real44,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real45,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real46,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real47,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real48,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real49,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real50,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real51,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real52,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real53,
  List.forall_mem_cons.2 ⟨termed_avx512_16.real54,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa
