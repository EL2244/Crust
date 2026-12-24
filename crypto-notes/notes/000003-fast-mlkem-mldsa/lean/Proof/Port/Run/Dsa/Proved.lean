import Proof.Port.DsaBacks
import Proof.Port.Run.Keccak
import Proof.Port.Run.Dsa.Top
import Proof.Port.Run.Dsa.ntt_smallLanes
import Proof.Port.Run.Dsa.prepare_t1Lanes
import Proof.Port.Run.Dsa.prepare_t0Lanes
import Proof.Port.Run.Dsa.transform_cLanes
import Proof.Port.Run.Dsa.mask_ntt17Lanes
import Proof.Port.Run.Dsa.mask_ntt19Lanes
import Proof.Port.Run.Dsa.pack_eta2Lanes
import Proof.Port.Run.Dsa.windows2Lanes
import Proof.Port.Run.Dsa.pack_eta4Lanes
import Proof.Port.Run.Dsa.windows4Lanes
import Proof.Port.Run.Dsa.z_ntt44Lanes
import Proof.Port.Run.Dsa.key_row44Lanes
import Proof.Port.Run.Dsa.commit_row44Lanes
import Proof.Port.Run.Dsa.verify_row44_termsLanes
import Proof.Port.Run.Dsa.hint44_termsLanes
import Proof.Port.Run.Dsa.r0_44_termsLanes
import Proof.Port.Run.Dsa.z_44_termsLanes
import Proof.Port.Run.Dsa.z_ntt65Lanes
import Proof.Port.Run.Dsa.key_row65Lanes
import Proof.Port.Run.Dsa.commit_row65Lanes
import Proof.Port.Run.Dsa.verify_row65_termsLanes
import Proof.Port.Run.Dsa.hint65_termsLanes
import Proof.Port.Run.Dsa.r0_65_termsLanes
import Proof.Port.Run.Dsa.z_65_termsLanes
import Proof.Port.Run.Dsa.z_ntt87Lanes
import Proof.Port.Run.Dsa.key_row87Lanes
import Proof.Port.Run.Dsa.commit_row87Lanes
import Proof.Port.Run.Dsa.verify_row87_termsLanes
import Proof.Port.Run.Dsa.hint87_termsLanes
import Proof.Port.Run.Dsa.r0_87_termsLanes
import Proof.Port.Run.Dsa.z_87_termsLanes
namespace PQ.Dsa.Portable
theorem own_eq : build.own = [("fastpq_dsa_sample_portable", .sample 1), ("fastpq_dsa_sample_portable", .sample 2), ("fastpq_dsa_sample_portable", .sample 3), ("fastpq_dsa_sample_portable", .sample 4), ("fastpq_dsa_sample_portable", .sample 5), ("fastpq_dsa_eta2_portable", .eta 2), ("fastpq_dsa_eta4_portable", .eta 4), ("fastpq_dsa_pack_eta2_portable", .packEta 2), ("fastpq_dsa_pack_eta4_portable", .packEta 4), ("fastpq_dsa_challenge_portable", .challenge 136 39), ("fastpq_dsa_challenge_portable", .challenge 136 49), ("fastpq_dsa_challenge_portable", .challenge 136 60), ("fastpq_dsa_challenge_portable", .challenge 272 39), ("fastpq_dsa_challenge_portable", .challenge 272 49), ("fastpq_dsa_challenge_portable", .challenge 272 60), ("fastpq_dsa_ntt_small_portable", .nttSmall), ("fastpq_dsa_prepare_t1_portable", .prepareT1), ("fastpq_dsa_mask_ntt17_portable", .maskNtt 17), ("fastpq_dsa_mask_ntt19_portable", .maskNtt 19), ("fastpq_dsa_z_ntt44_portable", .zNtt 44), ("fastpq_dsa_key_row44_portable", .keyRow 44), ("fastpq_dsa_commit_row44_portable", .commitRow 44), ("fastpq_dsa_verify_row44_portable", .verifyRow 44 0), ("fastpq_dsa_verify_row44_portable", .verifyRow 44 1600), ("fastpq_dsa_verify_row44_portable", .verifyRow 44 3200), ("fastpq_dsa_verify_row44_portable", .verifyRow 44 4800), ("fastpq_dsa_z_ntt65_portable", .zNtt 65), ("fastpq_dsa_key_row65_portable", .keyRow 65), ("fastpq_dsa_commit_row65_portable", .commitRow 65), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 0), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 1600), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 3200), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 4800), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 6400), ("fastpq_dsa_verify_row65_portable", .verifyRow 65 8000), ("fastpq_dsa_z_ntt87_portable", .zNtt 87), ("fastpq_dsa_key_row87_portable", .keyRow 87), ("fastpq_dsa_commit_row87_portable", .commitRow 87), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 0), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 1600), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 3200), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 4800), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 6400), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 8000), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 9600), ("fastpq_dsa_verify_row87_portable", .verifyRow 87 11200), ("fastpq_dsa_prepare_t0_portable", .prepareT0), ("fastpq_dsa_windows2_portable", .windows 2), ("fastpq_dsa_windows4_portable", .windows 4), ("fastpq_dsa_hint44_portable", .hint 44 0), ("fastpq_dsa_hint44_portable", .hint 44 1600), ("fastpq_dsa_hint44_portable", .hint 44 3200), ("fastpq_dsa_hint44_portable", .hint 44 4800), ("fastpq_dsa_r0_44_portable", .r0 44 3328), ("fastpq_dsa_r0_44_portable", .r0 44 4160), ("fastpq_dsa_r0_44_portable", .r0 44 4992), ("fastpq_dsa_r0_44_portable", .r0 44 5824), ("fastpq_dsa_z_44_portable", .z 44 0), ("fastpq_dsa_z_44_portable", .z 44 832), ("fastpq_dsa_z_44_portable", .z 44 1664), ("fastpq_dsa_z_44_portable", .z 44 2496), ("fastpq_dsa_hint65_portable", .hint 65 0), ("fastpq_dsa_hint65_portable", .hint 65 1600), ("fastpq_dsa_hint65_portable", .hint 65 3200), ("fastpq_dsa_hint65_portable", .hint 65 4800), ("fastpq_dsa_hint65_portable", .hint 65 6400), ("fastpq_dsa_hint65_portable", .hint 65 8000), ("fastpq_dsa_r0_65_portable", .r0 65 4160), ("fastpq_dsa_r0_65_portable", .r0 65 4992), ("fastpq_dsa_r0_65_portable", .r0 65 5824), ("fastpq_dsa_r0_65_portable", .r0 65 6656), ("fastpq_dsa_r0_65_portable", .r0 65 7488), ("fastpq_dsa_r0_65_portable", .r0 65 8320), ("fastpq_dsa_z_65_portable", .z 65 0), ("fastpq_dsa_z_65_portable", .z 65 832), ("fastpq_dsa_z_65_portable", .z 65 1664), ("fastpq_dsa_z_65_portable", .z 65 2496), ("fastpq_dsa_z_65_portable", .z 65 3328), ("fastpq_dsa_hint87_portable", .hint 87 0), ("fastpq_dsa_hint87_portable", .hint 87 1600), ("fastpq_dsa_hint87_portable", .hint 87 3200), ("fastpq_dsa_hint87_portable", .hint 87 4800), ("fastpq_dsa_hint87_portable", .hint 87 6400), ("fastpq_dsa_hint87_portable", .hint 87 8000), ("fastpq_dsa_hint87_portable", .hint 87 9600), ("fastpq_dsa_hint87_portable", .hint 87 11200), ("fastpq_dsa_r0_87_portable", .r0 87 5824), ("fastpq_dsa_r0_87_portable", .r0 87 6656), ("fastpq_dsa_r0_87_portable", .r0 87 7488), ("fastpq_dsa_r0_87_portable", .r0 87 8320), ("fastpq_dsa_r0_87_portable", .r0 87 9152), ("fastpq_dsa_r0_87_portable", .r0 87 9984), ("fastpq_dsa_r0_87_portable", .r0 87 10816), ("fastpq_dsa_r0_87_portable", .r0 87 11648), ("fastpq_dsa_z_87_portable", .z 87 0), ("fastpq_dsa_z_87_portable", .z 87 832), ("fastpq_dsa_z_87_portable", .z 87 1664), ("fastpq_dsa_z_87_portable", .z 87 2496), ("fastpq_dsa_z_87_portable", .z 87 3328), ("fastpq_dsa_z_87_portable", .z 87 4160), ("fastpq_dsa_z_87_portable", .z 87 4992)] := by decide +kernel
theorem own : ∀ e ∈ build.own, Port.Made e.1 (e.2.meaning build.T build.stack) := own_eq ▸
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_sample (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_sample (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_sample (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_sample (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_sample (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_eta (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Hand.dsa_eta (.refl _) (by decide)),
  List.forall_mem_cons.2 ⟨pack_eta2.does.made,
  List.forall_mem_cons.2 ⟨pack_eta4.does.made,
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨.hand (by decide +kernel) (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl),
  List.forall_mem_cons.2 ⟨ntt_small.does.made,
  List.forall_mem_cons.2 ⟨prepare_t1.does.made,
  List.forall_mem_cons.2 ⟨mask_ntt17.does.made,
  List.forall_mem_cons.2 ⟨mask_ntt19.does.made,
  List.forall_mem_cons.2 ⟨z_ntt44.does.made,
  List.forall_mem_cons.2 ⟨key_row44.does.made,
  List.forall_mem_cons.2 ⟨commit_row44.does.made,
  List.forall_mem_cons.2 ⟨(verify_row_44 (by decide) verify_row44_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_44 (by decide) verify_row44_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_44 (by decide) verify_row44_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_44 (by decide) verify_row44_terms.does).made,
  List.forall_mem_cons.2 ⟨z_ntt65.does.made,
  List.forall_mem_cons.2 ⟨key_row65.does.made,
  List.forall_mem_cons.2 ⟨commit_row65.does.made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_65 (by decide) verify_row65_terms.does).made,
  List.forall_mem_cons.2 ⟨z_ntt87.does.made,
  List.forall_mem_cons.2 ⟨key_row87.does.made,
  List.forall_mem_cons.2 ⟨commit_row87.does.made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨(verify_row_87 (by decide) verify_row87_terms.does).made,
  List.forall_mem_cons.2 ⟨prepare_t0.does.made,
  List.forall_mem_cons.2 ⟨windows2.does.made,
  List.forall_mem_cons.2 ⟨windows4.does.made,
  List.forall_mem_cons.2 ⟨(hint_44 (by decide) hint44_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_44 (by decide) hint44_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_44 (by decide) hint44_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_44 (by decide) hint44_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_44 (by decide) r0_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_44 (by decide) r0_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_44 (by decide) r0_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_44 (by decide) r0_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_44 (by decide) z_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_44 (by decide) z_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_44 (by decide) z_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_44 (by decide) z_44_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_65 (by decide) hint65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_65 (by decide) r0_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_65 (by decide) z_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_65 (by decide) z_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_65 (by decide) z_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_65 (by decide) z_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_65 (by decide) z_65_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(hint_87 (by decide) hint87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(r0_87 (by decide) r0_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_cons.2 ⟨(z_87 (by decide) z_87_terms.does).made,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa.Portable
theorem PQ.dsa_portable : ∃ K : PQ.Dsa.Keys, K.Sized ∧ PQ.Port.Proved PQ.Port.library fun _ : PQ.Perm => PQ.Dsa.api K "portable" :=
  open PQ.Dsa.Portable in ⟨_, PQ.Dsa.keys_sized _, proved ⟨own, transform_c.does.transform⟩ (PQ.Port.hashing PQ.Port.one136 PQ.Port.one168) top⟩
