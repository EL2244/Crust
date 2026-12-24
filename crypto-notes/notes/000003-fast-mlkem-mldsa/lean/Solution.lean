import Challenge
import Proof.Kem.Proved.avx2
import Proof.Kem.Proved.avx512y
import Proof.Kem.Proved.avx512
import Proof.Kem.Proved.zen
import Proof.Kem.Proved.neon
import Proof.Kem.Proved.sha3
import Proof.Kem.Proved.v2
import Proof.Kem.Proved.apple
import Proof.Dsa.Proved.avx2
import Proof.Dsa.Proved.avx512y
import Proof.Dsa.Proved.avx512
import Proof.Dsa.Proved.zen
import Proof.Dsa.Proved.neon
import Proof.Dsa.Proved.sha3
import Proof.Dsa.Proved.v2
import Proof.Dsa.Proved.apple
import Proof.Sha3.Proved.avx2
import Proof.Sha3.Proved.avx512y
import Proof.Sha3.Proved.avx512
import Proof.Sha3.Proved.zen
import Proof.Sha3.Proved.neon
import Proof.Sha3.Proved.sha3
import Proof.Sha3.Proved.v2
import Proof.Sha3.Proved.apple
import Proof.Port.KemProved
import Proof.Port.Sha3Proved
import Proof.Port.Run.Dsa.Proved
import Proof.Left.Tidy.avx2
import Proof.Left.Tidy.avx512y
import Proof.Left.Tidy.avx512
import Proof.Left.Tidy.zen
import Proof.Left.Tidy.neon
import Proof.Left.Tidy.sha3
import Proof.Left.Tidy.v2
import Proof.Left.Tidy.apple
import Proof.Left.Cleared
import Proof.Join.Targets
import Proof.Twin.DsaSame
import Proof.Edge.Modes
import Proof.Api.All
import Proof.Api.Modes
import Proof.Top.Linking
import Proof.Top.Watched
import Proof.Plain.Files
import Proof.Twin.KemSame
import Proof.Twin.Sha3
import Proof.Bytes.Files
import Proof.Bytes.Moved
import Proof.Top.Frames
import Proof.Stack.Calls
import Proof.Stack.X86
import Proof.Stack.A64
import Proof.Read.avx2
import Proof.Read.avx512y
import Proof.Read.avx512
import Proof.Read.zen
import Proof.Read.neon
import Proof.Read.sha3
import Proof.Read.v2
import Proof.Read.apple
import Proof.Read.portable
import Proof.Read.keccak_portable
import Proof.Read.kem_portable
import Proof.Read.dsa_portable
import Proof.Read.dsa_sample_portable
import Proof.Read.wipe_portable
import Proof.Read.init
import Proof.Read.api_x86
import Proof.Read.api_a64
namespace Solution
open PQ

theorem kem_avx2 : Challenge.kem_avx2 := let ⟨_, h⟩ := PQ.kem_avx2; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.avx2 Join.kem_proper) h.real⟩⟩
theorem kem_avx512y : Challenge.kem_avx512y := let ⟨_, h⟩ := PQ.kem_avx512y; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.avx512y Join.kem_proper) h.real⟩⟩
theorem kem_avx512 : Challenge.kem_avx512 := let ⟨_, h⟩ := PQ.kem_avx512; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.avx512 Join.kem_proper) h.real⟩⟩
theorem kem_zen : Challenge.kem_zen := let ⟨_, h⟩ := PQ.kem_zen; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.zen Join.kem_proper) h.real⟩⟩
theorem kem_neon : Challenge.kem_neon := let ⟨_, h⟩ := PQ.kem_neon; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.neon Join.kem_proper) h.real⟩⟩
theorem kem_sha3 : Challenge.kem_sha3 := let ⟨_, h⟩ := PQ.kem_sha3; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.sha3 Join.kem_proper) h.real⟩⟩
theorem kem_v2 : Challenge.kem_v2 := let ⟨_, h⟩ := PQ.kem_v2; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.v2 Join.kem_proper) h.real⟩⟩
theorem kem_apple : Challenge.kem_apple := let ⟨_, h⟩ := PQ.kem_apple; ⟨_, Build.Holds.matches (Twin.Kem.raised _ _) ⟨h, Join.joined (Join.apple Join.kem_proper) h.real⟩⟩
theorem dsa_avx2 : Challenge.dsa_avx2 := Twin.Dsa.holds (PQ.dsa_avx2.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx2 Join.dsa_proper) h.2.real⟩)
theorem dsa_avx512y : Challenge.dsa_avx512y := Twin.Dsa.holds (PQ.dsa_avx512y.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx512y Join.dsa_proper) h.2.real⟩)
theorem dsa_avx512 : Challenge.dsa_avx512 := Twin.Dsa.holds (PQ.dsa_avx512.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx512 Join.dsa_proper) h.2.real⟩)
theorem dsa_zen : Challenge.dsa_zen := Twin.Dsa.holds (PQ.dsa_zen.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.zen Join.dsa_proper) h.2.real⟩)
theorem dsa_neon : Challenge.dsa_neon := Twin.Dsa.holds (PQ.dsa_neon.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.neon Join.dsa_proper) h.2.real⟩)
theorem dsa_sha3 : Challenge.dsa_sha3 := Twin.Dsa.holds (PQ.dsa_sha3.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.sha3 Join.dsa_proper) h.2.real⟩)
theorem dsa_v2 : Challenge.dsa_v2 := Twin.Dsa.holds (PQ.dsa_v2.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.v2 Join.dsa_proper) h.2.real⟩)
theorem dsa_apple : Challenge.dsa_apple := Twin.Dsa.holds (PQ.dsa_apple.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.apple Join.dsa_proper) h.2.real⟩)
theorem sha3_avx2 : Challenge.sha3_avx2 := PQ.sha3_avx2.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx2 Join.sha3_proper) h.2.real⟩
theorem sha3_avx512y : Challenge.sha3_avx512y := PQ.sha3_avx512y.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx512y Join.sha3_proper) h.2.real⟩
theorem sha3_avx512 : Challenge.sha3_avx512 := PQ.sha3_avx512.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.avx512 Join.sha3_proper) h.2.real⟩
theorem sha3_zen : Challenge.sha3_zen := PQ.sha3_zen.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.zen Join.sha3_proper) h.2.real⟩
theorem sha3_neon : Challenge.sha3_neon := PQ.sha3_neon.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.neon Join.sha3_proper) h.2.real⟩
theorem sha3_sha3 : Challenge.sha3_sha3 := PQ.sha3_sha3.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.sha3 Join.sha3_proper) h.2.real⟩
theorem sha3_v2 : Challenge.sha3_v2 := PQ.sha3_v2.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.v2 Join.sha3_proper) h.2.real⟩
theorem sha3_apple : Challenge.sha3_apple := PQ.sha3_apple.imp fun _ h => ⟨h.1, h.2, Join.joined (Join.apple Join.sha3_proper) h.2.real⟩
theorem kem_portable : Challenge.kem_portable := let ⟨_, h⟩ := PQ.kem_portable; ⟨_, h.matches (Twin.Kem.raised _ _)⟩
theorem dsa_portable : Challenge.dsa_portable := Twin.Dsa.proved PQ.dsa_portable
theorem sha3_portable : Challenge.sha3_portable := PQ.sha3_portable
theorem enter : Challenge.enter := ⟨Edge.enter_x86, Edge.enter_dit, Edge.enter_dit_sb⟩
theorem leave : Challenge.leave := ⟨Edge.leave_sse2, Edge.leave_avx2, Edge.leave_avx512, Edge.leave_dit, Edge.leave_neon⟩
theorem fences : Challenge.fences := Edge.fences
theorem api : Challenge.api := Api.api
theorem init : Challenge.init := Api.init
theorem prepared : Challenge.prepared := Api.prepared
theorem hashing : Challenge.hashing := fun A h => Api.hashes (Api.api A h).2.2
theorem modes : Challenge.modes := Api.modes
theorem linking : Challenge.linking := Top.linking
theorem reading : Challenge.reading := by
  delta Challenge.reading
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Read.avx2, Read.avx512y, Read.avx512, Read.zen, Read.neon, Read.sha3, Read.v2, Read.apple, Read.portable, Read.keccak_portable, Read.kem_portable,
    Read.dsa_portable, Read.dsa_sample_portable, Read.wipe_portable, Read.init, Read.api_x86, Read.api_a64⟩
theorem watched : Challenge.watched := fun p h => ⟨Top.watched p h, Top.plain p h⟩
theorem executes : Challenge.executes := ⟨rfl, fun x h => ⟨(Bytes.checked x h).executes, (Bytes.checked x h).barriers⟩⟩
theorem fetched : Challenge.fetched := fun _ _ _ h => Bytes.fetched (Bytes.among rfl h) fun x h => (Bytes.checked x h).executes
theorem edges : Challenge.edges := fun x h => (Bytes.checked x h).leaf
theorem moves : Challenge.moves := Bytes.moves
theorem frames : Challenge.frames := Frames.all
theorem depth : Challenge.depth := fun _ _ _ _ _ _ F h u _ _ _ _ _ _ => F.gauged h u
theorem calls : Challenge.calls := Stack.calls
theorem stack_x86 : Challenge.stack_x86 := Stack.x86
theorem stack_a64 : Challenge.stack_a64 := Stack.a64
theorem left_avx2 : Challenge.left_avx2 := Left.avx2.tidy
theorem left_avx512y : Challenge.left_avx512y := Left.avx512y.tidy
theorem left_avx512 : Challenge.left_avx512 := Left.avx512.tidy
theorem left_zen : Challenge.left_zen := Left.zen.tidy
theorem left_neon : Challenge.left_neon := Left.neon.tidy
theorem left_sha3 : Challenge.left_sha3 := Left.sha3.tidy
theorem left_v2 : Challenge.left_v2 := Left.v2.tidy
theorem left_apple : Challenge.left_apple := Left.apple.tidy
theorem cleared : Challenge.cleared := Api.cleared
theorem fips202 : Challenge.fips202 := ⟨Twin.permutation_real, Twin.functions_real,
  fun _ hk M => ⟨fun _ _ => Sha3.output_take hk M, Sha3.output_states hk M⟩, fun M =>
  ⟨Sha3.output_real _ M _ (by decide), Sha3.output_real _ M _ (by decide), Sha3.output_real _ M _ (by decide), Sha3.output_real _ M _ (by decide),
    fun n => ⟨Sha3.output_real _ M n (by decide), Sha3.output_real _ M n (by decide)⟩⟩⟩

end Solution
