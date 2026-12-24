import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.Lengths
/-!
Wire length bounds: under size hypotheses, generated keys and simulated requests are under 2^20 bytes with well-formed
proofs; each `SuiteId` meets `Small`.
-/
namespace Sylvanite
open Params Hash

namespace Consts
open Nizk Final Suite Seeding
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

theorem len_body (pk) : (C.bodyWords pk).length = C.nBody := by
  simp only [bodyWords, List.length_append, length_matWords, nBody]
  congr 3

variable {C c k}

omit [Fintype K] in
theorem cl_sizes (h : C.Fits) (s : C.Small c k) :
    (C.clCodec c).Sizes c.l (clMsg c) (clParts c) (clLeaf c) (2 ^ 19) where
  msg i a ws e := by
    unfold clMsg
    rcases a with a | a | a | a <;>
      simp only [clCodec, TailA.codec, TailA.wire, TailA.encMsg, Option.ite_none_right_eq_some,
        Option.some.injEq] at e
    · obtain ⟨-, rfl⟩ := e; simp [len_packF, rowMajor]; omega
    · have := len_encZ e.2; omega
    · obtain ⟨-, rfl⟩ := e; simp [len_packF]; omega
    · obtain ⟨-, rfl⟩ := e; simp [len_packF, rowMajor]
  parts ps e := (len_encParts ..).trans_le (e ▸ le_rfl)
  leaf v := by simp [clCodec, TailA.codec, TailA.wire, encLeaf, len_packF, clLeaf]
  st a b e := by
    obtain rfl := Option.some.inj e
    have := a.tag.1.2; have := length_encD a.kid; have := h.e; have := s.ct
    simp [len_frame, Ct.length_enc]; omega

omit [Fintype K] in
theorem pk_sizes (s : C.Small c k) :
    (C.pkCodec k).Sizes k.l (pkMsg k) (pkParts k) (pkLeaf k) (2 ^ 20) where
  msg i a ws e := by
    unfold pkMsg
    rcases a with a | a | a <;>
      simp only [pkCodec, TailB.codec, TailB.wire, TailB.encMsg, Option.ite_none_right_eq_some,
        Option.some.injEq] at e
    · obtain ⟨-, rfl⟩ := e; simp [len_packF, rowMajor]; omega
    · have := len_encZ e.2; omega
    · obtain ⟨-, rfl⟩ := e; simp [len_packF, rowMajor]
  parts ps e := (len_encParts ..).trans_le (e ▸ le_rfl)
  leaf v := by simp [pkCodec, TailB.codec, TailB.wire, encLeaf, len_packF, pkLeaf]
  st a b e := by
    obtain rfl := Option.some.inj e
    have := s.body
    simp [len_body]; omega

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
include h f s

open Classical in
theorem cl_prove_short {H st key w m π}
    (e : some π ∈ (((C.full c k).cl.prove st key w m).eval H).support) :
    (C.clCodec c).Wf c.l π ∧ ((C.clCodec c).words π).length ≤ 2 ^ 16 := by
  obtain ⟨r, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
  replace e := prove_of_mem (P := (c.tail C.hashes).iop.comap (·, key)) e
  have hl : ∀ x S, ((c.tail C.hashes).iop.comap (·, key)).pos x = some S → S.length = c.l :=
    fun _ _ e => (Sampler.run_queries e).2.2
  have wf : (C.clCodec c).Wf c.l π := Codec.wf_of_prove (c := C.clCodec c) rfl le_rfl hl
    (fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r) _ e
  have h1 := (cl_sizes h s).words (clCodec_ok h f) wf
  have h2 : π.sibs.length ≤ c.l * c.logN := Iop.sibs_of_prove hl _ e
  have h3 := s.cl
  exact ⟨wf, by change _ ≤ num(digestWords + 1) + (c.μ + 3) * _ + _ + _ at h1; omega⟩

open Classical in
theorem pk_prove_short {H pk A w m π}
    (e : some π ∈ (((C.full c k).pk.prove pk A w m).eval H).support) :
    (C.pkCodec k).Wf k.l π ∧ C.nBody + ((C.pkCodec k).words π).length < 2 ^ 17 - 1 := by
  obtain ⟨r, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
  replace e := prove_of_mem (P := (k.tail C.hashes).iop.comap (·, A)) e
  have hl : ∀ x S, ((k.tail C.hashes).iop.comap (·, A)).pos x = some S → S.length = k.l :=
    fun _ _ e => (Sampler.run_queries e).2.2
  have wf : (C.pkCodec k).Wf k.l π := Codec.wf_of_prove (c := C.pkCodec k) rfl le_rfl hl
    (fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r) _ e
  have h1 := (pk_sizes s).words (pkCodec_ok h f) wf
  have h2 : π.sibs.length ≤ k.l * k.logD := Iop.sibs_of_prove hl _ e
  have h3 := s.body
  exact ⟨wf, by change _ ≤ num(digestWords + 1) + 3 * _ + _ + _ at h1; omega⟩

omit h f s in
variable (C c k) in
/-- The encodings of SPEC 9 for these proof systems. -/
noncomputable abbrev wire : (C.full c k).Codec :=
  C.codec _ (C.clCodec c).words (C.pkCodec k).words

omit h f s in
theorem len_wire_pk (a) :
    ((C.wire c k).pk a).length = 2 + 8 * (C.nBody + ((C.pkCodec k).words a.2).length) := by
  change (C.header ++ bytes (C.bodyWords a.1 ++ _)).length = _
  rw [List.length_append, length_bytes, List.length_append, C.len_body a.1]; rfl

omit h f s in
theorem len_wire_req (r) :
    ((C.wire c k).req r).length = 8 * P.ctWords + 8 * ((C.clCodec c).words r.π).length := by
  change (Ct.enc (P := P) r.ct ++ bytes _).length = _
  rw [List.length_append, length_bytes, Ct.length_enc (P := P) r.ct]

omit h f s in
theorem cut_of_lt {b : Final.Bytes} (e : b.length < 2 ^ 20) : Final.cut b = b := if_pos e

/-- A generated key is short. -/
theorem cut_pk {H seed a sk} (e : ((C.seeded c k).keyGen seed).val H = some (some (a, sk))) :
    ((C.wire c k).pk (sk.pk, sk.π)).length < 2 ^ 20 ∧ ((C.pkCodec k).words sk.π).length < 2 ^ 17 ∧
      (C.pkCodec k).Wf k.l sk.π := by
  obtain ⟨-, -, -, -, ⟨m, hπ⟩, -⟩ := Seeding.keyFacts (full_supported C c k) e
  obtain ⟨wf, h1⟩ := pk_prove_short h f s hπ
  exact ⟨by rw [len_wire_pk]; dsimp only; omega, by omega, wf⟩

/-- So is a simulated request. -/
theorem cut_dummy {H ck tag n req z}
    (e : (n, some (req, z)) ∈ (((C.full c k).dummyBlind ck tag).eval H).support) :
    ((C.wire c k).req req).length < 2 ^ 20 ∧ (C.clCodec c).Wf c.l req.π := by
  simp only [dummyBlind, Comp.eval_bind, eval_hash, PMF.pure_bind] at e
  split at e
  swap; · simp at e
  rw [eval_liftCl] at e
  replace e := Dummy.mem_retryN e
  simp only [dummyAttempt, Comp.eval_bind, Comp.eval_coin, PMF.mem_support_bind_iff] at e
  obtain ⟨_ | x, -, e⟩ := e
  · simp at e
  simp only [Comp.eval_bind, PMF.mem_support_bind_iff] at e
  obtain ⟨_ | π, hπ, e⟩ := e
  · simp at e
  dsimp only at e
  split_ifs at e with hs
  swap; · simp at e
  simp at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨wf, h1⟩ := cl_prove_short h f s hπ
  have := s.ct
  exact ⟨by rw [len_wire_req]; dsimp only; omega, wf⟩

end Consts

namespace Suites
open Nizk
set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.small (s : SuiteId) : s.C.Small s.cl s.key := by cases s <;> (constructor <;> decide +kernel)
end Suites
end Sylvanite
