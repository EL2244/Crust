import Aggregate.Built.Statement
import Digest.Main
import Fips204.Witness.Run.Verify65
open Aggregate.Iop.KeyLists

/-! # A witness: a list that registration takes, and digits that give a valid signature under its key -/

noncomputable section
namespace Aggregate.Built
open Classical Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Fips204 Fips204.Witness

/-- Some submission is admitted and asserts a pair, and digits in range give a valid signature on that pair. The key and
the signature are a published test vector. -/
def Playable : Prop := ∀ F b, ∃ T lists o e X, (form F b onRequest).admitted T lists o ∧
  e ∈ (form F b onRequest).asserts o ∧ Digest.InRange X ∧ Valid (mldsa65 real b) e.1 e.2 (signatureOf real e.1 e.2 X)

theorem some_matrix : ∃ x : Digest.Stream, (Digest.matrixOf x).isSome := by
  have gen (n : ℕ) : ((List.ofFn fun _ : Fin n => (0 : Fin (2 ^ 48)).val % 2 ^ 46).filter (· < Digest.P)).length = n := by
    rw [List.ofFn_const, List.filter_replicate_of_pos (by decide), List.length_replicate]
  refine ⟨fun _ => 0, ?_⟩
  rw [Digest.matrixOf, if_neg (by rw [Digest.kept, gen]; norm_num), Option.isSome_some]

theorem some_signature : ∃ pk M sig, verifyInternal ml65 real .least pk M sig = some true := by
  have gen (c : VerifyCase) (h : c.Gives ml65 c.msg true) : ∃ M, verifyInternal ml65 real .least c.pk M c.sig = some true := by
    rw [VerifyCase.Gives, verify] at h
    split_ifs at h
    · cases h
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨_, h1⟩
  exact (gen verify65 (verifies_spec (.inr (.inl rfl)) verify65_check)).elim fun M h => ⟨_, M, _, h⟩

theorem playable : Playable := by
  intro F b
  obtain ⟨pk, M, sig, hv⟩ := some_signature
  obtain ⟨X, -, hX, hu⟩ := Digest.Main.packing real .least pk M sig hv
  have parts : pk.length = 1952 ∧ ∃ A, expandA ml65 real .least (pkDecode ml65 pk).1 = some A := by
    simp only [verifyInternal, verifyMu, bind, pure] at hv
    split_ifs at hv with hl
    · cases hv
    refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), ?_⟩
    split at hv
    · exact (Option.bind_eq_some_iff.1 hv).imp fun A a => a.1
    · cases hv
  obtain ⟨len, A, hA⟩ := parts
  have ends : ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := ⟨_, by rw [hA]; rfl⟩
  have same : expandA ml65 real (reach real pk) (pkDecode ml65 pk).1 = some A := by
    rw [reach, dif_pos ends]
    obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 ends.choose_spec
    rw [hA', (expandA_keeps _).unique hA' hA]
  obtain ⟨x, zero⟩ := some_matrix
  refine ⟨fun _ => x, [(.inl [(pk, 1)], (0 : Salt))], ⟨[(pk, 1)], 0, cut [], .each [[(0, M)]], []⟩, (pk, M), X,
    ⟨.inl (List.mem_singleton.2 rfl), ?_, fun k hk => ?_⟩, List.mem_singleton.2 rfl, hX, .least, ?_⟩
  · simp [Mod.Scheme.Refuses, KeyLists.Refuses, len]
  · obtain rfl := List.mem_singleton.1 hk
    exact ⟨zero, ends⟩
  · have : signatureOf real pk M X = sig := by
      rw [← hu, signatureOf]
      simp only [Digest.unpack, same, hA]
    simp only [this]; exact hv

end Aggregate.Built
