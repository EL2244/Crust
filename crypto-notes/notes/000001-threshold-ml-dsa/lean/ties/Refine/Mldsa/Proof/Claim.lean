import Refine.Mldsa.Statement
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Exact
/-! # The parts of the claim, from the lemmas on single calls -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP mldsa Fips204 Rust

theorem verifies : Verifies := fun set pk ctx M sig oid =>
  ⟨verify_spec set pk ctx M sig, verify_hashed_spec set pk ctx oid M sig, verify_internal_spec set pk M sig⟩
theorem generates : Generates := fun set seed pk sk => spec_mono (keygen_spec set seed pk sk) <| by
  rintro ⟨done, pk', sk'⟩ ⟨h1, h2, h3⟩
  exact ⟨h1.trans and_assoc.symm, fun e => Prod.ext (h2 e).1 (h2 e).2, h3⟩
theorem signs : Signs := fun set sk ctx M rnd sig => spec_mono (sign_spec set sk ctx M rnd sig) <| by
  rintro ⟨done, r⟩ ⟨h1, h⟩
  exact ⟨h1.trans and_assoc.symm, h⟩
theorem expands : Expands := fun set k =>
  ⟨by simpa only [pkDecode] using public_expand_spec set k, by simpa only [skDecode] using signing_expand_spec set k⟩
theorem signsExpanded : SignsExpanded := fun key _ hk ctx M oid mu rnd sig =>
  ⟨signing_sign_spec key ctx M rnd sig hk, sign_hashed_spec key ctx oid M rnd sig hk, sign_mu_spec key mu rnd sig hk⟩
theorem verifiesExpanded : VerifiesExpanded := fun key _ hk =>
  ⟨fun ctx M sig => public_verify_spec key ctx M sig hk, fun mu sig => verify_mu_spec key mu sig hk,
    fun ct z w1 sig => spec_mono (assemble_total key ct z w1 sig hk) <| by
      rintro ⟨done, r⟩ ⟨h1, h⟩
      exact ⟨h1.trans (by simp only [and_assoc]), h⟩⟩

theorem recomputes : Recomputes := by
  intro key pk hk P A hA ct z w h hl hz hw hh c v
  constructor
  · unfold verify.PublicKey.estimate
    apply WP.spec_bind (challenge_exact key.set ct hl)
    rintro a ⟨ha, ea⟩
    refine spec_mono (estimate_for_spec key A a z w hk hA ha hz hw) fun r hr => ⟨hr.1, hr.2.1, ?_⟩
    rw [hr.2.2, ea]
  · unfold verify.PublicKey.recompute
    apply WP.spec_bind (challenge_exact key.set ct hl)
    rintro a ⟨ha, ea⟩
    refine spec_mono (recompute_for_spec key A a z h w hk hA ha hz hh hw) fun r hr => ⟨hr.2.1, ?_⟩
    rw [hr.2.2, ea]

theorem hashFree : HashFree :=
  ⟨isPublic_iff, fun _ _ _ _ _ z w1 _ hA _ hc => assemble_on z w1 hA hc, ⟨matrix_clone_spec, public_clone_spec⟩, with_matrix_spec,
    fun key _ A _ hk c hc => ⟨fun z w h hz hw hh =>
      ⟨estimate_for_on key A c z w hk hc hz hw,
        spec_mono (recompute_for_on key A c z h w hk hc hz hh hw) fun _ r => r.2⟩,
      fun ct z w1 sig => spec_mono (assemble_for_spec key A c ct z w1 sig hk hc) <| by
        rintro ⟨done, r⟩ ⟨h1, h⟩
        exact ⟨h1.trans (by simp only [and_assoc]), h⟩⟩⟩

theorem claim_holds : Claim := ⟨verifies, generates, signs, expands, signsExpanded, verifiesExpanded, recomputes, hashFree⟩

theorem assembled_verifies : AssembledVerifies := by
  intro key pk hk P mu ct z w1 sig0 sig hc e
  have h := (spec_ok _).1 (e ▸ assemble_total key ct z w1 sig0 hk)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (verify_mu_spec key mu sig hk)
  rw [er, hr.2 (Main.assembleSound _ (par_stock _) _ _ _ _ _ _ _ _ hk.1 hc (h.2.2 rfl))]

theorem meets_games : MeetsGames := by
  intro pk M sig e
  have h : verifyInternal ml65 real used (bytes pk.val) (bytes M.val) (bytes sig.val) = some true :=
    ((spec_ok _).1 (e ▸ verify_internal_spec .MlDsa65 pk M sig)).1 rfl
  obtain ⟨lp, ls, hH, hA⟩ := Verifier.verifyMu_needs h
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.1 hH
  obtain ⟨c, hc, -⟩ := (Verifier.verifyMu_iff lp ls hA hH.symm).1 h
  have lp' : (bytes pk.val).length = 1952 := lp.trans (by decide)
  exact ⟨A, hA, ((Main.agrees real used _ _ _ A (by decide) lp' hA (Option.isSome_iff_exists.2 ⟨c, by rw [sigDecode]; exact hc⟩)).1 h).2⟩

end Refine.Mldsa
