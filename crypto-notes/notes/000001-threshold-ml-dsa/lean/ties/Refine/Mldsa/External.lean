import Refine.Mldsa.Proof.Claim
/-! # The external verifiers and the games

The games judge a forgery on the formatted string M'. An application calls Verify on a context and a message, or
HashML-DSA.Verify on a context, an identifier and a digest. These claims join the two readings at ML-DSA-65, and give the
converse of MeetsGames. -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP mldsa Fips204 Rust

/-- The string M' of Algorithms 2 and 3 (first byte 0), and of Algorithms 4 and 5 (first byte 1). -/
def formatted (first : ℕ) (ctx rest : Bytes) : Bytes := integerToBytes first 1 ++ integerToBytes ctx.length 1 ++ ctx ++ rest
/-- The verifier of the games accepts sig on M', with SHAKE256 as its hash and the matrix of ExpandA. -/
def GamesAccept (pk M' sig : Bytes) : Prop :=
  ∃ A ∈ expandA ml65 real used (pkDecode ml65 pk).1, ∃ ct z h, sigDecode ml65 sig = (ct, z, some h) ∧
    Common.fixed real.out (Common.accepts (Common.call : Bytes → Common.P Common.Out) 55 (toPK pk A) M' (toSig ct z h)) = PMF.pure True

/-- What verify or verify_hashed accepts has a context of at most 255 bytes, and the games accept it on its M'. -/
def ExternalMeetsGames : Prop := ∀ (pk ctx M sig : Slice U8) (oid : Array U8 11#usize),
  (verify.verify .MlDsa65 pk ctx M sig = .ok true → ctx.val.length ≤ 255 ∧
    GamesAccept (bytes pk.val) (formatted 0 (bytes ctx.val) (bytes M.val)) (bytes sig.val)) ∧
  (verify.verify_hashed .MlDsa65 pk ctx oid M sig = .ok true → ctx.val.length ≤ 255 ∧
    GamesAccept (bytes pk.val) (formatted 1 (bytes ctx.val) (bytes oid.val ++ bytes M.val)) (bytes sig.val))
/-- The converse of MeetsGames: on a key and a signature of the right lengths, where SampleInBall ends within its bound,
verify_internal accepts what the games accept. -/
def GamesMeetCode : Prop := ∀ pk M sig : Slice U8, pk.val.length = 1952 → sig.val.length = 3309 →
  (sampleInBall ml65 real used (sigDecode ml65 (bytes sig.val)).1).isSome →
  GamesAccept (bytes pk.val) (bytes M.val) (bytes sig.val) → verify.verify_internal .MlDsa65 pk M sig = .ok true
/-- M' fixes its first byte, the context and the rest. So a new pair of context and message is a new M'. -/
def FormattedApart : Prop := ∀ (a b : ℕ) (c c' r r' : Bytes), a ≤ 1 → b ≤ 1 → c.length ≤ 255 → c'.length ≤ 255 →
  formatted a c r = formatted b c' r' → a = b ∧ c = c' ∧ r = r'

private theorem games {pk M' sig : Bytes} (h : verifyInternal ml65 real used pk M' sig = some true) : GamesAccept pk M' sig := by
  obtain ⟨lp, ls, hH, hA⟩ := Verifier.verifyMu_needs h
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.1 hH
  obtain ⟨c, hc, -⟩ := (Verifier.verifyMu_iff lp ls hA hH.symm).1 h
  have lp' : pk.length = 1952 := lp.trans (by decide)
  exact ⟨A, hA, ((Main.agrees real used _ _ _ A (by decide) lp' hA (Option.isSome_iff_exists.2 ⟨c, by rw [sigDecode]; exact hc⟩)).1 h).2⟩

theorem externalMeetsGames : ExternalMeetsGames := by
  intro pk ctx M sig oid
  constructor <;> intro e
  · have h := ((spec_ok _).1 (e ▸ verify_spec .MlDsa65 pk ctx M sig)).1 rfl
    rw [Fips204.verify] at h
    split at h
    · cases h
    rename_i c
    obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.1 h
    obtain rfl := Option.some.inj ev
    exact ⟨by simpa using c, games hv⟩
  · have h := ((spec_ok _).1 (e ▸ verify_hashed_spec .MlDsa65 pk ctx oid M sig)).1 rfl
    rw [hashVerify] at h
    split at h
    · cases h
    rename_i c
    obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.1 h
    obtain rfl := Option.some.inj ev
    exact ⟨by simpa using c, games (by rw [formatted, ← List.append_assoc]; exact hv)⟩

theorem gamesMeetCode : GamesMeetCode := by
  intro pk M sig lp ls hc ⟨A, hA, h⟩
  obtain ⟨r, e, hr⟩ := spec_imp_exists (verify_internal_spec .MlDsa65 pk M sig)
  rw [e, hr.2 ((Main.agrees real used _ _ _ A (by decide) (by simpa using lp) hA hc).2 ⟨by simpa using ls, h⟩)]

private theorem one (n : ℕ) : integerToBytes n 1 = [Fin.ofNat 256 n] := by
  simp [integerToBytes]
theorem formattedApart : FormattedApart := by
  intro a b c c' r r' ha hb hc hc' e
  simp only [formatted, one, List.cons_append, List.nil_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  obtain ⟨e1, e2, e3⟩ := e
  exact ⟨by omega, List.append_inj e3 (by omega)⟩
end Refine.Mldsa
