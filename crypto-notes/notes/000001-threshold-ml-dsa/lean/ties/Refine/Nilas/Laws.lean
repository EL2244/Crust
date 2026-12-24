import Refine.Nilas.Proof.Bodies
import Refine.Nilas.Witness
import Refine.Nilas.Witness.Stock
import Fips204.Witness.Positive
/-! # Laws on the calls of ML-DSA, for the crate's own bodies -/
noncomputable section
namespace Refine.Nilas.Laws
open Aeneas Aeneas.Std Result Common Fips204 Fips204.Witness Refine.Nilas.Code
open Refine.Mldsa (par)

/-- Where the crate's Verify under a listed key of ML-DSA-65 takes a signature, so does its stock Verify. -/
theorem widerCalls (pk ctx m σ : Slice U8) (h : nilas_hash.ext.verify .MlDsa65 pk ctx m σ = ok true) :
    nilas_hash.ext.verify_stock pk ctx m σ = ok true := by
  obtain ⟨b, e, hb⟩ := WP.spec_imp_exists (verify_body .MlDsa65 pk ctx m σ)
  obtain ⟨c, e', hc⟩ := WP.spec_imp_exists (stock_body pk ctx m σ)
  obtain rfl : b = true := by simpa [e] using h
  rw [e', hc.2 (hb.1 rfl).2]

/-- Each identity key that the crate makes from a seed has the length of its parameter set. -/
theorem keyLength (s seed id) (h : s ≠ .MlDsa44) (e : @nilas.certificate.Identity.from_seed made s seed = ok (some id)) :
    id.public.val.length = if setNo s = 65 then 1952 else 2592 := by
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (keygen_body s seed)
  have er : @nilas.ext.keygen made s seed = ok r := er
  unfold nilas.certificate.Identity.from_seed at e
  rw [er] at e
  rcases r with _ | ⟨pk, sk⟩
  · simp at e
  obtain rfl : _ = id := by simpa using e
  have l := ((Fips204.correct _ (stock_par s) _ _ _ _).1 _ (Option.filter_eq_some_iff.1 hr.symm).1).1
  rw [Rust.bytes_length] at l
  cases s <;> first | exact absurd rfl h | exact l

/-- On oracles that are the standard's, stock Verify takes all that Verify under a listed key of ML-DSA-65 takes, for all bytes. -/
theorem wider {X O} (re : IsStandard X O) (pk m σ) (h : O.verify 65 pk m σ = true) : O.verify 0 pk m σ = true :=
  (re.stock pk m σ).2 ((re.verify .MlDsa65 pk m σ).1 h).2

/-- The oracles on which the crate's bodies run give keys and signatures that fit a vector, and meet `Calls.wider`. -/
theorem met (domain) : ∃ O : Oracles, O.domain = domain ∧ IsReal O ∧ Runs made O ∧ Short O ∧
    ∀ pk m σ, O.verify 65 pk m σ = true → O.verify 0 pk m σ = true := by
  have re := real_isReal domain
  have big := Witness.max_ge
  have lens (s) : (par s).pkLen ≤ 2 ^ 32 - 1 ∧ (par s).skLen ≤ 2 ^ 32 - 1 ∧ (par s).sigLen ≤ 2 ^ 32 - 1 := by cases s <;> decide
  refine ⟨_, rfl, re, real_runs domain, ⟨fun s seed k hk => ?_, fun s sk m rnd σ hσ => ?_⟩,
    wider re.toIsStandard⟩
  · obtain ⟨l1, l2, -⟩ := (Fips204.correct _ (stock_par _) _ _ k.1 k.2).1 _ (Option.filter_eq_some_iff.1 hk).1
    have := lens (setOf s)
    omega
  · have hσ : (if _ then _ else none) = some σ := hσ
    split at hσ
    · have := sign_length (stock_par _) hσ
      have := lens (setOf s)
      omega
    · cases hσ

/-- The table that holds the first 1,024 bytes of SHAKE256 at each input, in the four blocks that the layout places. -/
def shaken (Λ : Layout) (y : Bytes) : Out := fun i => real.H (Λ.e.symm y).1 (256 * (Λ.e.symm y).2.val + i.val)
theorem near (Λ : Layout) : Near1024 (xofOf (Λ.long (shaken Λ)) real.G) real := by
  refine ⟨rfl, fun y i hi => ?_⟩
  simp only [xofOf, dif_pos hi, Layout.long, shaken, Equiv.symm_apply_apply]
  exact congrArg _ (Nat.div_add_mod i 256)
theorem near_sign {X X' : Xof} (h : Near1024 X X') (s sk M rnd) :
    signInternal (par s) X Mldsa.used sk M rnd = signInternal (par s) X' Mldsa.used sk M rnd := by
  have l : (par s).lambda / 4 ≤ 1024 := by cases s <;> decide
  have m : 32 * (1 + bitlen ((par s).gamma1 - 1)) ≤ 1024 := by cases s <;> decide
  have a : @attempt (par s) X Mldsa.used = @attempt (par s) X' Mldsa.used := by
    funext A s1 s2 t0 mu r k
    have e : expandMask (par s) X r k = expandMask (par s) X' r k := by simp only [expandMask, near_h h m]
    unfold attempt; dsimp only
    rw [e, near_h h l, near_ball h (by decide : Mldsa.used.ball ≤ 1024)]
  simp only [signInternal, signMu, near_h h (by norm_num : 64 ≤ 1024), expandA_congr h.1, a]

/-- On the table of SHAKE256 the programs `K` give what KeyGen, Sign and Verify of `O` give at the set `s`. -/
def Gives (Λ : Layout) (K : Keys) (s : mldsa.params.Set) (O : Oracles) : Prop :=
  (∀ seed, fixed (shaken Λ) (K.keygen seed) = .pure (O.keygen (setNo s) seed)) ∧
  (∀ sk m rnd, sk.length = (par s).skLen → fixed (shaken Λ) (K.sign sk m rnd) = .pure (O.sign (setNo s) sk m rnd)) ∧
  ∀ pk m σ, fixed (shaken Λ) ((Mldsa.Filled (par s) pk ∧ ·) <$> K.verify pk m σ) = .pure (O.verify (setNo s) pk m σ = true)
theorem gives {Λ K s O} (re : IsReal O) (h : K.Standard real.G Λ (par s)) : Gives Λ K s O := by
  obtain ⟨k, g, v⟩ := h (shaken Λ)
  refine ⟨fun seed => ?_, fun sk m rnd l => ?_, fun pk m σ => ?_⟩
  · rw [k, near_keyGen (near Λ) (by decide), re.keygen]; rfl
  · rw [g, near_sign (near Λ), re.sign, if_pos l]
  · rw [Threshold.Witness.fixed_map, v, PMF.pure_map, near_verify (near Λ) (by decide) (by cases s <;> decide),
      propext (re.verify s pk m σ)]

/-- Programs that compute FIPS 204 on each table and call `H` at most 36,008 times give the values of the oracles on which the crate's
bodies run. -/
theorem bounded (domain) : ∃ O : Oracles, O.domain = domain ∧ Runs made O ∧ ∀ Λ T row s, ∃ K : Keys,
    K.Standard real.G Λ (par s) ∧ Nilas.Bounded (Setting.I ⟨T, row, K, s⟩) 36008 ∧ Gives Λ K s O :=
  ⟨_, rfl, real_runs domain, fun Λ T row s =>
    let ⟨K, h, b, _⟩ := stockLive.2 Λ T row s real.G; ⟨K, h, b, gives (real_isReal domain) h⟩⟩
end Refine.Nilas.Laws
