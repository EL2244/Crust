import Fips204.Statement.Interface
import Fips204.Proof.Transform
import Fips204.Proof.Canonical
import Fips204.Proof.RoundTrips
import Fips204.Proof.Assemble
import Fips204.Proof.Correct
/-! # What the verifier checks, and the step Assemble -/
namespace Fips204
open Finset
variable {p : Params} {X : Xof} {b : Bound}

theorem approximation_eq (A : Vector (Vector Rq p.l) p.k) (z : Vector R p.l) (c : R) (t1 : Vector R p.k) :
    (sub (matrixVectorNTT A ((modq z).map ntt)) (scalarVectorNTT (ntt (toRq c))
      ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt = approximation p A z c t1 := by
  rw [intt_sub, matrixVectorNTT_intt, scalar_intt]; rfl

theorem verifyMu_eq (pk mu sig : Bytes) : verifyMu p X b pk mu sig =
    if pk.length ≠ p.pkLen ∨ sig.length ≠ p.sigLen then some false else (sigDecode p sig).2.2.elim (some false) fun h =>
      (expandA p X b (pkDecode p pk).1).bind fun A => (sampleInBall p X b (sigDecode p sig).1).bind fun c =>
        some (decide (norm (sigDecode p sig).2.1 < p.gamma1 - p.beta ∧ (sigDecode p sig).1 = X.h (mu ++
          w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h (approximation p A (sigDecode p sig).2.1 c (pkDecode p pk).2)))
            (p.lambda / 4))) := by
  unfold verifyMu
  split
  · rfl
  · generalize sigDecode p sig = s
    obtain ⟨ct, z, _ | h⟩ := s
    · rfl
    · simp only [Option.elim_some, approximation_eq]; rfl

theorem checks : Checks := by
  intro p X b pk mu sig A c hA hc
  rw [verifyMu_eq]
  by_cases hl : pk.length ≠ p.pkLen ∨ sig.length ≠ p.sigLen
  · refine ⟨false, if_pos hl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, -⟩; exact hl.elim (· h1) (· h2)
  rw [if_neg hl]
  push Not at hl
  rcases hs : sigDecode p sig with ⟨ct, z, _ | h⟩
  · refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨-, -, ct', z', h', e, -⟩; cases e
  · rw [Option.mem_def] at hA hc
    rw [hs] at hc
    refine ⟨_, by simp only [Option.elim_some, hA, hc, Option.bind_some]; rfl, ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨n, e⟩; exact ⟨hl.1, hl.2, ct, z, h, rfl, n, e⟩
    · rintro ⟨-, -, ct', z', h', e, n, e'⟩
      obtain ⟨rfl, rfl, rfl⟩ : ct' = ct ∧ z' = z ∧ h' = h := by simpa using e.symm
      exact ⟨n, e'⟩

/-! ## Assemble -/

theorem centre_modq_of {n : ℕ} (z : Vector Rq n) : modq (centre z) = z := modq_centre z
theorem assemble_eq (pk ct : Bytes) (z : Vector Rq p.l) (w1 : Vector R p.k) : assemble p X b pk ct z w1 =
    if norm (centre z) ≥ p.gamma1 - p.beta then none else (expandA p X b (pkDecode p pk).1).bind fun A =>
      (sampleInBall p X b ct).bind fun c =>
        let v := approximation p A (centre z) c (pkDecode p pk).2
        if Vector.zipWith (Vector.zipWith (useHint p)) (hintFor p w1 v) v ≠ w1 then none
        else if weight (hintFor p w1 v) > p.omega then none else some (sigEncode p ct (centre z) (hintFor p w1 v)) := by
  unfold assemble
  by_cases hz : norm (centre z) ≥ p.gamma1 - p.beta
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, ← approximation_eq, modq_centre]
    cases expandA p X b (pkDecode p pk).1 <;> cases sampleInBall p X b ct <;> try rfl

theorem centre_within (hp : Stock p) {z : Vector Rq p.l} (h : norm (centre z) < p.gamma1 - p.beta) :
    Within (-p.gamma1) p.gamma1 (centre z) := fun i j => by
  have := (norm_lt _ (by omega)).1 h i j
  constructor <;> omega

theorem assembleSound : AssembleSound := by
  intro p hp X b pk mu ct z w1 sig hpk hct e
  rw [assemble_eq] at e
  split at e
  · cases e
  rename_i hz; push Not at hz
  obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  · cases e
  rename_i hw; push Not at hw
  split at e
  · cases e
  rename_i hn; push Not at hn
  obtain rfl := Option.some.inj e
  have lct : ct.length = p.lambda / 4 := by rw [hct]; exact h_length _ _
  obtain ⟨hl, hd⟩ := sigDecode_sigEncode hp ct (centre z) _ lct (centre_within hp hz) hn
  rw [verifyMu_eq, if_neg (by push Not; exact ⟨hpk, hl⟩), hd]
  simp only [Option.elim_some, hA, hc, Option.bind_some, hw, ← hct]
  simp [hz]

/-- A set hint moves the cell: UseHint(1, r) differs from HighBits(r). -/
theorem useHint_true_ne (hp : Stock p) (r : Fq) : useHint p true r ≠ highBits p r := by
  have := r.val_lt
  rcases hp with rfl | rfl | rfl <;> simp only [useHint, highBits, decompose, modpm, q] at this ⊢ <;>
    generalize r.val = n at this ⊢ <;> norm_num <;> split_ifs <;> omega
theorem useHint_false (r : Fq) : useHint p false r = highBits p r := by
  simp only [useHint, highBits, Bool.false_eq_true, false_and, if_false]
/-- The hint of an accepted signature is the one that Assemble forms. -/
theorem hint_unique (hp : Stock p) (h : Vector R2 p.k) (v : Vector Rq p.k) :
    hintFor p (Vector.zipWith (Vector.zipWith (useHint p)) h v) v = h := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [hintFor, Vector.getElem_zipWith]
  cases h[i][j]
  · simp [useHint_false]
  · simpa using (useHint_true_ne hp v[i][j]).symm

theorem sigDecode_z_within (hp : Stock p) (sig : Bytes) : Within (-p.gamma1) p.gamma1 (sigDecode p sig).2.1 := by
  intro i j
  have e := (zWidth hp).2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (sigDecode p sig).2.1[i][j] = (p.gamma1 : ℤ) - (N % 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) : ℕ) :=
    ⟨_, by simp only [sigDecode, Fin.getElem_fin, Vector.getElem_ofFn]; exact bitUnpack_get _ _ _ j⟩
  rw [hN]
  have := Nat.mod_lt N (show 0 < 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) by positivity)
  omega

theorem modpm_cast (x : ℤ) (h : -(4190208 : ℤ) ≤ x ∧ x ≤ 4190208) : modpm ((x : Fq).val : ℤ) q = x := by
  rw [ZMod.val_intCast]
  unfold modpm
  have : (q : ℤ) = 8380417 := rfl
  rw [this]
  split_ifs <;> omega

theorem centre_modq {n : ℕ} (z : Vector R n) (h : ∀ (i : Fin n) (j : Fin 256), -(4190208 : ℤ) ≤ z[i][j] ∧ z[i][j] ≤ 4190208) :
    centre (modq z) = z := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [centre, modq, toRq, Vector.getElem_map]
  exact modpm_cast _ (h ⟨i, hi⟩ ⟨j, hj⟩)

theorem assembleComplete : AssembleComplete := by
  intro p hp X b pk mu sig e
  rw [verifyMu_eq] at e
  split at e
  · cases e
  rename_i hl; push Not at hl
  rcases hs : sigDecode p sig with ⟨ct, z, _ | h⟩
  · rw [hs] at e; cases e
  rw [hs] at e
  obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.some.injEq, decide_eq_true_eq] at e
  obtain ⟨hz, hct⟩ := e
  set w1 := Vector.zipWith (Vector.zipWith (useHint p)) h (approximation p A z c (pkDecode p pk).2)
  have zr : Within (-p.gamma1) p.gamma1 z := by have := sigDecode_z_within hp sig; rwa [hs] at this
  have g1 : p.gamma1 ≤ 2 ^ 19 := by rcases hp with rfl | rfl | rfl <;> decide
  have cz : centre (modq z) = z := centre_modq z fun i j => by have := zr i j; constructor <;> omega
  obtain ⟨enc, hw⟩ := sigEncode_sigDecode hp hl.2 hs
  refine ⟨ct, z, h, w1, rfl, hct, ?_⟩
  rw [assemble_eq, cz, if_neg (by omega)]
  simp only [hA, hc, Option.bind_some]
  rw [hint_unique hp h, if_neg (by simp [w1]), if_neg (by omega), enc]

end Fips204
