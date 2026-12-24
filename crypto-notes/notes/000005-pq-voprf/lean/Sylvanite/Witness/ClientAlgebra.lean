import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Math.Sample.Shuffle
/-!
Algebra behind the attacks on weakened clients. Nothing here depends on a game.
-/
open Matrix
namespace Sylvanite.Witness
open Params Suites _root_.Sylvanite.Neg

/-! ### Without the test `y ^ l = 1`, the deviation `-1` leaves one unknown sign per chunk -/

theorem fold_neg_one (P : Params) (sel : Fin P.nChk → Option (Fin P.nMain)) :
    ∃ g : Fin P.nGrp → Bool, P.fold (fun j => ((sel j).map fun _ => (-1 : P.F)).getD 1)
      = fun γ => if g γ then -1 else 1 := by
  classical
  have h : ∀ γ, P.fold (fun j => ((sel j).map fun _ => (-1 : P.F)).getD 1) γ = 1 ∨
      P.fold (fun j => ((sel j).map fun _ => (-1 : P.F)).getD 1) γ = -1 := fun γ => by
    rw [← sq_eq_one_iff, fold, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
    cases sel j <;> simp
  refine ⟨fun γ => decide (P.fold (fun j => ((sel j).map fun _ => (-1 : P.F)).getD 1) γ = -1),
    funext fun γ => ?_⟩
  by_cases c : P.fold (fun j => ((sel j).map fun _ => (-1 : P.F)).getD 1) γ = -1
  · rw [if_pos (decide_eq_true c), c]
  · rw [if_neg (by simpa using c)]; exact (h γ).resolve_right c

theorem neg_one_ne_one {P : Params} (h : 2 < P.p) : (-1 : P.F) ≠ 1 :=
  haveI : Fact (2 < P.p) := ⟨h⟩
  ZMod.neg_one_ne_one

theorem neg_one_pow_l {P : Params} (h : 2 < P.p) (hl : Odd P.l) : (-1 : P.F) ^ P.l ≠ 1 := by
  rw [hl.neg_one_pow]; exact neg_one_ne_one h

protected theorem _root_.Sylvanite.SuiteId.neg_one (s : SuiteId) : (-1 : s.P.F) ≠ 1 ∧ (-1 : s.P.F) ^ s.P.l ≠ 1 :=
  have h : 2 < s.P.p := by cases s <;> decide +kernel
  ⟨neg_one_ne_one h, neg_one_pow_l h (by cases s <;> decide +kernel)⟩

/-! ### Guessing which check slots repeat main slot 0 -/

/-- A deviation other than 1 that passes the test `y ^ l = 1`. -/
theorem exists_root (P : Params) (h : 1 < P.l) : ∃ u : P.F, u ^ P.l = 1 ∧ u ≠ 1 := by
  have hc := P.card_rootsOfUnity
  have : Finite (rootsOfUnity P.l P.F) := inferInstance
  have : Nontrivial (rootsOfUnity P.l P.F) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, hu⟩ := exists_ne (1 : rootsOfUnity P.l P.F)
  refine ⟨(u.1 : P.F), by simpa using congrArg Units.val u.2, fun e => hu ?_⟩
  exact Subtype.ext (Units.ext e)

theorem l_gt_one : 1 < PrimeCert.Cat3.l := by decide +kernel

protected theorem _root_.Sylvanite.SuiteId.l_gt_one (s : SuiteId) : 1 < s.P.l := by cases s <;> exact l_gt_one

/-- The factors by which the deviation `δ` changes the check slots. -/
def shifts {P : Params} (δ : Fin P.nMain → P.F) (sel : Fin P.nChk → Option (Fin P.nMain)) :
    Fin P.nChk → P.F := fun j => ((sel j).map δ).getD 1

/-- The deviation `u` in main slot `i` only. -/
def devAt {P : Params} (i : Fin P.nMain) (u : P.F) : Fin P.nMain → P.F := Function.update 1 i u

/-- The guess that exactly the check slots in `s` repeat main slot `i`. -/
def guessSet {P : Params} (i : Fin P.nMain) (s : Finset (Fin P.nChk)) :
    Fin P.nChk → Option (Fin P.nMain) := fun j => if j ∈ s then some i else none

theorem shifts_guessSet {P : Params} (i : Fin P.nMain) (u : P.F)
    (sel : Fin P.nChk → Option (Fin P.nMain)) :
    shifts (devAt i u) (guessSet i (Finset.univ.filter fun j => sel j = some i))
      = shifts (devAt i u) sel := by
  funext j
  simp only [shifts, guessSet, devAt, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h : sel j with _ | k
  · simp
  · by_cases e : k = i
    · simp [e]
    · simp [e]

/-- For every deviation `u` in main slot `i` and every tape, some guess of the family gives the same shifts as the
selector of that tape. -/
def Covers {S : Suite} (Z : Seeding S) (i : Fin S.P.nMain) {Γ : Type}
    (guess : Γ → Fin S.P.nChk → Option (Fin S.P.nMain)) : Prop :=
  ∀ u t, ∃ g, shifts (devAt i u) (guess g) = shifts (devAt i u) (Z.sel t)

/-- Any set of check slots: `2 ^ nChk` guesses, one if there are no check slots. -/
theorem covers_all {S : Suite} (Z : Seeding S) (i : Fin S.P.nMain) :
    Covers Z i (guessSet i) := fun u _ => ⟨_, shifts_guessSet i u _⟩

theorem card_all (n : ℕ) : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp

/-- The sets of seven check slots. -/
abbrev Seven := {s : Finset (Fin B192.nChk) // s.card = 7}

theorem card_seven : Fintype.card Seven = Nat.choose 225 7 := by
  rw [Fintype.card_finset_len]; simp; rfl

theorem card_sel {P : Params} (C : Consts P) (h0 : C.reps ≠ 0) (s : Strm C.B) (i) :
    (Finset.univ.filter fun j => C.sel s j = some i).card
      = (Finset.univ.filter fun j => batchList P.nMain C.reps P.nChk j = some i).card := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin P.nChk),
      ∀ j, C.sel s j = batchList P.nMain C.reps P.nChk (σ j) :=
    ⟨Sample.shufflePerm P.nChk (s.take P.nChk), fun j => by
      simp [Consts.sel, h0, Sample.shuffle_ofFn]⟩
  exact Finset.card_equiv σ fun j => by simp [hσ]

theorem covers_batch {P : Params} (C : Consts P) (N : Proofs P C.hashes) (h0 : C.reps ≠ 0)
    (i : Fin P.nMain) {k : ℕ}
    (hk : (Finset.univ.filter fun j => batchList P.nMain C.reps P.nChk j = some i).card = k) :
    Covers (C.seeding N) i fun s : {s : Finset (Fin P.nChk) // s.card = k} => guessSet i s.1 :=
  fun u t => ⟨⟨_, (card_sel C h0 (t (.inl ())) i).trans hk⟩, shifts_guessSet (P := P) i u _⟩

theorem B192_covers : Covers seeded_B192 ⟨0, consts_B192.hmain⟩
    fun s : Seven => guessSet ⟨0, consts_B192.hmain⟩ s.1 :=
  covers_batch consts_B192 _ (by decide) _ (by decide +kernel)

/-! ### A key that nobody validated: the ciphertext fixes the input -/

/-- `B = U = 0`, and row `i` of `V` puts `Δ i` times column `col` of `β₀` into the phase. -/
noncomputable def badKey (P : Params) (col : Fin P.m) (Δ : Fin P.m → ℤ) : P.PubMat where
  B := 0
  U := 0
  V := Matrix.of fun i c => if c = (0, col) then P.tinv * (Δ i : P.Rq) else 0

/-- An integer of size at most `2 B` is zero if each multiple `Δ i * b` is within `2 E` of a multiple of `q`. -/
def Digits (q : ℕ) {m : ℕ} (Δ : Fin m → ℤ) (E B : ℤ) : Prop :=
  ∀ b : ℤ, |b| ≤ 2 * B → (∀ i, ∃ e, |e| ≤ 2 * E ∧ (q : ℤ) ∣ Δ i * b + e) → b = 0

variable {S : Suite} {wMax βMax : ℕ}

theorem phase_badKey (hB : S.Bounded wMax βMax) {h xs} {c : S.Enc}
    (hc : some c ∈ (S.encCoins h xs).support) (A : S.P.MatA) (col Δ γ i) :
    ∃ ε : S.P.Rz, (∀ k, |coeff (c.w γ i + S.P.tz * ε) k|
        ≤ wMax + (∑ k, |coeff S.P.t k|) * S.P.compErr S.P.dv) ∧
      S.P.tq * (c.ct ⟨badKey S.P col Δ, A⟩).v γ i
        = S.P.red ((Δ i : S.P.Rz) * c.β γ (0, col) + (c.w γ i + S.P.tz * ε)) := by
  obtain ⟨ε, h1, h2⟩ := decompressR_compressR S.P.dv (((badKey S.P col Δ).Bᵀ *ᵥ (S.P.red ∘ c.r γ)
    + (badKey S.P col Δ).V *ᵥ (S.P.red ∘ c.β γ) + S.P.tinv • (S.P.red ∘ c.w γ)) i)
  refine ⟨ε, fun k => ?_, ?_⟩
  · have h3 := abs_coeff_incl_mul_le S.P.hN S.P.t ε h1 k
    change |coeff (S.P.tz * ε) k| ≤ _ at h3
    have h4 := hB.w _ (Suite.mem_encCoins hc).1 γ i k
    have h5 := abs_add_le (coeff (c.w γ i) k) (coeff (S.P.tz * ε) k)
    rw [map_add, Pi.add_apply]; linarith
  · have ht := tq_mul_tinv S.P
    simp only [Suite.Enc.ct, encrypt, Ct.v, h2]
    simp only [badKey, transpose_zero, zero_mulVec, mulVec, dotProduct, of_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_def, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_intCast, Pi.zero_apply]
    rw [show S.P.red S.P.tz = S.P.tq from rfl]
    linear_combination (S.P.red (c.w γ i) + (Δ i : S.P.Rq) * S.P.red (c.β γ (0, col))) * ht

/-- Under `badKey`, with `col` the column of slot `j` and multipliers that meet `Digits` and vanish at `col`, two attempts
with the same ciphertext evaluate the same point in slot `j`. -/
theorem badKey_fixes (hB : S.Bounded wMax βMax) (j : S.P.Slot) {col : Fin S.P.m}
    (hcol : col = (S.P.slotPos j).1.2) {Δ : Fin S.P.m → ℤ} (h0 : Δ col = 0)
    (hD : Digits S.P.q Δ (wMax + (∑ k, |coeff S.P.t k|) * S.P.compErr S.P.dv) βMax)
    (A : S.P.MatA) {h xs xs'} {c c' : S.Enc} (hc : some c ∈ (S.encCoins h xs).support)
    (hc' : some c' ∈ (S.encCoins h xs').support)
    (e : c.ct ⟨badKey S.P col Δ, A⟩ = c'.ct ⟨badKey S.P col Δ, A⟩)
    {x x'} (hx : xs j = some x) (hx' : xs' j = some x') : x = x' := by
  set γ := (S.P.slotPos j).1.1 with hγ
  have row : ∀ i, ∃ ε ε' : S.P.Rz, (∀ k, |coeff (c.w γ i + S.P.tz * ε - (c'.w γ i + S.P.tz * ε')) k|
        ≤ 2 * (wMax + (∑ k, |coeff S.P.t k|) * S.P.compErr S.P.dv)) ∧
      ∀ k, (S.P.q : ℤ) ∣ Δ i * coeff (c.β γ (0, col) - c'.β γ (0, col)) k
        + coeff (c.w γ i + S.P.tz * ε - (c'.w γ i + S.P.tz * ε')) k := fun i => by
    obtain ⟨ε, a, b⟩ := phase_badKey hB hc A col Δ γ i
    obtain ⟨ε', a', b'⟩ := phase_badKey hB hc' A col Δ γ i
    refine ⟨ε, ε', fun k => ?_, fun k => ?_⟩
    · rw [map_sub, Pi.sub_apply]
      linarith [abs_sub (coeff (c.w γ i + S.P.tz * ε) k) (coeff (c'.w γ i + S.P.tz * ε') k), a k, a' k]
    · have z : S.P.red ((Δ i : S.P.Rz) * (c.β γ (0, col) - c'.β γ (0, col))
          + (c.w γ i + S.P.tz * ε - (c'.w γ i + S.P.tz * ε'))) = 0 := by
        rw [e, b'] at b
        have := sub_eq_zero.2 b
        rw [← map_sub] at this
        rw [← neg_eq_zero, ← map_neg, ← this]; congr 1; ring
      have := congrFun (congrArg coeff z) k
      rw [coeff_map, map_zero, Pi.zero_apply, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
        map_add, Pi.add_apply, coeff_intCast_mul] at this
      simpa using this
  have hβ : c.β γ (0, col) = c'.β γ (0, col) := by
    refine sub_eq_zero.1 (Neg.ext fun k => ?_)
    refine (hD _ ?_ fun i => ?_).trans (by simp)
    · have a := hB.β _ _ (Suite.mem_encCoins hc).2.2.1 γ (0, col) k
      have a' := hB.β _ _ (Suite.mem_encCoins hc').2.2.1 γ (0, col) k
      rw [map_sub, Pi.sub_apply]
      linarith [abs_sub (coeff (c.β γ (0, col)) k) (coeff (c'.β γ (0, col)) k)]
    · obtain ⟨ε, ε', a, b⟩ := row i
      exact ⟨_, a k, b k⟩
  have hw : S.P.slots c.w j = S.P.slots c'.w j := by
    obtain ⟨ε, ε', a, b⟩ := row col
    have z : c.w γ col + S.P.tz * ε - (c'.w γ col + S.P.tz * ε') = 0 := Neg.ext fun k => by
      have b := b k
      rw [h0, zero_mul, zero_add] at b
      have := hB.hw
      simpa using Int.eq_zero_of_abs_lt_dvd b (by linarith [a k])
    have := congrArg (piSlot (S.P.slotPos j).2) z
    simp only [map_sub, map_add, piSlot_tz_mul, add_zero, map_zero] at this
    rw [slots_eq, slots_eq, ← hγ, ← hcol]
    exact sub_eq_zero.1 this
  have m := Suite.slots_β hc 0 j
  have m' := Suite.slots_β hc' 0 j
  have hγ0 := (Suite.mem_encCoins hc').2.1 j
  simp only [slots_eq, ← hγ, ← hcol, hβ] at m m'
  rw [m'] at m
  simp only [Suite.muOf, hx, hx', mult, Fin.cons_zero, one_mul, hw, div_eq_mul_inv] at m
  exact (inv_injective (mul_left_cancel₀ hγ0 m)).symm

theorem col_first (P : Params) (h : 0 < P.nMain) (c : Fin P.m) (hc : c.val = 0) :
    c = (P.slotPos (P.main ⟨0, h⟩)).1.2 := by
  ext; simp [slotPos, hc, Fin.divNat, Fin.modNat]

theorem digits_three {q m : ℕ} {Δ : Fin m → ℤ} {E B B₁ B₂ : ℤ} (i₁ i₂ i₃ : Fin m)
    (p₁ : 0 < Δ i₁) (p₂ : 0 < Δ i₂) (p₃ : 0 < Δ i₃)
    (a₁ : Δ i₁ * (2 * B) + 2 * E < q) (b₁ : 2 * E < Δ i₁ * (B₁ + 1))
    (a₂ : Δ i₂ * B₁ + 2 * E < q) (b₂ : 2 * E < Δ i₂ * (B₂ + 1))
    (a₃ : Δ i₃ * B₂ + 2 * E < q) (b₃ : 2 * E < Δ i₃) : Digits q Δ E B := by
  intro b hb h
  have step : ∀ i (X Y : ℤ), 0 < Δ i → Δ i * X + 2 * E < q → 2 * E < Δ i * (Y + 1) →
      |b| ≤ X → |b| ≤ Y := fun i X Y p a c hX => by
    obtain ⟨e, he, hd⟩ := h i
    have m : |Δ i * b| = Δ i * |b| := by rw [abs_mul, abs_of_pos p]
    have z := Int.eq_zero_of_abs_lt_dvd hd (by
      have := abs_add_le (Δ i * b) e
      nlinarith)
    have : |Δ i * b| = |e| := by rw [eq_neg_of_add_eq_zero_left z, abs_neg]
    have : Δ i * |b| < Δ i * (Y + 1) := by linarith
    have := lt_of_mul_lt_mul_left this p.le
    omega
  simpa using step i₃ _ 0 p₃ a₃ (by simpa using b₃) (step i₂ _ _ p₂ a₂ b₂ (step i₁ _ _ p₁ a₁ b₁ hb))

/-- The multipliers of the rows, for the verifiable suites. -/
protected def _root_.Sylvanite.SuiteId.Δ : SuiteId → List ℤ
  | .P192T => []
  | .V192 => [0, num(mul1_V192), num(mul2_V192), num(mul3_V192)]
  | .V192T => [0, num(mul1_V192T), num(mul2_V192T), num(mul3_V192T)]
  | .B192 => [0, num(mul1_B192), num(mul2_B192), num(mul3_B192)]

protected def _root_.Sylvanite.SuiteId.col (s : SuiteId) : Fin s.P.m := ⟨0, by cases s <;> decide⟩

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.digits (s : SuiteId) (hv : s.verifiable) :
    Digits s.P.q (m := s.P.m) (s.Δ.getD · 0) (s.C.ladW.bound.toNat + s.l1 * s.P.compErr s.P.dv) s.βMax := by
  cases s
  · cases hv
  · apply digits_three (m := 5) (B₁ := num(digit1_V192)) (B₂ := num(digit2_V192)) 1 2 3 <;> decide +kernel
  · apply digits_three (m := 5) (B₁ := num(digit1_V192T)) (B₂ := num(digit2_V192T)) 1 2 3 <;> decide +kernel
  · apply digits_three (m := 8) (B₁ := num(digit1_B192)) (B₂ := num(digit2_B192)) 1 2 3 <;> decide +kernel

end Sylvanite.Witness
