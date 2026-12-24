import OnProgram.FipsB
/-! Lemmas toward correctness: packing, coefficient bounds, and the verifier's recovery of w1. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf events)
open Sig.Codec (brv8 ζ ζ_pow_256 pkEncode pkT1)
open Problems (Mat tab polysQ polys)
open Rounding (power2Round highBits lowBits useHint makeHint modpm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack simpleBitPack Sig.sumTo stream MlDsa.hash Fips.coeffs
  Sig.sibLoop Fips.expandA Fips.sampleInBall rowsA ballO Fips.halves
variable (O : Oracle)

theorem halves_range (s : Bytes) (k : Nat) : -2 ≤ (Fips.halves s).getD k 0 ∧ (Fips.halves s).getD k 0 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (Fips.halves s)[k]? with
  | none => exact ⟨by decide, by decide⟩
  | some x =>
    have m := List.mem_of_getElem? e
    simp only [Fips.halves_eq] at m
    obtain ⟨z, _, hz⟩ := List.mem_filterMap.1 m
    split at hz
    · cases hz; show -2 ≤ (2 - (z : Int) % 5) ∧ 2 - (z : Int) % 5 ≤ 2; omega
    · cases hz
theorem length_packed (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : (packed c b n v).length = n * (32 * c) := by
  rw [packed, Fips.bitPack_eq, length_flatMap_const _ (fun i => bitPack c b (rows v i)) (32 * c) fun _ => length_simpleBitPack c _, List.length_range]
theorem unpacked_packed {c n o i j : Nat} {b : Int} {v : Nat → Int} {pre : Bytes} (post : Bytes) (ho : pre.length = o) (hi : i < n)
    (hj : j < 256) (hv : 0 ≤ b - v (256 * i + j) ∧ (b - v (256 * i + j)).toNat < 2 ^ c) :
    unpacked c b (pre ++ (packed c b n v ++ post)) o (256 * i + j) = v (256 * i + j) := by
  have := block_of_flatMap (List.range n) (fun i => bitPack c b (rows v i)) (32 * c) (fun _ => length_simpleBitPack c _) post i
    (by simpa using hi)
  rw [List.getElem_range] at this
  rw [unpacked_at _ _ _ _ _ hj, ← List.drop_drop, List.drop_left' ho, Nat.mul_comm (32 * c), packed, Fips.bitPack_eq, this, bitUnpack, bitPack,
    simpleBitUnpack_pack _ _ _ hj, rows, Nat.mod_eq_of_lt hv.2]
  omega
theorem matVec_lin (M : Mat) (y s : Nat → Rq) (c : Rq) (i : Nat) :
    matVec M (fun l => y l + c * s l) i = matVec M y i + c * matVec M s i := by
  unfold matVec
  rw [← sumTo_mul_left, ← sumTo_add]
  exact sumTo_congr fun l _ => by grind
theorem useHint_congr (h : Bool) {r r' : Int} (e : r % 8380417 = r' % 8380417) : useHint 95232 h r = useHint 95232 h r' := by
  rw [OnLists.useHint_eq valid.cases, OnLists.useHint_eq valid.cases, Rounding.highBits_congr _ e, Rounding.lowBits_congr _ e]
theorem small_product (ct : Bytes) {s : Nat → Int} (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (i j : Nat) :
    (Rounding.norm (coef (toq (sib O ct) * polysQ s i) j) : Int) ≤ 78 := by
  have e : sib O ct = Sig.sampleInBall (fun t => ((stream O .shake256 ct 256).getD (t / 8) 0).testBit (t % 8))
    ((stream O .shake256 ct 256).drop 8) := by unfold sib ballO; rfl
  obtain ⟨h1, h2, -⟩ := Sig.sampleInBall_challenge (fun t => ((stream O .shake256 ct 256).getD (t / 8) 0).testBit (t % 8))
    ((stream O .shake256 ct 256).drop 8)
  rw [← e] at h1
  have b := Sig.challenge_mul_abs_le (s := polys s i) (b := 2) h1 (fun k hk => by rw [polys, coeff_ofCoeffs _ hk]; exact hs _) j
  have m : toq (sib O ct * polys s i) = toq (sib O ct) * toq (polys s i) := (isHom_map isHom_intCast).map_mul _ _
  rw [← Problems.toq_polys, ← m, coef_toq]
  generalize (sib O ct * polys s i).coeff j = x at b
  simp only [Rounding.norm_eq, modpm]
  split <;> omega

attribute [local irreducible] maskO matA sib toq matVec in
/-- The verifier recovers w1. -/
theorem recover (M : Mat) (ct : Bytes) (s s' t₀ : Nat → Int) (y : Nat → Rq) (t1 : Nat → Rq) (g z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (es : ∀ i, i < 8 → polysQ s' i = polysQ s i)
    (e1 : ∀ i, i < 4 → t1 i = ofInts (g i)) (et : ∀ i, i < 4 → ofInts (fun j => g i j * 2 ^ 13) + polysQ t₀ i = Problems.abar M (polysQ s) i)
    (hz : ∀ l, l < 4 → ofInts (z l) = y l + toq (sib O ct) * polysQ s' l)
    (hr : (failR fun i => matVec M y i - toq (sib O ct) * polysQ s' (4 + i)).or = false)
    (hk : hintOk (fun i => toq (sib O ct) * polysQ t₀ i) fun i => matVec M y i - toq (sib O ct) * polysQ s' (4 + i))
    (hh : ∀ i j, i < 4 → j < 256 → h i j =
      hint (fun i => toq (sib O ct) * polysQ t₀ i) (fun i => matVec M y i - toq (sib O ct) * polysQ s' (4 + i)) i j)
    {i j : Nat} (hi : i < 4) (hj : j < 256) : useHints M t1 (toq (sib O ct)) z h i j = highBits 95232 (coef (matVec M y i) j) := by
  have sm := small_product O ct hs (4 + i) j
  have e : approx M t1 (toq (sib O ct)) z i =
      (matVec M y i - toq (sib O ct) * polysQ s (4 + i)) + toq (sib O ct) * polysQ t₀ i := by
    have a := et i hi
    rw [approx, matVec_congr (p' := fun l => y l + toq (sib O ct) * polysQ s l) _ fun l hl => by rw [hz l hl, es l (by omega)],
      matVec_lin, e1 i hi, Semiring.mul_assoc, ← ofInts_shift]
    generalize ofInts (fun j => g i j * 2 ^ 13) = u at a ⊢
    unfold Problems.abar at a
    grind
  have lo : ¬ 95154 ≤ (lowBits 95232 (flat (fun i => matVec M y i - toq (sib O ct) * polysQ s' (4 + i)) (256 * i + j))).natAbs :=
    fun c => by
      have := (or_tab 1024 fun n => 95154 ≤ (lowBits 95232
        (flat (fun i => matVec M y i - toq (sib O ct) * polysQ s' (4 + i)) n)).natAbs).2 ⟨256 * i + j, by omega, c⟩
      rw [failR] at hr; rw [hr] at this; cases this
  have c0 := hk.1 (256 * i + j) (by omega)
  rw [flat_at _ _ hj, es _ (by omega)] at lo
  rw [cent, flat_at _ _ hj] at c0
  rw [useHints, hh i j hi hj, hint, e, es _ (by omega), coef_add, useHint_congr _ (Int.emod_emod ..)]
  have cs := coef_sub (matVec M y i) (toq (sib O ct) * polysQ s (4 + i)) j
  generalize coef (matVec M y i - toq (sib O ct) * polysQ s (4 + i)) j = r at *
  generalize coef (toq (sib O ct) * polysQ s (4 + i)) j = u at *
  generalize coef (toq (sib O ct) * polysQ t₀ i) j = a at *
  generalize coef (matVec M y i) j = w at *
  have n0 : (Rounding.norm (-a) : Int) ≤ 95232 := by
    unfold Sig.cmod at c0
    simp only [Rounding.norm_eq, modpm]
    split at c0 <;> split <;> omega
  rw [Rounding.useHint_makeHint Sig.Polys.valid _ _ n0, show r + a + -a = r by omega,
    Rounding.highBits_stable Sig.Polys.valid 78 r u sm (by omega)]
  exact Rounding.highBits_congr _ (by omega)
end MlDsa.PPf
