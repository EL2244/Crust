import OnProgram.Bits
import Orc.Verify
import Signer.BackEncode
/-! The verifier under an oracle function, on polynomials, and the rows of HintBitUnpack. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc Classical
open MlDsa.Lang hiding Expr
open Sig.Codec (brv8 ζ ζ_pow_256)
open MlDsa.Signer.Spec (Short)
attribute [local instance] Semiring.natCast Ring.intCast

section rows
variable {Y : List Nat} {i a : Nat} {H : Nat → Nat → Bool}
theorem rows_none (h : unpackRows Y i = none) : unpackRows Y (i + 1) = none := by rw [unpackRows, h]
theorem rows_bad (h : unpackRows Y i = some (H, a)) (c : byte Y (75 + i) < a ∨ 75 < byte Y (75 + i)) :
    unpackRows Y (i + 1) = none := by
  rw [unpackRows, h]; exact if_pos c
theorem rows_fall (h : unpackRows Y i = some (H, a)) (c : a ≤ byte Y (75 + i))
    (d : ¬ ∀ p, a < p → p < byte Y (75 + i) → byte Y (p - 1) < byte Y p) : unpackRows Y (i + 1) = none := by
  rw [unpackRows, h]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · next hi e => exact absurd (fun p h1 h2 => unpackLoop_inv _ _ _ _ _ _ e p h1 (by omega) (by omega)) d
theorem rows_ok (h : unpackRows Y i = some (H, a)) (c : a ≤ byte Y (75 + i)) (c' : byte Y (75 + i) ≤ 75)
    (d : ∀ p, a < p → p < byte Y (75 + i) → byte Y (p - 1) < byte Y p) :
    ∃ H', unpackRows Y (i + 1) = some (H', byte Y (75 + i)) ∧ ∀ r j, (H' r j).toNat =
      if r = i ∧ ∃ p, a ≤ p ∧ p < byte Y (75 + i) ∧ byte Y p = j then 1 else (H r j).toNat := by
  obtain ⟨hi, e, s⟩ := unpackLoop_some Y a (byte Y (75 + i) - a) a (H i) fun p h1 _ h3 => d p h1 (by omega)
  refine ⟨fun r => if r = i then hi else H r, ?_, fun r j => ?_⟩
  · rw [unpackRows, h]
    dsimp only
    rw [if_neg (by omega), e]
  · have s := s j
    rw [show a + (byte Y (75 + i) - a) = byte Y (75 + i) by omega] at s
    dsimp only
    by_cases x : r = i
    · subst x
      rw [if_pos rfl]
      split
      · next y => rw [s.2 (.inr y.2)]; rfl
      · next y =>
        cases z : H r j
        · cases w : hi j
          · rfl
          · exact (s.1 w).elim (fun v => by rw [z] at v; cases v) fun v => absurd ⟨rfl, v⟩ y
        · rw [s.2 (.inl z)]
    · rw [if_neg x, if_neg fun y => x y.1]
theorem unpack_end (h : unpackRows Y 8 = some (H, a)) :
    hintBitUnpack Y = if ∀ p, a ≤ p → p < 75 → byte Y p = 0 then some H else none := by
  rw [hintBitUnpack, h]
  refine Code.ite_iff ?_
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun x p h1 h2 => (x p h2).resolve_left (by omega), fun x p h2 => if c : p < a then .inl c else .inr (x p (by omega) h2)⟩
end rows

theorem bits_skip (b : List Nat) (k : Nat) : bytesToBits (b.drop k) = (bytesToBits b).drop (8 * k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    cases b with
    | nil => simp [bytesToBits]
    | cons x b =>
      rw [List.drop_succ_cons, ih, show 8 * (k + 1) = 8 + 8 * k by omega, ← List.drop_drop]
      exact congrArg _ (List.drop_left' (length_intToBits x 8)).symm
/-- Value j of row l. -/
theorem unpack_in_row (c : Nat) (b : List Nat) (l : Nat) {j : Nat} (hj : j < 256) :
    simpleBitUnpack c ((b.drop (32 * c * l)).take (32 * c)) j = simpleBitUnpack c b (256 * l + j) := by
  have m : c * (j + 1) ≤ c * 256 := Nat.mul_le_mul_left _ hj
  refine (unpack_slice (c := c) (b := b) (o := 32 * c * l) (m := 32 * c) (k := j) (by omega)).trans ?_
  rw [Spec.unpack, simpleBitUnpack, simpleBitUnpack, bits_skip, List.drop_drop, Nat.add_mul,
    show 8 * (32 * c * l) = 256 * l * c by rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm]]

theorem rows_bang (A : List (List Nat)) (m k : Nat) : (A[m]!)[k]! = (A.getD m []).getD k 0 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack Sig.sumTo
/-- t₁ of a public key. -/
def keyT (pk : List Nat) (r : Nat) : Rq := ofInts fun j => (simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j : Int)
theorem wOf_rows (pk σ : List Nat) (h : Nat → Nat → Bool) (A : List (List Nat)) (c : Nat → Int) {r j : Nat} (hr : r < 8) (hj : j < 256) :
    wOf pk σ h A c r j = Rounding.useHint 261888 (h r j)
      (coef (matVec (Fips.matrix A) (fun l => ofInts (sigZ σ l)) r - toq (ofCoeffs c) * (keyT pk r * 8192)) j) := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  unfold wOf
  dsimp only
  rw [range_get _ hr]
  refine congrArg _ (nttInv_coef (fun n hn => ?_) hj)
  rw [poly_cast _ hn, Ring.intCast_sub, Ring.intCast_mul, ntt_hat _ hn, ntt_hat _ hn, ofInts_shift, intCast_sumTo,
    (H _).map_sub, matVec, (H _).map_sumTo, toq_ofCoeffs, (H _).map_mul (ofInts c), keyT]
  refine congrArg (· - _) (sumTo_congr fun s hs => ?_)
  rw [Ring.intCast_mul, range_get _ hs, ntt_hat _ hn, (H _).map_mul, Ring.intCast_natCast, rows_bang, ← cast_hat (Fips.matrix A r s), Fips.matrix,
    hat_unhat _ hn, cast_mod]

variable (O : Oracle)
attribute [local irreducible] stream MlDsa.hash wOf rowsA ballO Fips.expandA Fips.sampleInBall
noncomputable def verifyO (pk M σ : List Nat) : Option Bool :=
  if pk.length ≠ 2592 ∨ σ.length ≠ 4627 ∨ M = [] then some false else
  match sigH σ with
  | none => some false
  | some h => if (∃ a ∈ rowsA O (Fips.rho pk), a.length < 256) ∨ (ballO O (sigC σ)).2 < 256 then none else
    some (decide (ShortZ (sigZ σ) ∧ sigC σ = stream O .shake256 (stream O .shake256 (stream O .shake256 pk 64 ++ M) 64 ++
      w1Encode (wOf pk σ h (rowsA O (Fips.rho pk)) (ballO O (sigC σ)).1)) 64))
theorem gives_verify (pk M σ : List Nat) : Gives O (Fips.verify pk M σ) (verifyO O pk M σ) := by
  rw [verify_eq, verifyO]
  split
  · rfl
  · cases sigH σ with
    | none => rfl
    | some h =>
      refine Gives.bind (gives_expandA O _) (Gives.bind (hash_gives O ..) (Gives.bind (hash_gives O ..) (Gives.bind (gives_ball O _) ?_)))
      dsimp only
      split
      · rfl
      · exact Gives.bind (hash_gives O ..) rfl
theorem accepts {pk M σ : List Nat} (hM : M ≠ []) : verifyO O pk M σ = some true ↔ pk.length = 2592 ∧ σ.length = 4627 ∧ ∃ h, sigH σ = some h ∧
    ¬ Short (rowsA O (Fips.rho pk)) ∧ 256 ≤ (ballO O (sigC σ)).2 ∧ ShortZ (sigZ σ) ∧
    sigC σ = stream O .shake256 (stream O .shake256 (stream O .shake256 pk 64 ++ M) 64 ++
      w1Encode (wOf pk σ h (rowsA O (Fips.rho pk)) (ballO O (sigC σ)).1)) 64 := by
  unfold verifyO Short
  simp only [hM, or_false]
  split
  · next c => exact ⟨fun x => absurd x (by decide), fun x => by omega⟩
  · next c =>
    cases sigH σ with
    | none => exact ⟨nofun, fun ⟨_, _, _, x, _⟩ => nomatch x⟩
    | some h =>
      dsimp only
      split
      · next d => exact ⟨fun x => (nomatch x), fun ⟨_, _, _, _, x, y, _⟩ => d.elim (fun z => absurd z x) fun z => by omega⟩
      · next d =>
        refine ⟨fun x => ⟨by omega, by omega, h, rfl, fun z => d (.inl z), by omega, of_decide_eq_true (Option.some.inj x)⟩,
          fun ⟨_, _, _, x, _, _, y⟩ => ?_⟩
        cases x
        exact congrArg some (decide_eq_true y)
/-- The packed values of z, and its test. -/
theorem sigZ_eq (σ : List Nat) {n : Nat} (hn : n < 1792) :
    sigZ σ (n / 256) (n % 256) = 524288 - (Spec.unpack 20 ((σ.drop 64).take 4480) 0 n : Nat) := by
  rw [sigZ_row _ (by omega) (by omega)]; unfold bitUnpack
  rw [unpack_slice (by omega), Spec.unpack, show n / 256 * 640 = 32 * 20 * (n / 256) by omega,
    unpack_in_row 20 _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
theorem short_sig (σ : List Nat) : ShortZ (sigZ σ) ↔ ∀ n, n < 1792 →
    121 ≤ Spec.unpack 20 ((σ.drop 64).take 4480) 0 n ∧ Spec.unpack 20 ((σ.drop 64).take 4480) 0 n < 1048456 := by
  have e : ∀ n, n < 1792 → (Rounding.norm (sigZ σ (n / 256) (n % 256)) < 524288 - 120 ↔
      121 ≤ Spec.unpack 20 ((σ.drop 64).take 4480) 0 n ∧ Spec.unpack 20 ((σ.drop 64).take 4480) 0 n < 1048456) := fun n hn => by
    have := unpack_lt (c := 20) (b := (σ.drop 64).take 4480) 0 n
    rw [sigZ_eq σ hn, norm_centred _ (by omega)]
    omega
  refine ⟨fun h n hn => (e n hn).1 (h _ (by omega) _ (Nat.mod_lt _ (by decide))), fun h l hl j hj => ?_⟩
  have := (e _ (show 256 * l + j < 1792 by omega)).2 (h _ (by omega))
  rwa [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at this
theorem keyT_eq (pk : List Nat) {n : Nat} (hn : n < 2048) :
    coef (keyT pk (n / 256)) (n % 256) = (Spec.unpack 10 ((pk.drop 32).take 2560) 0 n : Nat) := by
  have := unpack_lt (c := 10) (b := (pk.drop 32).take 2560) 0 n
  rw [keyT, coef_ofInts _ (Nat.mod_lt _ (by decide)), ← List.drop_drop, show 320 * (n / 256) = 32 * 10 * (n / 256) by omega,
    unpack_in_row 10 _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  rw [unpack_slice (by omega), Spec.unpack] at this ⊢
  omega
end MlDsa.PPf
