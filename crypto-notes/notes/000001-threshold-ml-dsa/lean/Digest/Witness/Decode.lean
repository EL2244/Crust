import Digest.Proof.Decode

/-!
# Witnesses and controls for decoding

The hypotheses hold together at full size, the bound on the noise is met, and decoding fails once the
set is too large or no key is planted.
-/

namespace Digest.Witness

open Finset Matrix

/-- The polynomial with all coefficients equal to a. -/
def flat (a : ℤ) : RZ := .of fun _ => a

/-- The worst case for n indices: a trapdoor of ones, errors of 6, all digits at their bounds, and
remainders at the end that adds to the noise. -/
def K : Trapdoor := .of fun _ _ => flat 1
def E : Matrix (Fin 2) (Fin 2) RZ := .of fun _ _ => flat 6
def X : Digits := .of fun c g => flat (bound c g)
def τ : Matrix Row (Fin 6) RZ := fromRows (.of fun _ _ => flat ρ) 0
def M (G : Matrix (Fin 16) (Fin 2) RP) {n : ℕ} (j i : Fin n) : KeyMatrix :=
  fromRows G (red K * G + red E + if i = j then Λ • 1 else 0)
def D (G : Matrix (Fin 16) (Fin 2) RP) {n : ℕ} (j : Fin n) : Value := ∑ i, M G j i * red X - red τ

variable (G : Matrix (Fin 16) (Fin 2) RP)

theorem opens {n : ℕ} (j : Fin n) : Opens (M G j) univ (D G j) fun _ => X := by
  refine ⟨fun _ _ c g u => by simp [X, flat], τ, fun t g _ => ⟨fun u => ?_, by simp [D]⟩⟩
  rcases t with t | r <;> simp [τ, flat]

theorem lower {n : ℕ} (j i : Fin n) :
    (M G j i).toRows₂ = red K * (M G j i).toRows₁ + red E + if i = j then Λ • 1 else 0 := by
  rw [M, toRows₁_fromRows, toRows₂_fromRows]

/-- A trapdoor and an opening exist together for 4,096 indices, under any upper block. -/
theorem full (j : Fin 4096) :
    IsTrapdoor (M G j) univ j K ∧ Opens (M G j) univ (D G j) fun _ => X :=
  ⟨⟨mem_univ _, by simp, fun _ _ _ => by simp [K, flat],
    fun i _ => ⟨E, fun _ _ _ => by simp [E, flat], lower G j i⟩⟩, opens G j⟩

private theorem top (a b : ℤ) (f : RZ) (hf : ∀ v, f v = b) : (flat a * f) 255 = 256 * (a * b) := by
  have : ∀ v : Fin 256, v ≤ 255 := fun v => Fin.le_last v
  simp [Poly.mul_apply, Poly.sign, this, flat, hf]

/-- The noise of the worst case, at the last coefficient of the first digit. -/
theorem noise_worst (n : ℕ) :
    noise (univ : Finset (Fin n)) K (fun _ => E) (fun _ => X - midDigits) (τ - midRest) 0 0 255 =
      n * 2055168 + 8595288859 := by
  have h0 := top 6 827 ((X - midDigits) 0 0) fun v => by simp [X, midDigits, middle, flat, bound]
  have h1 := top 6 511 ((X - midDigits) 1 0) fun v => by simp [X, midDigits, middle, flat, bound]
  have h2 : ∀ t, (flat 1 * (τ - midRest) (.inl t) 0) 255 = 256 * (1 * 2097947) := fun t =>
    top 1 _ _ fun v => by simp [τ, midRest, middle, flat, ρ]
  have h3 : (τ - midRest) (.inr 0) 0 255 = -2097947 := by simp [τ, midRest, middle, ρ]
  simp only [noise, K, E, Matrix.of_apply, Poly.sub_apply, Poly.add_apply, Poly.sum_apply,
    Fin.sum_univ_two, Poly.natCast_mul_apply, h0, h1, h2, h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- At 4,096 indices the noise meets the bound that the proof of decoding uses. -/
theorem noise_meets_bound :
    noise (univ : Finset (Fin 4096)) K (fun _ => E) (fun _ => X - midDigits) (τ - midRest) 0 0 255 =
      17013256987 := by rw [noise_worst]; norm_num

/-- Control: with 6,000 indices every other clause of a trapdoor holds, and decoding fails. -/
theorem too_many (j : Fin 6000) : decode K (∑ i, M G j i) (D G j) ≠ X := by
  intro h
  have := decode_apply (X := fun _ => X) (E := fun _ => E) (τ := τ) (D := D G j) (mem_univ j)
    (fun i _ => lower G j i) (fun t g _ => by simp [D]) (c := 0) (g := 0) (by simp [bound]) 255
  have hx : X 0 0 255 = 1654 := by simp [X, flat, bound]
  rw [h, noise_worst, hx, Int.natCast_div, ZMod.val_intCast, Λ_eq, P_eq] at this
  norm_num at this

/-- Control: with no planted key one digest has two openings that differ, so no decoder exists. -/
theorem unplanted : ∃ (M : Unit → KeyMatrix) (D : Value) (X X' : Unit → Digits),
    Opens M univ D X ∧ Opens M univ D X' ∧ X () ≠ X' () := by
  have any : ∀ Y : Digits, InRange Y → Opens (fun _ : Unit => 0) univ 0 fun _ => Y := fun Y hY =>
    ⟨fun _ _ => hY, 0, fun t g _ => ⟨fun u => by simp, by simp [red]⟩⟩
  refine ⟨_, _, _, _, any X fun c g u => by simp [X, flat], any 0 fun c g u => by simp, fun h => ?_⟩
  have := congrArg (fun Y : Digits => Y 0 0 0) h
  simp [X, flat, bound] at this

end Digest.Witness
