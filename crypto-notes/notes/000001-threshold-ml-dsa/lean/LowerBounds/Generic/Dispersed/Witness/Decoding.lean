import LowerBounds.Generic.Dispersed.Witness.Rows
/-! # Controls on decoding -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Common LowerBounds.Exact Matrix

/-- **Control.** Among three parties at `f = 2`, the matrix of the one window is singular modulo the prime 2, which lies
under `N`. -/
theorem singular : ¬ IsUnit ((theta (N := 3) (f := 2) (g := 1) id).map (Int.cast : ℤ → ZMod 2)).det := by
  have h : clear (window (N := 3) (f := 2) (g := 1) id 0) = 2 := by decide +kernel
  rw [det_unique, map_apply, theta, show (default : Fin 1) = 0 from rfl, h, Fin.val_zero, hom_zero]
  decide

variable (X : Fips204.Xof) (b : Fips204.Bound)
/-- A key whose signatures are all encoded as bytes with the number 1, under a zero stream. -/
def ones (N T f g : ℕ) (φ : Format) : Params (standard X b) Byte where
  N := N
  T := T
  named := false
  byte := naming
  coins := Equiv.piCongrRight fun _ => naming
  encode _ _ := naming.symm 1
  formed _ := True
  master _ _ := 0
  token _ _ := 0
  stream _ _ := 0
  f := f
  gmax := g
  formats := {φ}
  noise _ _ _ := 0
  hash _ := []
  blank := (([] : Bytes), 0)

/-- The conclusion of `Signs` fails on some dealt shares, true answers and true tokens. -/
def Fails {S : Signer} {F : Type} [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) (φ : Format) (B' : ℕ) : Prop :=
  ∃ (d : ρ.Public E) (dk : _) (sk : _) (key : _), ρ.Good E B' d.pk d.pub dk (sk, key) d.ct ∧ ∃ sh ∈ (ρ.deal E dk).support,
    ∃ msg, ρ.formed msg ∧ ∃ a, (∀ ν, StrictMono (a ν)) ∧ ∃ (e : _) (A : Finset (Fin ρ.N)), ρ.T ≤ #A ∧
      ρ.honest E φ d key sh msg a e A ≠ some (ρ.encode (ρ.sigAt (sk, key) (S.rep d.pk msg)))

theorem near_zero {n : ℕ} (h : 0 < n) : near 0 n = 0 := by unfold near; exact Nat.div_eq_of_lt (by omega)
/-- Values of no bits give the zero string. -/
theorem no_bits {S : Signer} {F : Type} [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) (φ : Format) (hb : φ.b = 0)
    (hs : ∀ k x, ρ.stream k x = 0) {d key sh msg a e A s} (h : ρ.honest E φ d key sh msg a e A = some s) :
    s 0 = ρ.byte.symm 0 := by
  have hw : ∀ a j, ρ.words E φ a (fun _ => 0) j = 0 := fun a j => by
    simp only [Params.words, mul_zero, near_zero (Nat.two_pow_pos _), Nat.cast_zero, sum_const_zero, ZMod.val_zero,
      near_zero (Nat.pos_of_ne_zero (NeZero.ne E.P))]
    rw [show (fun _ : Fin φ.g => (0 : ZMod φ.p₀)) = 0 from rfl, mulVec_zero]
    exact ZMod.val_zero
  simp only [Params.honest, Params.combine, Params.send, hb, pow_zero, Nat.mod_one, hw] at h
  split_ifs at h <;> rw [← Option.some.inj h] <;> simp [Params.byteOf, hw, hs, Wrap.pad]

/-- **Control.** At 17 of 25 all refusals for decoding hold at values of 268 bits. The length of a value enters the first
bound of Lemma 2 alone, and at values of no bits the output is false. -/
theorem first_bound : ∃ (ρ : Params (standard X b) Byte) (E : ρ.Enc), ρ.Sized ∧ ρ.Decodes E (row false 1) 1 10874292 ∧
    Fails ρ E { row false 1 with b := 0 } 1 := by
  let ρ := ones X b 25 17 8 9 (row false 1)
  obtain ⟨P, _, -, hd⟩ := decodes ρ false 1 le_rfl rfl rfl rfl rfl
  refine ⟨ρ, inClear ρ P 1, ⟨by change 17 ≤ 25; omega, by change 25 ≤ 255; omega, naming_zero⟩, hd,
    ⟨(([] : Bytes), Vector.replicate 6 (Vector.replicate 256 0)), (), (([] : Bytes), 0), 0⟩, fun _ => 1, ([] : Bytes), 0,
    inClear_good ρ P 1 _ _, _, (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩, [], trivial,
    fun _ => Fin.castLE (by change 8 + 9 ≤ 25; omega), fun _ => Fin.strictMono_castLE _, fun _ _ => 0, univ,
    by change 17 ≤ #(univ : Finset (Fin 25)); simp, fun h => ?_⟩
  exact absurd (naming.symm.injective (no_bits ρ _ _ rfl (fun _ _ => rfl) h)) (by decide)

/-- **Control.** With one party the third bound of Lemma 2 is empty: at `P = 2`, `p₀ = 3`, words of one bit and no noise,
all other refusals for decoding hold, and Combine stops. -/
theorem one_party : ∃ (ρ : Params (standard X b) Byte) (E : ρ.Enc) (φ : Format), ρ.N = 1 ∧ ρ.T = 1 ∧ ρ.f = 0 ∧ ρ.Sized ∧
    (E.P.Prime ∧ ρ.N < E.P ∧ φ.g ≤ ρ.gmax ∧ φ.p₀.Prime ∧ 2 ^ φ.κ < φ.p₀ ∧ ρ.N < φ.p₀ ∧ ρ.bits ≤ φ.np * φ.g * φ.κ ∧
      Widest ρ.N ρ.f φ.g 1 ∧ 17 * φ.p₀ * 1 ≤ 16 * 2 ^ φ.b ∧ 36 * φ.p₀ * 1 * φ.Bsm ≤ E.P ∧
      2 ^ 10 * φ.g * (ρ.N / 2) ^ (ρ.f + φ.g) * φ.κ * (0 + 1) ≤ φ.Bsm ∧
      2 ^ 192 * φ.np * spread ρ.N ρ.f φ.g * φ.κ * 0 ≤ φ.Bsm) ∧ Fails ρ E φ 0 := by
  let φ : Format := ⟨1, 1, 3, 26472, 2, 0⟩
  let ρ := ones X b 1 1 0 1 φ
  refine ⟨ρ, inClear ρ 2 0, φ, rfl, rfl, rfl, ⟨le_rfl, by change 1 ≤ 255; omega, naming_zero⟩,
    ⟨Nat.prime_two, Nat.one_lt_two, le_rfl, Nat.prime_three, by decide, by change 1 < 3; omega,
      by simp [Wrap.bits, Wrap.extra, ρ, ones, φ], widest_all 0 1,
      by decide, Nat.zero_le _, by simp [ρ, ones, φ], Nat.zero_le _⟩,
    ⟨(([] : Bytes), Vector.replicate 6 (Vector.replicate 256 0)), (), (([] : Bytes), 0), 0⟩, fun _ => 1, ([] : Bytes), 0,
    inClear_good ρ 2 0 _ _, _, (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩, [], trivial,
    fun _ => id, fun _ => strictMono_id, fun _ _ => 0, univ, by change 1 ≤ #(univ : Finset (Fin 1)); simp, fun h => ?_⟩
  have words : ρ.words (inClear ρ 2 0) φ id (fun _ => 2) ⟨0, by decide⟩ = 2 := by
    have hM : (theta (N := 1) (f := 0) (g := 1) id).map (Int.cast : ℤ → ZMod 3) = 1 := by
      have h : clear (window (N := 1) (f := 0) (g := 1) id 0) = 1 := by decide +kernel
      ext r j
      rw [Subsingleton.elim r 0, Subsingleton.elim j 0, map_apply, theta, h, Fin.val_zero, hom_zero]
      simp
    change (((((theta (N := 1) (f := 0) (g := 1) id).map (Int.cast : ℤ → ZMod 3))⁻¹ *ᵥ fun r : Fin 1 => ((near (3 * (∑ t ∈ places 0 r,
      (weight (window (N := 1) (f := 0) (g := 1) id r) (node 1 (id t)) : ZMod 2) * (near (2 * 2) (2 ^ 2) : ℕ)).val) 2 : ℕ) : ZMod 3)) 0).val) = 2
    rw [hM, inv_one, one_mulVec]
    decide +kernel
  have bit : ∀ x eta mu A, ρ.bit (ρ.circuit x eta mu A) 0 = true := fun x eta mu A => by
    change (naming ((Params.bytes (ρ.circuit x eta mu A)).getD (0 : Fin 3309) 0)).val.testBit 0 = true
    rw [Params.bytes_sig]
    change (naming (naming.symm 1 + 0)).val.testBit 0 = true
    rw [add_zero, Equiv.apply_symm_apply]; rfl
  have packed : ∀ d mu A l, Params.packed (E := inClear ρ 2 0) φ d mu A 0 0 l = 1 := fun d mu A l => by
    rw [Params.packed, show φ.κ = 1 from rfl, sum_range_one, dif_pos (by simp [Format.spot, Wrap.bits])]
    change (if ρ.bit (ρ.circuit d.ct d.eta mu A) 0 then ((near (2 ^ 0 * 2) 3 : ℕ) : ZMod 2) else 0) +
      (((0 : ℕ) : ℤ) : ZMod 2) = 1
    rw [if_pos (bit d.ct d.eta mu A)]
    decide +kernel
  have value : ∀ d mu A (sh : ρ.Shares (inClear ρ 2 0)), (∀ j l, sh j l = 1) → Params.value φ d mu A sh 0 = 1 :=
    fun d mu A sh hsh => by
      rw [Params.value, sum_eq_single_of_mem (⟨0, Nat.one_pos⟩ : Fin ρ.gmax) (mem_filter.2 ⟨mem_univ _, Nat.one_pos⟩)
        fun j _ hj => absurd (Subsingleton.elim (α := Fin 1) _ _) hj]
      simp only [FHE.dot, packed, hsh, mul_one]
      exact Fin.sum_univ_one fun _ => (1 : ZMod 2)
  simp only [Params.honest, Params.combine] at h
  rw [if_neg] at h
  · exact absurd h (by simp)
  refine fun hw => absurd (hw ⟨0, by decide⟩ ⟨0, by decide⟩) (not_lt.2 (le_of_eq (words.symm.trans ?_)))
  refine congrArg (fun y => ρ.words (inClear ρ 2 0) φ id y ⟨0, by decide⟩) (funext fun t => ?_)
  rw [Params.send, value _ _ _ _ fun j l => ?_]
  · change _ = near (2 ^ 2 * ((1 : ZMod 2) + (((0 : ℕ) - (0 : ℕ) : ℤ) : ZMod 2)).val) 2 % 2 ^ 2
    decide +kernel
  · rw [show ρ.f + j.val = 0 from (Nat.zero_add _).trans (Fin.val_eq_zero j), pow_zero, mul_one]
    exact add_eq_left.2 (Fin.sum_univ_zero _)

end LowerBounds.Generic.Dispersed.Witness
