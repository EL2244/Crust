import ExactSeeds.Proof.LinesFold
import ExactSeeds.Statement.Circuits
import ExactSeeds.Proof.LinesFillKey
/-! # Digits modulo `p`, their one-hot vectors, the link to a slot, and the digits of the key -/
noncomputable section
namespace ExactSeeds.Proof
open Classical ExactSeeds.Lines
open Common hiding shown
open Finset hiding fold

theorem shown_some {b m h : ℕ} (e : shown b m = some h) : m / 64 ≠ 0 ∧ h = m / 2 ^ b := by
  unfold shown at e
  split_ifs at e with c
  exact ⟨c, (Option.some.inj e).symm⟩
theorem digit : Digit := by
  intro b T hb hT m
  have hn := names_p hT
  have hs : T % 1021 < 1021 := Nat.mod_lt _ (by norm_num)
  have hm : m = fold 10 3 T % 2 ^ 10 := rfl
  clear_value m
  have h1 : m / 64 = (T % 1021 + 3) / 64 := by omega
  have h2 : m / 64 ≠ 0 → fold 10 3 T = T % 1021 + 3 ∧ m = T % 1021 + 3 := fun _ => by omega
  refine ⟨h1, ?_, fun h e => ?_⟩
  · unfold shown
    by_cases c : m / 64 = 0
    · rw [if_pos c, if_pos (h1 ▸ c)]
    · rw [← (h2 c).2]
  · obtain ⟨c, rfl⟩ := shown_some e
    refine ⟨(h2 c).1, ?_⟩
    have e1 := congrArg (Nat.cast : ℕ → Fp) (Nat.mod_add_div m (2 ^ b))
    have e2 := congrArg (Nat.cast : ℕ → Fp) (h2 c).2
    rw [num_bit]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_mod] at e1 e2
    linear_combination -e1 - e2

theorem powers : Powers := by
  intro b V k hb hV hk
  have hp : 2 ^ b ≤ 64 := Nat.pow_le_pow_right two_pos hb
  have inj : Set.InjOn (fun i : ℕ => (i : Fp)) (range (2 ^ b) : Finset ℕ) := fun i hi j hj e => by
    have := (ZMod.natCast_eq_natCast_iff' i j 1021).1 e
    simp only [coe_range, Set.mem_Iio] at hi hj
    omega
  have hd := Lagrange.natDegree_basis inj (mem_range.2 hk)
  unfold oneHot
  rw [← Polynomial.eval_eq_sum_range' (by rw [hd, card_range]; omega)]
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self inj (mem_range.2 hk)
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_range.2 hV)

theorem num_xor {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) : (num b fun i => bit x i + bit y i) = x ^^^ y := by
  simp only [← bit_xor]
  rw [show (fun i => bit (x ^^^ y) i) = bit (x ^^^ y) from rfl, num_bit, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)]
theorem link : Link := by
  intro b ι hb hι
  refine ⟨fun V k hV hk => ?_, ?_⟩
  · intro ϑ
    have e : ϑ = ι ^^^ V := num_xor hι hV
    rw [e, powers b V _ hb hV (Nat.xor_lt_two_pow hk (Nat.xor_lt_two_pow hι hV))]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have h' : k ^^^ ι = 0 := by
        have := congrArg (· ^^^ V) h
        simpa [Nat.xor_assoc] using this.symm
      exact Nat.xor_eq_zero_iff.1 h'
    · rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · let f : Fin (2 ^ b) → Fin (2 ^ b) := fun V => ⟨ι ^^^ V.val, Nat.xor_lt_two_pow hι V.2⟩
    have hf : Function.Involutive f := fun V => Fin.ext (by simp [f])
    conv_rhs => rw [← unif_map_equiv hf.toPerm, PMF.map_comp]
    congr 1
    funext V
    exact num_xor hι V.2

theorem coefficient_range (τ : Fin 3 × Fin 3) : ∃ c : ℕ, c ≤ 8 ∧ coefficient τ + 4 = c :=
  ⟨3 * τ.1.val + τ.2.val, by omega, by unfold coefficient; push_cast; ring⟩
theorem keyDigits : KeyDigits := by
  refine ⟨coefficient_law, fun τ T i hT e => ?_⟩
  intro four
  choose c hc hc' using fun i => coefficient_range (τ i)
  have hq : ∀ i, (coefficient (τ i) : Fq) + 4 = c i := fun i => by exact_mod_cast congrArg (Int.cast : ℤ → Fq) (hc' i)
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4
  have hW : T % q = c 0 + 16 * c 1 + 256 * c 2 + 4096 * c 3 + 65536 * c 4 + 1040385 := by
    have e' : (T : Fq) = (c 0 + 16 * c 1 + 256 * c 2 + 4096 * c 3 + 65536 * c 4 + 1040385 : ℕ) := by
      rw [e]; simp only [hq, Fin.sum_univ_five]; push_cast; norm_num; ring
    rw [(ZMod.natCast_eq_natCast_iff' _ _ q).1 e']
    exact Nat.mod_eq_of_lt (by show _ < 8380417; omega)
  have hF : fold 23 8191 T = c 0 + 16 * c 1 + 256 * c 2 + 4096 * c 3 + 65536 * c 4 + 2 ^ 20 := by
    have := names_q hT; omega
  have hfour : four = c i := by
    show (num 4 fun j => foldQ (bit T) (4 * i + j)) = _
    rw [foldQ_bit (by omega), show (fun j => bit (fold 23 8191 T) (4 * i + j)) = bit (fold 23 8191 T / 2 ^ (4 * i.val))
      from funext fun j => (bit_div _ _ j).symm, num_bit, hF]
    fin_cases i <;> simp <;> omega
  clear_value four
  subst hfour
  refine ⟨(hc' i).symm, fun T₀ ξ hξ hQ => ?_⟩
  have hp : (coefficient (τ i) : Fp) + 4 = c i := by exact_mod_cast congrArg (Int.cast : ℤ → Fp) (hc' i)
  obtain ⟨_, d1, d2⟩ := digit 0 (T₀ + c i) (by norm_num) hQ
  refine ⟨?_, fun h eh => ?_⟩
  · rw [d1, ← ZMod.val_natCast, Nat.cast_add, hξ, hp]
    congr 3; ring
  · have := (d2 h eh).2
    simp only [num_zero, Nat.cast_add, hξ, Nat.cast_zero] at this
    linear_combination -this - hp
end ExactSeeds.Proof
