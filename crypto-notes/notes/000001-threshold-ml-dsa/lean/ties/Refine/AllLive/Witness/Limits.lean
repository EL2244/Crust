import Refine.AllLive.Main
/-! # Three limits of the claims, and what a returned bind shows -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Common Aeneas Aeneas.Std Result all_live

theorem ofFn_head (f : ℕ → Fin 256) : (List.ofFn fun i : Fin 481 => f i) = f 0 :: List.ofFn fun i : Fin 480 => f (i + 1) := by
  rw [List.ofFn_succ]; rfl
theorem shared : Shared := by
  intro s b h
  have e : Fips204.integerToBytes 0 2 = [0, 0] := by decide +kernel
  have f0 : standard.fips (List.ofFn s ++ [0, 0]) 0 = Fips204.Keccak.shake256 (List.ofFn s ++ [0, 0]) 0 := rfl
  simp only [b, f0] at h ⊢
  generalize hb : Fips204.Keccak.shake256 (List.ofFn s ++ [0, 0]) = b at h ⊢
  have v : Fips204.toVec (Refine.Mldsa.vectorsOf Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn s)).1 0 =
      4 - (((b 0).val % 16 : ℕ) : ℤ) := by
    have a : Fips204.toVec (Refine.Mldsa.vectorsOf Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn s)).1 0 =
        (Fips204.coeffFromHalfByte Fips204.ml65 ((Refine.Mldsa.halves Fips204.ml65 Fips204.real Refine.Mldsa.used
          (List.ofFn s ++ Fips204.integerToBytes 0 2)).getD 0 0)).getD 0 := by
      simp [Fips204.toVec, Refine.Mldsa.vectorsOf, Refine.Mldsa.boundedPoly, Fin.divNat, Fin.modNat]
    have c : Fips204.coeffFromHalfByte Fips204.ml65 ((b 0).val % 16) = some (4 - (((b 0).val % 16 : ℕ) : ℤ)) := by
      simp [Fips204.coeffFromHalfByte, Fips204.ml65, h]
    have l : (Refine.Mldsa.halves Fips204.ml65 Fips204.real Refine.Mldsa.used
          (List.ofFn s ++ Fips204.integerToBytes 0 2)).getD 0 0 = (b 0).val % 16 := by
      rw [e]
      show (List.flatMap _ (List.ofFn fun i : Fin 481 => Fips204.Keccak.shake256 (List.ofFn s ++ [0, 0]) i)).getD 0 0 = _
      rw [hb, ofFn_head b, List.flatMap_cons, List.filter_cons, c]
      rfl
    rw [a, l, c]; rfl
  show (Fin.ofNat 9 (Fips204.toVec (Refine.Mldsa.vectorsOf Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn s)).1 0 + 4).toNat).val = _
  rw [v, Fin.val_ofNat]; omega
theorem blind : Blind := fun Y K K' A h => (carried Y K A h).2.1.trans (carried Y K' A h).2.1.symm
theorem silent : Silent := fun X d ct e hl h φ O c => by
  have := c.dec d ct hl
  rw [show ext.decaps (X := X) d ct = fail e from h] at this
  exact (WP.spec_fail e).1 this

theorem fail_ne {β : Type} {e} {r : β} : (fail e : Result β) ≠ ok r :=
  fun h => (WP.spec_fail (p := fun _ => True) e).1 (h ▸ WP.spec.ret trivial)
theorem div_ne {β : Type} {r : β} : (div : Result β) ≠ ok r :=
  fun h => (WP.spec_div (p := fun _ => True)).1 (h ▸ WP.spec.ret trivial)
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, (bind_tc_ok a f).symm.trans h⟩
  | vis i k =>
    obtain ⟨e⟩ := i
    have : (Result.vis (.fail e) k : Result α) = fail e := by
      show _ = Result.vis (.fail e) PEmpty.elim
      congr 1; funext x; exact x.elim
    rw [this] at h
    exact (fail_ne ((bind_tc_fail e f).symm.trans h)).elim
  | div => exact (div_ne ((bind_tc_div f).symm.trans h)).elim
theorem limits : Limits := ⟨shared, blind, silent⟩
end AllLive.Tie.Witness
