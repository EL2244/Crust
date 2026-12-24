import LowerBounds.Aggregate.Uncapped.Witness
/-! # The signer of FIPS 204 with no cap is a rule past the cap

Attempt `i`, counted from 0, reads the five polynomials of ExpandMask at the counters `5 i` to `5 i + 4`, written in two bytes.
The table of the model holds the counters 0 to 65,534, five to a nonce, and a further table `extra` holds 65,535. The rule
`wraps` makes the attempts 13,107 to 65,535. With it the signer of `Size65Uncapped` is the loop of the standard over one full
period of the counter, after which the loop repeats its attempts and never returns. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle

theorem first_add {S : Type} (n : ℕ) : ∀ (m : ℕ) (f : ℕ → Option S),
    (first fun i : Fin (m + n) => f i) = (first fun i : Fin m => f i).or (first fun i : Fin n => f (m + i))
  | 0, f => by rw [Nat.zero_add]; simp [first]
  | m + 1, f => by
    rw [Nat.add_right_comm, first_succ, first_succ, Option.or_assoc]
    exact congrArg _ ((first_add n m fun i => f (i + 1)).trans (by simp only [Nat.add_right_comm m 1]; rfl))

namespace MLDSA
set_option linter.constructorNameAsVariable false
variable {N : ℕ} {M : Type}

/-- One polynomial of ExpandMask for each nonce seed. -/
abbrev Extra := Dig → Fin 256 → Fin 1048576
/-- The polynomial that ExpandMask gives at the counter `c`. -/
def maskPoly (tb : Dig × Fin 13107 → Nonce) (extra : Extra) (s : Dig) (c : ℕ) : Fin 256 → Fin 1048576 :=
  if h : c < 65535 then fun k => tb (s, ⟨c / 5, by omega⟩) (finProdFinEquiv ((⟨c % 5, by omega⟩ : Fin 5), k)) else extra s
/-- The nonce of attempt `i` from the nonce seed `s` (FIPS 204, Algorithms 11 and 34). -/
def nonceAt (tb : Dig × Fin 13107 → Nonce) (extra : Extra) (s : Dig) (i : ℕ) : Nonce :=
  fun p => maskPoly tb extra s ((5 * i + (Fin.divNat (m := 5) (n := 256) p).val) % 65536) (Fin.modNat (m := 5) (n := 256) p)

/-- The first 13,107 nonces are those of the table. -/
theorem nonceAt_eq (tb extra s) (i : Fin 13107) : nonceAt tb extra s i = tb (s, i) := by
  funext p
  have h5 := (Fin.divNat (m := 5) (n := 256) p).isLt
  have hi := i.isLt
  have e : (5 * i.val + (Fin.divNat (m := 5) (n := 256) p).val) % 65536 =
      5 * i.val + (Fin.divNat (m := 5) (n := 256) p).val := by omega
  unfold nonceAt maskPoly
  rw [e, dif_pos (by omega)]
  have e1 : (⟨(5 * i.val + (Fin.divNat (m := 5) (n := 256) p).val) / 5, by omega⟩ : Fin 13107) = i :=
    Fin.ext (by show _ / 5 = i.val; omega)
  have e2 : (⟨(5 * i.val + (Fin.divNat (m := 5) (n := 256) p).val) % 5, by omega⟩ : Fin 5) =
      Fin.divNat (m := 5) (n := 256) p := Fin.ext (by show _ % 5 = _; omega)
  simp only [e1, e2]
  exact congrArg _ (finProdFinEquiv.apply_symm_apply p)
/-- The nonces repeat after 65,536 attempts. -/
theorem nonceAt_period (tb extra s) (i : ℕ) : nonceAt tb extra s (i + 65536) = nonceAt tb extra s i := by
  funext p; unfold nonceAt; congr 1; omega

/-- The attempts 13,107 to 65,535 of the standard's loop, from the nonce seed `s`. -/
def rest (k : Key) (h : W1 → Seed) (tb : Dig × Fin 13107 → Nonce) (extra : Extra) (s : Dig) : Option Signature :=
  signer.sign k h fun i : Fin 52429 => nonceAt tb extra s (13107 + i)

/-- The capped signer on the table's nonces, and then `rest`, is the standard's loop over 65,536 attempts. -/
theorem loop_eq (k : Key) (h : W1 → Seed) (tb extra s) : (signer.sign k h fun i => tb (s, i)).or (rest k h tb extra s) =
    signer.sign k h fun i : Fin 65536 => nonceAt tb extra s i := by
  have := first_add 52429 13107 fun i => signer.attempt k h (nonceAt tb extra s i)
  simp only [nonceAt_eq] at this
  exact this.symm

/-- **The rule of FIPS 204** for hedged signers. The table for the counter 65,535 is read from the scheme's coins. -/
def wraps (A : Design M N 13107) (extra : A.Ω → Extra)
    (z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107) (rnd : Fin N → Rho) (j : Fin N) (d : Dig) :
    Option Signature :=
  rest (A.key z.ω.1 j) (fun w => z.H (d, w)) z.ω.2.2 (extra z.ω.1) (z.ω.2.1 (A.stored z.ω.1 j, rnd j, d))

/-- With this rule each signer of the two games runs the standard's loop, from the nonce seed `ρ'' = H(K, rnd, μ)`. -/
theorem wraps_eq (A : Design M N 13107) (extra : A.Ω → Extra)
    (z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107) (rnd : Fin N → Rho) (d : Fin N → Dig) (j : Fin N) :
    A.signU signer (wraps A extra) (A.derive z rnd d) rnd j (d j) = signer.sign (A.key z.ω.1 j) (fun w => z.H (d j, w))
      fun i : Fin 65536 => nonceAt z.ω.2.2 (extra z.ω.1) (z.ω.2.1 (A.stored z.ω.1 j, rnd j, d j)) i :=
  loop_eq ..

/-- **Witness.** With a uniform table for the counter 65,535, the standard's signers meet the premises of `Size65Uncapped`. -/
theorem points_meets_standard [Fintype M] (msg : Fin N → M) (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    (pointsIn msg Extra 13107).SoundUncapped signer pick (wraps _ Prod.snd) N N N (6144 * N + 384) (N / 2 ^ 53)
      (N / 2 ^ 53) := (points_meets_uncapped msg Extra hN hp _).2.2.1
end MLDSA
end LowerBounds.Aggregate
