import Model.Reject.NumC1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub
namespace Num.CoefAux

def O130 : Nat := fact 130 / 2 ^ 128
def O65 : Nat := fact 65 / 2 ^ 63
def SC : Nat := 128 * O130 ^ 14
def BB : Nat := 2 ^ 9950 + 1
noncomputable def clN : List Nat := normL ((List.range 66).map fun i => 4 ^ i * O130 / fact (2 * i))
noncomputable def gb : List Nat := normL ((List.range 66).map fun j => 2 ^ j * O65 / fact j)
noncomputable def clI : List Int := clN.map Int.ofNat
theorem cl_spec : ∀ i, i < 66 → 4 ^ i * O130 / fact (2 * i) * fact (2 * i) = 4 ^ i * O130 ∧
    2 ^ i * O65 / fact i * fact i = 2 ^ i * O65 ∧ SC * (4 ^ i * 67686 ^ (2 * i)) < BB * fact (2 * i) := by
  decide +kernel
theorem scale_pos : 0 < SC * O65 := by decide +kernel

noncomputable def pI (a : Nat → Int) : Nat → Nat → Int
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => sumTo (k + 1) (fun i => clI.getD i 0 * (a 0 * a 0) ^ i * pI (fun r => a (r + 1)) n (k - i))
noncomputable def pk (B M : Int) (a : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => horner (a 0 * a 0 * B) clI * pk B M (fun r => a (r + 1)) n % M
noncomputable def pT (k : Nat) : Int := pI (wAt 0) 14 k + 7 * pI (wAt 1) 14 k + 21 * pI (wAt 2) 14 k + 35 * pI (wAt 3) 14 k
  + 35 * pI (wAt 4) 14 k + 21 * pI (wAt 5) 14 k + 7 * pI (wAt 6) 14 k + pI (wAt 7) 14 k
def MM : Int := (BB ^ 66 : Nat)
noncomputable def nT : Int := (pk BB MM (wAt 0) 14 + 7 * pk BB MM (wAt 1) 14 + 21 * pk BB MM (wAt 2) 14
  + 35 * pk BB MM (wAt 3) 14 + 35 * pk BB MM (wAt 4) 14 + 21 * pk BB MM (wAt 5) 14
  + 7 * pk BB MM (wAt 6) 14 + pk BB MM (wAt 7) 14) % MM
noncomputable def QL : List Nat := normL ((List.range 66).map fun k => (nT / (BB ^ k : Nat) % BB).toNat)
noncomputable def glA : List Nat := normL (powMul 167767695 gb 1)
noncomputable def glE : List Nat := normL ((List.range 66).map fun j => if j % 2 = 0 then glA.getD j 0 else 0)
noncomputable def glO : List Nat := normL ((List.range 66).map fun j => if j % 2 = 0 then 0 else glA.getD j 0)
noncomputable def GP : List Nat := convD glE QL
noncomputable def GM : List Nat := convD glO QL

attribute [local irreducible] fact O130 O65 BB radT momT

theorem clI_length : clI.length = 66 := by rw [clI, List.length_map, clN, normL_eq, List.length_map, List.length_range]
theorem clI_getD {i : Nat} (hi : i < 66) : clI.getD i 0 = ((4 ^ i * O130 / fact (2 * i) : Nat) : Int) := by
  rw [clI, clN, normL_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hi]; rfl

theorem pI_cast (n : Nat) : ∀ (a : Nat → Int) (k : Nat), k < 66 →
    ((pI a n k : Int) : ℝ) = 4 ^ k * (O130 : ℝ) ^ n * radT a n (2 * k) := by
  induction n with
  | zero =>
    intro a k _
    rw [pI, radT_zero]
    by_cases h : k = 0
    · rw [if_pos h, if_pos (by omega), Ring.intCast_one, h, Semiring.pow_zero, Semiring.pow_zero]; grind
    · rw [if_neg h, if_neg (by omega), Ring.intCast_zero, Semiring.mul_zero]
  | succ n ih =>
    intro a k hk
    rw [pI, intCast_sumTo, radT_even, ← sumTo_mul_left]
    apply sumTo_congr; intro i hi
    have c := congrArg (fun z : Nat => (z : ℝ)) (cl_spec i (by omega)).1
    simp only [Noise.cast_mul, cast_pow] at c
    rw [Noise.cast_lit 4] at c
    have h1 : ((fact (2 * i) : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos _)
    have p4 : (4 : ℝ) ^ k = 4 ^ i * 4 ^ (k - i) := by rw [← Semiring.pow_add]; congr 1; omega
    rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_mul, ih _ _ (by omega), term,
      Noise.pow_mul', Semiring.pow_two, Semiring.pow_succ, clI_getD (by omega), Ring.intCast_natCast, p4]
    generalize ((4 ^ i * O130 / fact (2 * i) : Nat) : ℝ) = x at *
    generalize (((a 0 : Int) : ℝ) * ((a 0 : Int) : ℝ)) ^ i = w
    generalize (O130 : ℝ) ^ n = G
    generalize (4 : ℝ) ^ (k - i) = u
    generalize radT _ n _ = R
    have e : (4 : ℝ) ^ i * u * (G * (O130 : ℝ)) * (w / ((fact (2 * i) : Nat) : ℝ) * R)
      = (4 ^ i * (O130 : ℝ)) * (u * G * (w / ((fact (2 * i) : Nat) : ℝ) * R)) := by grind
    rw [e, ← c]; grind

theorem pk_eq (B : Int) (n : Nat) : ∀ a : Nat → Int,
    val B (pI a n) 66 % B ^ 66 = pk B (B ^ 66) a n % B ^ 66 := by
  induction n with
  | zero =>
    intro a
    rw [val, sumTo_single 66 0 _ (by omega) (fun i _ h => by rw [pI, if_neg h, Int.zero_mul]), pI, pk]
    simp
  | succ n ih =>
    intro a
    have e : horner (a 0 * a 0 * B) clI = val B (fun i => clI.getD i 0 * (a 0 * a 0) ^ i) 66 := by
      rw [horner_eq, clI_length, val]
      exact sumTo_congr (fun i _ => by rw [Int.mul_pow, Int.mul_assoc])
    have p : pI a (n + 1) = fun k => sumTo (k + 1) (fun i =>
        (fun i => clI.getD i 0 * (a 0 * a 0) ^ i) i * pI (fun r => a (r + 1)) n (k - i)) := by
      funext k; rw [pI]
    rw [p, val_mul_mod, pk, Int.emod_emod, e, Int.mul_emod, ih, ← Int.mul_emod]

attribute [local irreducible] pI pk clI

theorem pT_cast {k : Nat} (hk : k < 66) : ((pT k : Int) : ℝ) = 4 ^ k * (SC : ℝ) * momT (2 * k) := by
  have lit : ∀ n : Nat, ((OfNat.ofNat n : Int) : ℝ) = OfNat.ofNat n := Ring.intCast_ofNat
  rw [momT_eq, pT]
  simp only [Ring.intCast_add, Ring.intCast_mul, pI_cast _ _ _ hk]
  rw [lit 7, lit 21, lit 35, SC, Noise.cast_mul, cast_pow, Noise.cast_lit 128]
  generalize (O130 : ℝ) ^ 14 = F
  generalize (4 : ℝ) ^ k = u
  grind

attribute [local irreducible] SC

theorem pT_range (k : Nat) (hk : k < 66) : 0 ≤ pT k ∧ pT k < BB := by
  have r := momT_range k
  have u : (0 : ℝ) ≤ 4 ^ k * (SC : ℝ) := mul_nonneg' (pow_nonneg' (by grind) k) (Noise.cast_nonneg _)
  refine ⟨?_, ?_⟩
  · have a := mul_nonneg' u r.1
    rw [← pT_cast hk, ← Ring.intCast_zero] at a
    exact OrderedRing.le_of_intCast_le_intCast (R := ℝ) _ _ a
  · have f := Noise.cast_pos (K := ℝ) (fact_pos (2 * k))
    have t1 : term ((67686 : Nat) : ℝ) (2 * k) * (fact (2 * k) : Nat) = ((67686 ^ (2 * k) : Nat) : ℝ) := by
      rw [term, cast_pow]; grind
    have b := mul_le_right (Std.le_of_lt f) (mul_le_left u r.2)
    have d := Noise.cast_lt (K := ℝ) (cl_spec k hk).2.2
    rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, cast_pow 4, Noise.cast_lit 4, ← t1] at d
    rw [← pT_cast hk] at b
    have e : ((pT k : Int) : ℝ) < (((BB : Nat) : Int) : ℝ) := by
      rw [Ring.intCast_natCast]
      generalize term ((67686 : Nat) : ℝ) (2 * k) = T at *
      generalize (4 : ℝ) ^ k = z at *
      exact Noise.lt_of_mul_lt f (by grind)
    exact OrderedRing.lt_of_intCast_lt_intCast (R := ℝ) _ _ e

theorem pT_eq {k : Nat} (hk : k < 66) : pT k = nT / (BB ^ k : Nat) % BB := by
  have hM : MM = (BB : Int) ^ 66 := Int.natCast_pow _ _
  have lin : val BB pT 66 = val BB (pI (wAt 0) 14) 66 + 7 * val BB (pI (wAt 1) 14) 66
      + 21 * val BB (pI (wAt 2) 14) 66 + 35 * val BB (pI (wAt 3) 14) 66 + 35 * val BB (pI (wAt 4) 14) 66
      + 21 * val BB (pI (wAt 5) 14) 66 + 7 * val BB (pI (wAt 6) 14) 66 + val BB (pI (wAt 7) 14) 66 := by
    simp only [val, ← sumTo_mul_left, ← sumTo_add]
    exact sumTo_congr (fun i _ => by unfold pT; grind)
  have r := val_range (B := BB) (f := pT) (n := 66) pT_range
  have e : val BB pT 66 = nT := by
    rw [← Int.emod_eq_of_lt r.1 r.2, lin, nT, hM]
    have m := fun nb => pk_eq BB 14 (wAt nb)
    have add : ∀ {M a a' b b' : Int}, a % M = a' % M → b % M = b' % M → (a + b) % M = (a' + b') % M :=
      fun h1 h2 => by rw [Int.add_emod, h1, h2, ← Int.add_emod]
    have mul : ∀ {M a a' : Int} (c : Int), a % M = a' % M → (c * a) % M = (c * a') % M :=
      fun c h => by rw [Int.mul_emod, h, ← Int.mul_emod]
    exact add (add (add (add (add (add (add (m 0) (mul 7 (m 1))) (mul 21 (m 2))) (mul 35 (m 3))) (mul 35 (m 4)))
      (mul 21 (m 5))) (mul 7 (m 6))) (m 7)
  rw [← e, Int.natCast_pow, val_digit pT_range hk]

attribute [local irreducible] nT pT

theorem QL_length : QL.length = 66 := by rw [QL, normL_eq, List.length_map, List.length_range]
theorem at_QL {k : Nat} (hk : k < 66) : at' QL k = 4 ^ k * (SC : ℝ) * momT (2 * k) := by
  rw [at', QL, getD_range 66 _ hk, ← pT_eq hk, ← pT_cast hk, ← Ring.intCast_natCast, Int.toNat_of_nonneg (pT_range k hk).1]

theorem at_gl {j : Nat} (hj : j < 66) : at' glE j - at' glO j = 4 ^ j * (O65 : ℝ) * term (-(167767695 / 2 : ℝ)) j := by
  have a : at' glA j = 4 ^ j * (O65 : ℝ) * term (167767695 / 2 : ℝ) j := by
    have c := congrArg (fun z : Nat => (z : ℝ)) (cl_spec j hj).2.1
    have h1 : ((fact j : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos _)
    simp only [Noise.cast_mul, cast_pow] at c
    have p : (167767695 : ℝ) ^ j = (167767695 / 2 : ℝ) ^ j * 2 ^ j := by
      rw [← CommSemiring.mul_pow]; congr 1; grind
    have p4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← CommSemiring.mul_pow]; congr 1; grind
    rw [at', glA, normL_eq, powMul_getD, gb, getD_range 66 _ hj, Nat.one_mul, Noise.cast_mul, cast_pow,
      Noise.cast_lit 167767695, p, p4, term]
    rw [Noise.cast_lit 2] at c
    generalize ((2 ^ j * O65 / fact j : Nat) : ℝ) = x at *
    generalize (167767695 / 2 : ℝ) ^ j = w
    generalize (2 : ℝ) ^ j = t at *
    have e : t * t * (O65 : ℝ) * (w / ((fact j : Nat) : ℝ)) = t * (O65 : ℝ) * (t * (w / ((fact j : Nat) : ℝ))) := by grind
    rw [e, ← c]; grind
  rw [term_neg_par, at', at', glE, glO, getD_range 66 _ hj, getD_range 66 _ hj]
  unfold at' at a
  split
  · rw [a, Noise.cast_zero]; grind
  · rw [a, Noise.cast_zero]; grind

theorem at_G {k : Nat} (hk : k < 66) : at' GP k - at' GM k = ((4 ^ k * (SC * O65) : Nat) : ℝ) * hm (2 * k) := by
  rw [GP, GM, at_convD _ _ (by rw [QL_length]; exact hk), at_convD _ _ (by rw [QL_length]; exact hk), ← sumTo_sub,
    hm_even, ← sumTo_mul_left]
  apply sumTo_congr; intro j hj
  have := at_gl (j := j) (by omega)
  have p4 : (4 : ℝ) ^ k = 4 ^ j * 4 ^ (k - j) := by rw [← Semiring.pow_add]; congr 1; omega
  rw [at_QL (by omega), Noise.cast_mul, Noise.cast_mul, cast_pow, Noise.cast_lit 4, p4]
  generalize at' glE j = a at *
  generalize at' glO j = b at *
  generalize term (-(167767695 / 2 : ℝ)) j = t at *
  generalize (4 : ℝ) ^ j = u at *
  generalize (4 : ℝ) ^ (k - j) = z at *
  have e : a = b + u * (O65 : ℝ) * t := by grind
  rw [e]; grind

def numN (P M k : Nat) : Nat := 91 ^ (2 * k) * fact (2 * k) * ((P - M + (M - P)) * (P - M + (M - P)))
def denN (k : Nat) : Nat := (92 * 167767695) ^ (2 * k) * (4 ^ k * (SC * O65) * (4 ^ k * (SC * O65)))

theorem denN_pos (k : Nat) : 0 < denN k := by
  have a : 0 < 4 ^ k * (SC * O65) := Nat.mul_pos (Nat.pow_pos (by omega)) scale_pos
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos a a)

theorem e2_formula {k : Nat} (hk : k < 66) :
    e2 cf (2 * k) * (denN k : ℝ) = (numN (GP.getD k 0) (GM.getD k 0) k : ℝ) := by
  have g := at_G hk
  unfold at' at g
  generalize GP.getD k 0 = P at *
  generalize GM.getD k 0 = M at *
  have d : ((P - M + (M - P) : Nat) : ℝ) * ((P - M + (M - P) : Nat) : ℝ) = ((P : ℝ) - M) * ((P : ℝ) - M) := by
    rcases Nat.le_total P M with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Noise.cast_sub h]; grind
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Noise.cast_sub h]
  have b : be ^ (2 * k) * be ^ (2 * k) * (92 * 167767695 : ℝ) ^ (2 * k) = 91 ^ (2 * k) := by
    rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, be_sq]; congr 1; grind
  have h1 : ((fact (2 * k) : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos _)
  rw [e2, cf_eq, numN, denN, Noise.cast_mul (_ * fact (2 * k)), Noise.cast_mul (P - M + (M - P)), d, g,
    Noise.cast_mul (91 ^ (2 * k)), Noise.cast_mul ((92 * 167767695) ^ (2 * k)), Noise.cast_mul (4 ^ k * (SC * O65)),
    cast_pow 91, cast_pow (92 * 167767695), Noise.cast_mul 92, Noise.cast_lit 91, Noise.cast_lit 92,
    Noise.cast_lit 167767695, ← b]
  generalize ((4 ^ k * (SC * O65) : Nat) : ℝ) = S
  generalize be ^ (2 * k) = x
  generalize (92 * 167767695 : ℝ) ^ (2 * k) = z
  generalize hm (2 * k) = H
  generalize ((fact (2 * k) : Nat) : ℝ) = F at *
  grind

end Num.CoefAux
end Rej
