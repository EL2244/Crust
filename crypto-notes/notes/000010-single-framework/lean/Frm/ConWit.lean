import Frm.ConPre
import Frm.SigInst
namespace Frm.Con
open Skel Skel.Dist Classical Lean.Grind Frm.Sig Frm.Lss Arith
open Frm.Mod (smul)
variable {K Y In HX HY Pt : Type} [Field K]

/-- The Lagrange coefficient at 0 of party i in W. -/
noncomputable def lagrange (pt : Pt → K) (W : List Pt) (i : Pt) : K := lag pt W i 0
/-- Lagrange coefficients are weights for each set of more than d parties at distinct points. -/
theorem weights_lagrange {pt : Pt → K} {W : List Pt} (hW : Distinct pt W) {d : Nat} (hd : d < W.length) :
    Weights pt d W (lagrange pt W) := by
  have pow : ∀ n, n ≤ d → ksum W (fun i => lagrange pt W i * pt i ^ n) = (0 : K) ^ n := fun n hn =>
    (ksum_lsum _ _).trans (interp_poly hW (IsPoly.pow n) (by omega) 0)
  refine ⟨?_, fun j hj => (pow (j + 1) hj).trans (by grind)⟩
  have := pow 0 (Nat.zero_le _)
  simp only [Semiring.pow_zero, Semiring.mul_one] at this
  exact this

/-- **T of N**: the allowed sets are the lists of T or more parties without repeats. -/
def tOf (cor : Pt → Bool) (T : Nat) : Pol Pt := ⟨cor, fun W => W.Nodup ∧ T ≤ W.length⟩
/-- Distinct points other than 0. -/
structure Points (pt : Pt → K) : Prop where
  ne : ∀ i, pt i ≠ 0
  inj : ∀ i j, pt i = pt j → i = j
/-- The polynomial that is 1 at 0 and vanishes on C, at the point of i. -/
def root (pt : Pt → K) (C : List Pt) (i : Pt) : K := ell (fun c => -(pt c)⁻¹) C (pt i)
variable {pt : Pt → K} (hp : Points pt)
include hp
theorem Points.unit (c : Pt) : -(pt c)⁻¹ * pt c = -1 := by have := Field.mul_inv_cancel (hp.ne c); grind
theorem Points.weights (cor : Pt → Bool) (d : Nat) (W : List Pt) (h : (tOf cor (d + 1)).ok W) :
    W.Nodup ∧ Weights pt d W (lagrange pt W) :=
  ⟨h.1, weights_lagrange (nodup_map_of_injOn pt h.1 fun a _ b _ e => hp.inj a b e) h.2⟩
omit hp

variable [FinT K] [Mod K Y]
theorem shift_univ (t : K) (G : K → Rat) : (unif (univ K)).E (fun z => G (z + t)) = (unif (univ K)).E G :=
  Unif.unifT_bij (fun z : K => z + t) (fun z => z - t) (fun _ => by grind) (fun _ => by grind) G
omit [FinT K] in
theorem smul_inj {g : Y} (hg : g ≠ 0) {a b : K} (h : smul a g = smul b g) : a = b := byContradiction fun c => hg <| by
  have z : smul (a - b) g = 0 := by
    rw [show a - b = a + -1 * b by grind, Mod.add_smul, Mod.mul_smul, h]; exact Lss.add_neg _
  have := Field.mul_inv_cancel (show a - b ≠ 0 by grind)
  rw [← Mod.one_smul (K := K) g, ← this, show (a - b) * (a - b)⁻¹ = (a - b)⁻¹ * (a - b) by grind, Mod.mul_smul, z, Lss.smul_zero]
omit [Field K] in
theorem point_le (p : K → Prop) (h : ∀ a b, p a → p b → a = b) :
    (unif (univ K)).Pr (fun a => decide (p a)) ≤ 1 / (card K : Nat) := by
  refine Rat.le_trans (le_of_eq' (Unif.unifT_Pr p)) ?_
  have : cnt p ≤ 1 := by
    by_cases e : ∃ a, p a
    · obtain ⟨a, ha⟩ := e; exact cnt_le_of_list [a] fun b hb => by rw [h b a hb ha]; simp
    · exact Nat.le_trans (cnt_le_of_list [] fun b hb => (e ⟨b, hb⟩).elim) (Nat.zero_le _)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 this) (inv_nonneg' Rat.natCast_nonneg)
/-- Schnorr signatures over a finite field, with uniform nonces, a base point g ≠ 0 and an injective input of H, meet the premises
of the key-only bounds with p = 1 / |K|. -/
theorem schnorr_fit (gen : Dist K) (chal : HY → K) {g : Y} (hg : g ≠ 0) {enc : Y → Y → In → HX}
    (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m') : (schnorr gen (univ K) chal g enc).Fit (1 / (card K : Nat)) where
  ne e := by have := mem_univ (0 : K); rw [show univ K = [] from e] at this; cases this
  shift := shift_univ
  spread r := point_le (fun d => smul d g = r) fun a b ha hb => smul_inj hg (ha.trans hb.symm)
  inj := he

section shamir
/-- The powers of the points: the matrix of Shamir's scheme. -/
abbrev powers (pt : Pt → K) (i : Pt) (j : Nat) : K := pt i ^ (j + 1)
end shamir

end Frm.Con
