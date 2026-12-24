import Faest.Proof.Efficiency
import Faest.Proof.EufAux
import Faest.Proof.AvgReg
/-! Sanity checks of the probability model and of the assumption games. -/
namespace Faest
open Prog hiding pure bind

/-- The oracle is a function. -/
theorem probROM_same {m : Nat} (q : Query) :
    probROM ((ask (S := RO m) q).bind fun a => (ask (S := RO m) q).bind fun b => .pure (a == b)) = 1 := by
  rw [probROM_eq, wp_bind, wp_ask_miss rfl]
  simp only [wp_bind, wp_ask_hit (lookup_cons_self _ _ _), wp_pure]
  simp [ind_true]

/-- Its value at a point is uniform. -/
theorem probROM_point {m : Nat} (q : Query) (v : BitVec m) :
    probROM ((ask (S := RO m) q).bind fun a => .pure (a == v)) = 1 / 2 ^ m := by
  rw [probROM_eq, wp_bind, wp_ask_miss rfl]
  simpa using avg_ind_eq v

/-- Its values at two points are independent. -/
theorem probROM_two {m : Nat} {q q' : Query} (h : q' ≠ q) (v w : BitVec m) :
    probROM ((ask (S := RO m) q).bind fun a => (ask (S := RO m) q').bind fun b =>
      .pure (a == v && b == w)) = 1 / 2 ^ m * (1 / 2 ^ m) := by
  have e (a : BitVec m) : List.lookup q' [(q, a)] = none := by rw [lookup_cons_ne h]; rfl
  rw [probROM_eq, wp_bind, wp_ask_miss rfl]
  simp only [wp_bind, wp_ask_miss (e _), wp_pure, Bool.and_eq_true, beq_iff_eq, ind_and, avg_mul_left,
    avg_mul_right, avg_ind_eq]
  simp

theorem probROM_range {m : Nat} (p : Prog (RO m) Bool) : 0 ≤ probROM p ∧ probROM p ≤ 1 := by
  rw [probROM_eq]
  exact ⟨wp_nonneg _ _ fun _ => ind_nonneg _, wp_le _ _ fun _ => ind_le_one _⟩

namespace Ctx
variable {C : Ctx}

theorem lift_tree_eq {α : Type} {B : Prog C.TreeSig α} (h : B.AtMost C.isTree 0) :
    B.lift C.treeReal = B.lift C.treeIdeal := by
  induction B with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif]; congr 1; funext i; exact ih i (h i)
  | query q k ih =>
    cases q with
    | ro q => simp only [lift_query]; congr 1; funext r; exact ih r (h r)
    | tree mu δ => exact absurd h.1 (by decide)

/-- Without tree queries there is no advantage against A2*. -/
theorem advTree_zero {B : Prog C.TreeSig Bool} (h : B.AtMost C.isTree 0) {η : Rat} (hη : 0 ≤ η) :
    C.advTree η B = 0 := by
  unfold advTree
  rw [lift_tree_eq h]
  have := Rat.mul_nonneg hη (probROM_range (B.lift C.treeIdeal)).1
  grind

/-- If the commitment map is injective, A3 cannot be won. -/
theorem advInj_zero (h : ∀ iv t r r', C.prg r iv t C.P.ncom = C.prg r' iv t C.P.ncom → r = r') (B) :
    C.advInj B = 0 := by
  unfold advInj
  rw [probROM_eq]
  simp only [bind_eq, pure_eq, wp_bind, wp_pure, decide_eq_true_eq]
  have : ∀ (l : List (Nat × C.Com)) iv, ind (l.length ≤ C.P.L ∧ ∃ iy ∈ l, iy.1 < C.P.tau ∧ ∃ r r' : C.Key, r ≠ r' ∧
      C.prg r iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2 ∧ C.prg r' iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2) = 0 :=
    fun l iv => ind_false fun ⟨_, _, _, _, r, r', hne, h1, h2⟩ => hne (h _ _ _ _ (h1.trans h2.symm))
  simp only [this, wp_const]

/-- If `F_x` is injective, guessing a fixed key wins A0 with probability at most `1 / (3 · 2^(λ-2))`. -/
theorem advOW_guess (hl : 2 ≤ C.P.lam) (h : ∀ x k k', C.owf x k = C.owf x k' → k = k') (k0 : C.Key) :
    C.advOW (fun _ => .pure k0) ≤ 1 / (3 * 2 ^ (C.P.lam - 2)) := by
  unfold advOW keyGen
  rw [prob_eq]
  simp only [bind_eq, pure_eq, unif_bind, bind_assoc', pure_bind', expect_unif, expect_bind, expect_bits,
    expect_pure]
  let key (p : Fin 3 × BitVec (C.P.lam - 2)) : C.Key := BitVec.ofNat _ (4 * p.2.toNat + p.1.val)
  have hk : ∀ p, (key p).toNat = 4 * p.2.toNat + p.1.val := fun p => by
    have h1 := p.2.isLt; have h2 := p.1.isLt
    have h3 : 2 ^ C.P.lam = 4 * 2 ^ (C.P.lam - 2) := by
      rw [show C.P.lam = (C.P.lam - 2) + 2 by omega, Nat.pow_add]; simp; omega
    simp only [key, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1 := avg_ind_le_of_unique (p := fun p => key p = k0) fun a b ha hb => by
    have := (hk a).symm.trans ((congrArg BitVec.toNat (ha.trans hb.symm)).trans (hk b))
    have := a.1.isLt; have := b.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  rw [avg_prod] at h1
  refine Rat.le_trans (avg_mono fun t => avg_mono fun hi => avg_le fun x => ind_mono fun hv => ?_)
    (Rat.le_trans h1 ?_)
  · simp only [validKey, Bool.and_eq_true, beq_iff_eq] at hv
    exact (h _ _ _ hv.2).symm
  · simp

end Ctx
end Faest
