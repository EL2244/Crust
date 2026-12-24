import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
import Sylvanite.Proof.Math.Protocol.Omu.Queries
import Sylvanite.Proof.Math.Oracle.Tweak
/-! From a real key to a random function: the MLWE and PRF steps of one-more unforgeability. -/
open Matrix ENNReal
namespace Sylvanite.Suite
open Privacy Params
variable {S : Suite}

theorem ex_keyCoins (f : S.P.KeyCoins → ℝ≥0∞) :
    Ex S.keyCoins f = Ex (iidMat S.η _ _) fun Sm => Ex (iidMat S.η _ _) fun E =>
      Ex (iidMat S.η _ _) fun Pr => Ex (iidMat S.η _ _) fun Pu => Ex (iidMat S.η _ _) fun Pv =>
      Ex (piPMF fun _ => S.Dk) fun k => f ⟨Sm, E, Pr, Pu, Pv, k⟩ := by
  change Ex (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ =>
    PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) f = _
  simp only [ex_bind, ex_pure]; rfl

/-- The term `t⁻¹ [k~₀ I | k~₁ I]` of `V`. -/
noncomputable def keyTerm (k : S.P.Blk → S.P.F) : Matrix (Fin S.P.m) S.P.Col S.P.Rq :=
  S.P.tinv • (⟨0, 0, 0, fun b => S.P.short (k b)⟩ : S.P.PkWit).diag.map S.P.red

theorem wit_term (c : S.P.KeyCoins) :
    S.P.tinv • c.wit.diag.map S.P.red = keyTerm (S := S) c.k := rfl

variable (C : S.Setup)

/-- The game with a real key. -/
noncomputable def Setup.real : PMF Bool :=
  (PMF.uniformOfFintype S.P.MatA).bind fun A => S.keyCoins.bind fun c => C.playKey c.k A (c.pub A)

/-- The game with a uniform public key and a random function for the symbols. -/
noncomputable def Setup.ideal : PMF Bool :=
  (PMF.uniformOfFintype (S.SymQ → S.P.Mu)).bind fun G => C.playUniform.eval fun q => (G q : S.P.F)

theorem Setup.real_le_redB [Nonempty (Fin S.P.m)] :
    C.real true ≤ (Ex (PMF.uniformOfFintype _) fun A => Ex (PMF.uniformOfFintype _) fun B =>
        C.redB A B true) + S.P.m * mlweAdv S.P S.η _ (oneColumn S.P S.η C.redB) := by
  have h := mlwe_columns S.P S.η C.redB
  rw [Fintype.card_fin] at h
  refine le_of_eq_of_le ?_ h
  simp only [Setup.real, Setup.redB, bind_apply_ex, ex_keyCoins]
  congr 1; funext A; congr 1; funext Sm; congr 1; funext E
  exact ((ex_const _ _).trans (ex_const _ _)).symm

/-- Stacks the transposes of two matrices into one matrix, with inverse splitting a stacked matrix into the transposes
of its two parts. -/
def stackEquiv (a b c α : Type) : Matrix c a α × Matrix c b α ≃ Matrix (a ⊕ b) c α where
  toFun x := Matrix.fromRows x.1ᵀ x.2ᵀ
  invFun M := (M.toRows₁ᵀ, M.toRows₂ᵀ)
  left_inv x := by simp
  right_inv M := by simp

/-- Stacks two matrices, shifting the lower one. -/
def rowsEquiv (a b c α : Type) [AddCommGroup α] (D : Matrix b c α) :
    Matrix a c α × Matrix b c α ≃ Matrix (a ⊕ b) c α where
  toFun x := Matrix.fromRows x.1 (x.2 - D)
  invFun M := (M.toRows₁, M.toRows₂ + D)
  left_inv x := by simp
  right_inv M := by simp

theorem Setup.redUV_eq (M Y) : C.redUV M Y true = Ex (piPMF fun _ => S.Dk) fun k =>
    C.playKey k M.toRows₁ᵀ ⟨M.toRows₂ᵀ, Y.toRows₁, Y.toRows₂ + keyTerm k⟩ true := by
  simp only [Setup.redUV, bind_apply_ex, ex_keyCoins, wit_term, ex_const]

theorem Setup.redB_le_redUV [Nonempty (Fin S.P.m)] :
    (Ex (PMF.uniformOfFintype _) fun A => Ex (PMF.uniformOfFintype _) fun B => C.redB A B true)
      ≤ (Ex (piPMF fun _ => S.Dk) fun k =>
          C.playUniform.eval (fun q => S.P.chi (S.P.tagKey k q.1 + q.2)) true)
        + ((S.P.e + 1) * S.P.m : ℕ) * mlweAdv S.P S.η _ (oneColumn S.P S.η C.redUV) := by
  have h := mlwe_columns S.P S.η C.redUV
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · rw [ex_unif_equiv (stackEquiv _ _ _ _), ex_unif_prod]
    congr 1; funext A; congr 1; funext B
    simp only [Setup.redB, bind_apply_ex, ex_keyCoins, Setup.redUV_eq, wit_term, ex_const]
    congr 1; funext Pr
    rw [← ex_iid_rows]
    rfl
  · congr 1
    simp only [Setup.redUV_eq]
    rw [ex_unif_equiv (stackEquiv _ _ _ _), ex_unif_prod]
    simp only [Setup.playUniform, Comp.coin_bind, Comp.eval_sample, bind_apply_ex]
    rw [ex_swap (piPMF _)]
    congr 1; funext A
    rw [ex_swap (piPMF _)]
    congr 1; funext B
    rw [ex_swap]
    congr 1; funext k
    rw [ex_unif_equiv (rowsEquiv _ _ _ _ (keyTerm k)), ex_unif_prod]
    congr 1; funext U; congr 1; funext V
    simp [rowsEquiv, stackEquiv, Setup.playKey]

theorem tagKey_cons (k₀ : S.P.F) (k₁ h : Fin S.P.e → S.P.F) (a : S.P.F) :
    S.P.tagKey (Fin.cons k₀ k₁) h + a = k₀ + (a + h ⬝ᵥ k₁) := by
  simp [tagKey, mult, dotProduct, Fin.sum_univ_succ]; ring

theorem ex_pi_dom {ι α : Type} [Fintype ι] {p q : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * q a)
    (f : (ι → α) → ℝ≥0∞) :
    Ex (piPMF fun _ => p) f ≤ c ^ Fintype.card ι * Ex (piPMF fun _ => q) f := by
  simp only [Ex, ← ENNReal.tsum_mul_left, ← mul_assoc, piPMF_apply]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul' ?_ le_rfl
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun i _ => h _

theorem key_le_prf_aux (c : S.Sym Bool) (B : Comp S.P.F (fun _ => S.P.F) Bool)
    (ev : ∀ H : S.P.F → S.P.F, B.eval H true
      = Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
        c.eval (fun q => H (q.2 + q.1 ⬝ᵥ k₁)) true)
    {Ck : ℝ≥0∞}
    (hk : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a) :
    (Ex (piPMF fun _ => S.Dk) fun k => c.eval (fun q => S.P.chi (S.P.tagKey k q.1 + q.2)) true)
      ≤ Ck ^ (S.P.e + 1) * ((Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
          Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
            c.eval (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true)
        + prfAdv S.P B) := by
  have h1 := ex_pi_dom (ι := S.P.Blk) hk fun k =>
    c.eval (fun q => S.P.chi (S.P.tagKey k q.1 + q.2)) true
  rw [piPMF_uniform, Fintype.card_fin] at h1
  have h2 := le_add_adv
    ((PMF.uniformOfFintype S.P.F).bind fun k => B.eval fun a => S.P.chi (k + a))
    ((PMF.uniformOfFintype (S.P.F → S.P.Mu)).bind fun f => B.eval fun a => (f a : S.P.F))
  simp only [bind_apply_ex, ev] at h2
  rw [ex_swap (PMF.uniformOfFintype (S.P.F → S.P.Mu))] at h2
  rw [ex_unif_equiv (Fin.consEquiv fun _ : S.P.Blk => S.P.F), ex_unif_prod] at h1
  simp only [← tagKey_cons] at h2
  exact h1.trans (mul_le_mul' le_rfl h2)

theorem Setup.key_le_prf {Ck : ℝ≥0∞}
    (hk : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a) :
    (Ex (piPMF fun _ => S.Dk) fun k =>
        C.playUniform.eval (fun q => S.P.chi (S.P.tagKey k q.1 + q.2)) true)
      ≤ Ck ^ (S.P.e + 1) * ((Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
          Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
            C.playUniform.eval (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true)
        + prfAdv S.P C.redPrf) := by
  refine key_le_prf_aux _ _ (fun H => ?_) hk
  unfold Setup.redPrf
  generalize C.playUniform = c
  rw [Comp.coin_bind, Comp.eval_sample, bind_apply_ex]
  congr 1; funext k₁
  rw [Comp.eval_subst_of (fun q : S.SymQ => H (q.2 + q.1 ⬝ᵥ k₁)) H _ fun _ => rfl]

theorem Setup.tweak_le {T : ℕ} (hT : C.playUniform.QBound T) :
    (Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
        Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
          C.playUniform.eval (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true)
      ≤ C.ideal true + T ^ 2 / (2 * S.P.p) := by
  let c : Comp S.SymQ (fun _ => S.P.Mu) Bool :=
    C.playUniform.subst fun q => Subtype.val <$> Comp.ask q
  have hc : c.QBound T := Comp.Cost.subst (fun q => (Comp.Cost.ask q).map _) hT
  have ev : ∀ G : S.SymQ → S.P.Mu, c.eval G = C.playUniform.eval fun q => (G q : S.P.F) :=
    fun G => Comp.eval_subst_of (fun q => (G q : S.P.F)) G _ (fun _ => rfl) _
  have h := (Tweak.tweak_sq hc (· = true)).1
  simp only [pr_true_eq, ev, ZMod.card] at h
  exact h

/-- **MLWE and PRF steps.** -/
theorem Setup.real_le_ideal [Nonempty (Fin S.P.m)] {Ck : ℝ≥0∞}
    (hk : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a) {qH qE qV : ℕ}
    (hA : C.A.Bounded qH qE qV) :
    C.real true ≤ S.P.m * mlweAdv S.P S.η _ (oneColumn S.P S.η C.redB)
      + ((S.P.e + 1) * S.P.m : ℕ) * mlweAdv S.P S.η _ (oneColumn S.P S.η C.redUV)
      + Ck ^ (S.P.e + 1) * (prfAdv S.P C.redPrf
        + (S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p) + C.ideal true) := by
  refine C.real_le_redB.trans ?_
  grw [C.redB_le_redUV, C.key_le_prf hk, C.tweak_le (C.playUniform_qbound hA)]
  exact le_of_eq (by ring)

end Sylvanite.Suite
