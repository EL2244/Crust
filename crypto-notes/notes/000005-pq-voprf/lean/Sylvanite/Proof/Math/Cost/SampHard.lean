import Sylvanite.Proof.Math.Cost.SampCols
import Sylvanite.Proof.Math.Protocol.Omu.Hard
/-! The MLWE and PRF steps for reductions that draw their keys from uniform words. -/
open scoped ENNReal
namespace Sylvanite.Cost
open Privacy Matrix Consts PMF
variable {P : Params}

/-- Row-major position of an entry. -/
def pos (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) : Fin r × κ ≃ Fin (r * c) :=
  ((Equiv.refl _).prodCongr ix).trans finProdFinEquiv

theorem pos_val (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) (i k) :
    (pos r ix (i, k)).val = i * c + ix k := by simp [pos]; ring

/-- Values at the positions `E`, regrouped by `F`, are close to uniform. -/
theorem unifS_equiv {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T] {n : ℕ}
    (E : I ≃ Fin n) (F : (I → P.Rq) ≃ T) (f : (ℕ → P.Rq) → T)
    (hf : ∀ u, f u = F fun i => u (E i)) :
    Close (unifErr P n) ((unifS P n).dist.map f) (uniformOfFintype T) := by
  have h := (unifS_close P n (fun i => (E i).val) (Fin.val_injective.comp E.injective)
    fun i => (E i).2).map F
  rw [Sample.uniform_map_equiv, PMF.map_comp] at h
  exact (funext hf : f = _) ▸ h

def matEquiv (ι κ α : Type) : (ι × κ → α) ≃ Matrix ι κ α := (Equiv.curry _ _ _).trans Matrix.of

def twoEquiv {I J α S T : Type} (a : (I → α) ≃ S) (b : (J → α) ≃ T) : (I ⊕ J → α) ≃ S × T :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (a.prodCongr b)

def catPos {I J : Type} {a b : ℕ} (x : I ≃ Fin a) (y : J ≃ Fin b) : I ⊕ J ≃ Fin (a + b) :=
  (x.sumCongr y).trans finSumFinEquiv

variable (play : Play P)

/-- The game on `(A, B)` with `U, V` encrypting a fresh key. -/
noncomputable def gameB (A : P.MatA) (B : Matrix (Fin P.n) (Fin P.m) P.Rq) : PMF Bool :=
  (iidMat (cbdElt P) (Fin P.n) P.Col).bind fun Pr => (iidMat (cbdElt P) (Fin P.n) P.Col).bind fun Pu =>
    (iidMat (cbdElt P) (Fin P.m) P.Col).bind fun Pv => (piPMF fun _ => wideLaw P).bind fun k =>
      play.key k A ⟨B, Aᵀ * Pr.map P.red + Pu.map P.red,
        Bᵀ * Pr.map P.red + Pv.map P.red + keyTerm k⟩

noncomputable def gameUV (M : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq)
    (Y : Matrix (Fin P.n ⊕ Fin P.m) P.Col P.Rq) : PMF Bool :=
  (piPMF fun _ => wideLaw P).bind fun k =>
    play.key k M.toRows₁ᵀ ⟨M.toRows₂ᵀ, Y.toRows₁, Y.toRows₂ + keyTerm k⟩

theorem dist_do {α β} (p : Sampler α) (f : α → Sampler β) :
    (p >>= f).dist = p.dist.bind fun a => (f a).dist := Sampler.dist_bind p f

theorem redB_close (i A b) : Close (unifErr P (P.n * P.m))
    (column P (cbdElt P) (Equiv.refl _) (gameB play) i A b) (redB play i A b) := by
  simp only [column, gameB, redB, colB, dist_do, cbdS_law, wideS_law, PMF.bind_bind,
    Sampler.dist_pure, PMF.pure_bind,
    PMF.bind_comm (uniformOfFintype (Matrix (Fin P.n) (Fin P.m) P.Rq))]
  iterate 6 refine Close.bind_left fun _ _ => ?_
  have h := unifS_equiv (P := P) (pos P.n (Equiv.refl (Fin P.m))) (matEquiv _ _ _)
    (fun u => matAt P.n (Equiv.refl _) u 0) fun u => by
      ext i k; simp [matAt, matEquiv, pos_val]
  refine Eq.mp (congrArg (Close _ _) ((PMF.bind_map _ _ _).trans ?_)) (h.symm.bind_same _)
  rfl

theorem ex_rows (f : Matrix (Fin P.n ⊕ Fin P.m) P.Col P.Rz → PMF Bool) :
    (iidMat (cbdElt P) _ _).bind f = (iidMat (cbdElt P) _ _).bind fun a =>
      (iidMat (cbdElt P) _ _).bind fun b => f (fromRows a b) := by
  ext x
  simp only [bind_apply_ex]
  rw [← ex_iid_rows]
  simp

theorem redUV_close (j M y) : Close (unifErr P (P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)))
    (column P (cbdElt P) (colIx P) (gameUV play) j M y) (redUV play j M y) := by
  simp only [column, gameUV, redUV, colUV, dist_do, cbdS_law, wideS_law, PMF.bind_bind,
    Sampler.dist_pure, PMF.pure_bind, ex_rows,
    PMF.bind_comm (uniformOfFintype (Matrix (Fin P.n ⊕ Fin P.m) P.Col P.Rq))]
  iterate 4 refine Close.bind_left fun _ _ => ?_
  have h := unifS_equiv (P := P) (catPos (pos P.n (colIx P)) (pos P.m (colIx P)))
    ((twoEquiv (matEquiv _ _ _) (matEquiv _ _ _)).trans (Suite.rowsEquiv _ _ _ _ 0))
    (fun u => fromRows (matAt P.n (colIx P) u 0)
      (matAt P.m (colIx P) u (P.n * ((P.e + 1) * P.m)))) fun u => by
      ext (i | i) k <;>
        simp [matAt, matEquiv, pos_val, twoEquiv, catPos, Suite.rowsEquiv, -finProdFinEquiv_apply_val]
  refine Eq.mp (congrArg (Close _ _) ((PMF.bind_map _ _ _).trans ?_)) (h.symm.bind_same _)
  rfl

/-- The game on uniform matrices `A, B, U, V` and the key part `k₁` drawn from `D`, with a random function for
the symbols. -/
noncomputable def Play.ideal (D : PMF (Fin P.e → P.F)) : ℝ≥0∞ :=
  Ex D fun k₁ => Ex (uniformOfFintype _) fun A => Ex (uniformOfFintype _) fun B =>
    Ex (uniformOfFintype _) fun U => Ex (uniformOfFintype _) fun V =>
      Ex (uniformOfFintype (P.F → P.Mu)) fun f =>
        (play k₁ A ⟨B, U, V⟩).eval (fun a => (f a : P.F)) true

abbrev nAll (P : Params) : ℕ :=
  P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)

/-- The game on exactly uniform matrices `A, B, U, V` and the key part `k₁` drawn from `wideLaw`, with `H` for
the symbols. -/
noncomputable def uniPlay (H : P.F → P.F) : ℝ≥0∞ :=
  Ex (piPMF fun _ => wideLaw P) fun k₁ => Ex (uniformOfFintype _) fun A =>
    Ex (uniformOfFintype _) fun B => Ex (uniformOfFintype _) fun U =>
      Ex (uniformOfFintype _) fun V => (play k₁ A ⟨B, U, V⟩).eval H true

theorem redPrf_close (H : P.F → P.F) :
    uniPlay play H ≤ (redPrf play).eval H true + unifErr P (nAll P) ∧
    (redPrf play).eval H true ≤ uniPlay play H + unifErr P (nAll P) := by
  have h := unifS_equiv (P := P) (catPos (catPos (catPos (pos P.n (Equiv.refl (Fin P.n)))
      (pos P.n (Equiv.refl (Fin P.m)))) (pos P.n (colIx P))) (pos P.m (colIx P)))
    (twoEquiv (twoEquiv (twoEquiv (matEquiv _ _ _) (matEquiv _ _ _)) (matEquiv _ _ _))
      (matEquiv _ _ _))
    (fun u => (((matAt P.n (Equiv.refl _) u 0, matAt P.n (Equiv.refl _) u (P.n * P.n)),
      matAt P.n (colIx P) u (P.n * P.n + P.n * P.m)),
      matAt P.m (colIx P) u (P.n * P.n + P.n * P.m + P.n * ((P.e + 1) * P.m)))) fun u => by
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;> ext i k <;>
        simp [matAt, matEquiv, pos_val, twoEquiv, catPos, -finProdFinEquiv_apply_val]
  have e (k₁) := h.ex_le (fun x => (play k₁ x.1.1.1 ⟨x.1.1.2, x.1.2, x.2⟩).eval H true)
    fun _ => PMF.coe_le_one _ _
  have e' (k₁) := h.symm.ex_le (fun x => (play k₁ x.1.1.1 ⟨x.1.1.2, x.1.2, x.2⟩).eval H true)
    fun _ => PMF.coe_le_one _ _
  simp only [ex_unif_prod, ex_map] at e e'
  simp only [redPrf, uniKey, Comp.coin_bind, Comp.eval_sample, dist_do, wideS_law, PMF.bind_bind,
    Sampler.dist_pure, PMF.pure_bind, bind_apply_ex, uniPlay]
  exact ⟨ex_le_add _ fun k _ => e' k, ex_le_add _ fun k _ => e k⟩

theorem wide_le (a : P.F) :
    wideLaw P a ≤ (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) * uniformOfFintype P.F a :=
  ((wideP_dom P).apply a).trans_eq (add_zero _)

/-- The symbols of a uniform `k₀` against a random function. -/
theorem prf_step : (Ex (uniformOfFintype P.F) fun k₀ => uniPlay play fun a => P.chi (k₀ + a))
    ≤ play.ideal (piPMF fun _ => wideLaw P)
      + (prfAdv P (redPrf play) + 2 * unifErr P (nAll P)) := by
  have h := le_add_adv
    ((uniformOfFintype P.F).bind fun k => (redPrf play).eval fun a => P.chi (k + a))
    ((uniformOfFintype (P.F → P.Mu)).bind fun f => (redPrf play).eval fun a => (f a : P.F))
  rw [bind_apply_ex, bind_apply_ex] at h
  have e : play.ideal (piPMF fun _ => wideLaw P) =
      Ex (uniformOfFintype (P.F → P.Mu)) fun f => uniPlay play fun a => (f a : P.F) := by
    simp only [Play.ideal, uniPlay, ex_swap (uniformOfFintype (P.F → P.Mu))]
  rw [e]
  refine (ex_le_add _ fun k _ => (redPrf_close play _).1).trans ?_
  grw [h, ex_le_add _ fun f _ => (redPrf_close play _).2]
  exact le_of_eq (by rw [prfAdv]; ring)

/-- All uniform ring elements that the hybrids draw, twice. -/
noncomputable def hardErr (P : Params) : ℝ≥0∞ :=
  P.m * (2 * unifErr P (P.n * P.m)) + ((P.e + 1) * P.m : ℕ) *
    (2 * unifErr P (P.n * ((P.e + 1) * P.m) + P.m * ((P.e + 1) * P.m)))
    + (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) * (2 * unifErr P (nAll P))

theorem uniPlay_keys : (Ex (wideLaw P) fun k₀ => uniPlay play fun a => P.chi (k₀ + a)) =
    Ex (piPMF fun _ : P.Blk => wideLaw P) fun k => Ex (uniformOfFintype _) fun A =>
    Ex (uniformOfFintype _) fun B => Ex (uniformOfFintype _) fun U =>
    Ex (uniformOfFintype _) fun V => play.key k A ⟨B, U, V⟩ true := by
  rw [piPMF_fin_succ, ex_bind]
  simp only [ex_map, uniPlay, Play.key, Fin.tail_cons, Fin.cons_zero]

/-- **MLWE steps** for programs on words. -/
theorem real_le_keys (S : Suite) (hη : S.η = cbdElt S.P) (hk : S.Dk = wideLaw S.P) (play : Play S.P) :
    ((uniformOfFintype S.P.MatA).bind fun A => S.keyCoins.bind fun c =>
        play.key c.k A (c.pub A)) true
      ≤ ∑ i, mlweAdv S.P (cbdElt S.P) (Fin S.P.n) (redB play i)
        + ∑ j, mlweAdv S.P (cbdElt S.P) (Fin S.P.n ⊕ Fin S.P.m) (redUV play j)
        + (Ex (wideLaw S.P) fun k₀ => uniPlay play fun a => S.P.chi (k₀ + a))
        + (S.P.m * (2 * unifErr S.P (S.P.n * S.P.m)) + ((S.P.e + 1) * S.P.m : ℕ) *
          (2 * unifErr S.P (S.P.n * ((S.P.e + 1) * S.P.m) + S.P.m * ((S.P.e + 1) * S.P.m)))) := by
  have h1 := mlwe_sum S.P _ (Equiv.refl _) (gameB play) (redB play) (redB_close play)
  have h2 := mlwe_sum S.P _ (colIx S.P) (gameUV play) (redUV play) (redUV_close play)
  have e1 : ((uniformOfFintype S.P.MatA).bind fun A => S.keyCoins.bind fun c =>
        play.key c.k A (c.pub A)) true = Ex (uniformOfFintype _) fun A =>
      Ex (iidMat (cbdElt S.P) (Fin S.P.n) (Fin S.P.m)) fun Sm =>
      Ex (iidMat (cbdElt S.P) (Fin S.P.n) (Fin S.P.m)) fun E =>
        gameB play A (A * Sm.map S.P.red + E.map S.P.red) true := by
    simp only [bind_apply_ex, Suite.ex_keyCoins, hη, hk, gameB]; rfl
  have e2 : (Ex (uniformOfFintype _) fun A => Ex (uniformOfFintype _) fun B => gameB play A B true)
      = Ex (uniformOfFintype _) fun M =>
      Ex (iidMat (cbdElt S.P) (Fin S.P.n) S.P.Col) fun Sm =>
      Ex (iidMat (cbdElt S.P) (Fin S.P.n ⊕ Fin S.P.m) S.P.Col) fun E =>
        gameUV play M (M * Sm.map S.P.red + E.map S.P.red) true := by
    rw [ex_unif_equiv (Suite.stackEquiv _ _ _ _), ex_unif_prod]
    congr 1; funext A; congr 1; funext B
    simp only [gameB, gameUV, bind_apply_ex]
    congr 1; funext Pr
    rw [← ex_iid_rows]
    rfl
  have e3 : (Ex (uniformOfFintype _) fun M => Ex (uniformOfFintype _) fun Y => gameUV play M Y true)
      = Ex (wideLaw S.P) fun k₀ => uniPlay play fun a => S.P.chi (k₀ + a) := by
    rw [uniPlay_keys, ex_unif_equiv (Suite.stackEquiv _ _ _ _), ex_unif_prod]
    simp only [gameUV, bind_apply_ex]
    rw [ex_swap (piPMF _)]
    congr 1; funext A
    rw [ex_swap (piPMF _)]
    congr 1; funext B
    rw [ex_swap]
    congr 1; funext k
    rw [ex_unif_equiv (Suite.rowsEquiv _ _ _ _ (keyTerm k)), ex_unif_prod]
    congr 1; funext U; congr 1; funext V
    simp [Suite.rowsEquiv, Suite.stackEquiv]
  rw [e1]
  rw [e2] at h1
  rw [e3] at h2
  grw [h1, h2]
  exact le_of_eq (by ring)

/-- **MLWE and PRF steps** for programs on words. -/
theorem real_le (S : Suite) (hη : S.η = cbdElt S.P) (hk : S.Dk = wideLaw S.P) (play : Play S.P) :
    ((uniformOfFintype S.P.MatA).bind fun A => S.keyCoins.bind fun c =>
        play.key c.k A (c.pub A)) true
      ≤ ∑ i, mlweAdv S.P (cbdElt S.P) (Fin S.P.n) (redB play i)
        + ∑ j, mlweAdv S.P (cbdElt S.P) (Fin S.P.n ⊕ Fin S.P.m) (redUV play j)
        + (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) * prfAdv S.P (redPrf play)
        + (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * play.ideal (uniformOfFintype _)
        + hardErr S.P := by
  set Ck := 1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)
  have h3 : (Ex (wideLaw S.P) fun k₀ => uniPlay play fun a => S.P.chi (k₀ + a)) ≤
      Ck * Ex (uniformOfFintype _) fun k₀ => uniPlay play fun a => S.P.chi (k₀ + a) := by
    simp only [Ex, ← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul' (wide_le a) le_rfl
  have h4 : play.ideal (piPMF fun _ => wideLaw S.P) ≤ Ck ^ S.P.e * play.ideal (uniformOfFintype _) := by
    have := Suite.ex_pi_dom (ι := Fin S.P.e) (wide_le (P := S.P))
    rw [piPMF_uniform, Fintype.card_fin] at this
    exact this _
  grw [real_le_keys S hη hk, h3, prf_step, h4]
  exact le_of_eq (by rw [hardErr]; ring)

theorem unifErr_le {n : ℕ} (hn : n * P.N ≤ 2 ^ 20) (hq : P.q ≤ 2 ^ 50) :
    unifErr P n ≤ 1 / 2 ^ 250 := by
  have a : ((n * P.N : ℕ) : ℝ≥0∞) ≤ 2 ^ 20 := by exact_mod_cast hn
  have b : (P.q : ℝ≥0∞) ≤ 2 ^ 50 := by exact_mod_cast hq
  unfold unifErr
  grw [a, b]
  rw [← mul_div_assoc, ← pow_add, show (2 : ℝ≥0∞) ^ 320 = 2 ^ (20 + 50) * 2 ^ 250 by
    rw [← pow_add], ← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ (20 + 50)) (by simp) (by simp), mul_one]

/-- A closed bound on the error of the samplers. -/
theorem hardErr_le (hn : nAll P * P.N ≤ 2 ^ 20) (hq : P.q ≤ 2 ^ 50) (hm : (P.e + 2) * P.m ≤ 30)
    (hp : P.p ≤ 2 ^ num(64 * wideWords)) : hardErr P ≤ 1 / 2 ^ 244 := by
  have k : (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ≤ 2 := by
    have : (P.p : ℝ≥0∞) ≤ 1 * 2 ^ num(64 * wideWords) :=
      (Nat.cast_le.2 hp).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat, one_mul])
    exact (add_le_add le_rfl (ENNReal.div_le_of_le_mul this)).trans_eq one_add_one_eq_two
  have m : (P.m : ℝ≥0∞) + ((P.e + 1) * P.m : ℕ) ≤ 30 := by
    exact_mod_cast (show P.m + (P.e + 1) * P.m ≤ 30 by nlinarith)
  unfold hardErr
  grw [unifErr_le (n := P.n * P.m) (le_trans (Nat.mul_le_mul_right _ (by unfold nAll; omega)) hn) hq,
    unifErr_le (n := _ + _) (le_trans (Nat.mul_le_mul_right _ (by unfold nAll; omega)) hn) hq,
    unifErr_le hn hq, k, ← add_mul, m, ← add_mul]
  rw [show (250 : ℕ) = 6 + 244 from rfl, pow_add, ← mul_assoc, ← mul_div_assoc,
    ENNReal.div_le_iff (by simp) (ENNReal.mul_ne_top (by simp) (by simp)), mul_comm (2 ^ 6), ← mul_assoc,
    ENNReal.div_mul_cancel (by simp) (by simp)]
  norm_num

end Sylvanite.Cost
