import Freshet.Dealing.Proof.Packed
import RangeKeys.Proof.Decode
/-! # The tests: an honest dealer passes (`HonestPasses`), and false rows are caught (`CatchesRows`)

Rows of the lock's field enter the test at degree `f` in their coordinates over `F_q`. A row's points at the parties lie
on a polynomial of degree `f` over the lock's field exactly when each coordinate does over `F_q`, since the parties'
points lie in `F_q` and the coordinates are injective. So a false row gives a false coordinate, and range keys' test
(`RangeKeys.Progress.catches`) catches it with chance at least `1 - (2/q)^reps`. -/
open Finset Polynomial
open scoped BigOperators
namespace Freshet.Dealing
open Common Classical

variable {G : Setting}

/-! ## Rows over the lock's field -/
/-- Values at the parties of `H` that a row fits. -/
def Fits (H : Finset (Party G)) (y : Party G → G.F) : Prop := ∃ p : Row G, ∀ j ∈ H, y j = Locks.evalRow p (G.x j)

/-- The polynomial of a row. -/
noncomputable def rowPoly (p : Row G) : G.F[X] := ∑ τ : Fin (G.f + 1), C (p τ) * X ^ (τ : ℕ)

theorem eval_rowPoly (p : Row G) (y : G.F) : (rowPoly p).eval y = Locks.evalRow p y := by
  unfold rowPoly Locks.evalRow
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp

theorem rowPoly_degree (p : Row G) : (rowPoly p).degree < (G.f + 1 : ℕ) := by
  unfold rowPoly
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun τ _ => ?_
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast τ.isLt

/-- The row of a polynomial of degree at most `f`. -/
noncomputable def ofPoly (P : G.F[X]) : Row G := fun τ => P.coeff τ

theorem evalRow_ofPoly (P : G.F[X]) (hP : P.degree < (G.f + 1 : ℕ)) (y : G.F) :
    Locks.evalRow (ofPoly (G := G) P) y = P.eval y := by
  have hn : P.natDegree < G.f + 1 := by
    by_cases h0 : P = 0
    · subst h0; simp
    · exact (natDegree_lt_iff_degree_lt h0).2 hP
  unfold Locks.evalRow ofPoly
  rw [eval_eq_sum_range' hn, Finset.sum_range]

theorem x_inj (hG : G.Valid) : Function.Injective G.x := by
  intro i j h
  unfold Setting.x at h
  have h2 := (algebraMap Fq G.F).injective h
  obtain ⟨_, hN, _⟩ := hG
  have hq := q_gt
  have hi := i.isLt; have hj := j.isLt
  have := natCast_inj_of_lt (by omega) (by omega) h2
  exact Fin.ext (by omega)

/-- Two rows that agree at `f + 1` parties agree everywhere. -/
theorem evalRow_eq_of_agree (hG : G.Valid) (S : Finset (Party G)) (hS : G.f + 1 ≤ S.card) (p p' : Row G)
    (h : ∀ j ∈ S, Locks.evalRow p (G.x j) = Locks.evalRow p' (G.x j)) (y : G.F) :
    Locks.evalRow p y = Locks.evalRow p' y := by
  have hxs : Set.InjOn G.x S := fun a _ b _ e => x_inj hG e
  have e := Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := S) (v := G.x) hxs
    (lt_of_lt_of_le (rowPoly_degree p) (by exact_mod_cast hS))
    (lt_of_lt_of_le (rowPoly_degree p') (by exact_mod_cast hS))
    (fun j hj => by rw [eval_rowPoly, eval_rowPoly]; exact h j hj)
  rw [← eval_rowPoly, ← eval_rowPoly, e]

/-- At most `f + 1` parties lie on some row, whatever their values. -/
theorem fits_of_card_le (hG : G.Valid) (S : Finset (Party G)) (hS : S.card ≤ G.f + 1) (y : Party G → G.F) :
    Fits S y := by
  have hxs : Set.InjOn G.x S := fun a _ b _ e => x_inj hG e
  refine ⟨ofPoly (Lagrange.interpolate S G.x y), fun j hj => ?_⟩
  rw [evalRow_ofPoly _ (lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hxs) (by exact_mod_cast hS)),
    Lagrange.eval_interpolate_at_node _ hxs hj]

/-- **A false set holds a false set of `f + 2`.** -/
theorem exists_false_sub (hG : G.Valid) (E : Finset (Party G)) (y : Party G → G.F) (hE : ¬ Fits E y) :
    ∃ H0 ⊆ E, H0.card = G.f + 2 ∧ ¬ Fits H0 y := by
  by_contra hall
  push Not at hall
  apply hE
  by_cases hc : E.card ≤ G.f + 1
  · exact fits_of_card_le hG E hc y
  · obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq (s := E) (n := G.f + 1) (by omega)
    obtain ⟨p, hp⟩ := fits_of_card_le hG S hScard.le y
    refine ⟨p, fun j hj => ?_⟩
    by_cases hjS : j ∈ S
    · exact hp j hjS
    · have hcard : (insert j S).card = G.f + 2 := by rw [Finset.card_insert_of_notMem hjS, hScard]
      obtain ⟨p', hp'⟩ := hall (insert j S) (Finset.insert_subset hj hSE) hcard
      have hagree : ∀ i ∈ S, Locks.evalRow p' (G.x i) = Locks.evalRow p (G.x i) := fun i hi => by
        rw [← hp' i (Finset.mem_insert_of_mem hi), hp i hi]
      rw [hp' j (Finset.mem_insert_self _ _)]
      exact evalRow_eq_of_agree hG S hScard.ge p' p hagree _

/-! ## Polynomials over `F_q` in the form of `poly` -/
/-- The polynomial over `F_q` of `poly v coef`, in the variable `l + 1`. -/
noncomputable def polyFq (v : Fq) (coef : Fin G.f → Fq) : Fq[X] := C v + ∑ k : Fin G.f, C (coef k) * X ^ ((k : ℕ) + 1)

theorem eval_polyFq (v : Fq) (coef : Fin G.f → Fq) (l : Party G) :
    (polyFq v coef).eval (((l : ℕ) + 1 : ℕ) : Fq) = poly v coef l := by
  unfold polyFq poly
  rw [eval_add, eval_C, eval_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]

theorem polyFq_degree (v : Fq) (coef : Fin G.f → Fq) : (polyFq (G := G) v coef).degree < (G.f + 1 : ℕ) := by
  unfold polyFq
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos _)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    have := k.isLt
    exact_mod_cast (by omega : (k : ℕ) + 1 < G.f + 1)

/-- Two polynomials of degree `f` over `F_q` that agree at `f + 1` parties agree at all parties. -/
theorem poly_eq_of_agree (hG : G.Valid) (S : Finset (Party G)) (hS : G.f + 1 ≤ S.card) (v v' : Fq)
    (coef coef' : Fin G.f → Fq) (h : ∀ l ∈ S, poly v coef l = poly v' coef' l) (l : Party G) :
    poly v coef l = poly v' coef' l := by
  have hinj : Set.InjOn (fun l : Party G => (((l : ℕ) + 1 : ℕ) : Fq)) S := by
    intro a _ b _ e
    obtain ⟨_, hN, _⟩ := hG
    have hq := q_gt
    have ha := a.isLt; have hb := b.isLt
    have := natCast_inj_of_lt (by omega) (by omega) e
    exact Fin.ext (by omega)
  have e := Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := S) hinj
    (lt_of_lt_of_le (polyFq_degree v coef) (by exact_mod_cast hS))
    (lt_of_lt_of_le (polyFq_degree v' coef') (by exact_mod_cast hS))
    (fun j hj => by rw [eval_polyFq, eval_polyFq]; exact h j hj)
  rw [← eval_polyFq, ← eval_polyFq, e]

/-- A coordinate of a row's value at a party is a polynomial of degree `f` over `F_q`. -/
theorem coords_evalRow (p : Row G) (j : Party G) (c : Fin 9) :
    G.coords (Locks.evalRow p (G.x j)) c = poly (G.coords (p 0) c) (fun k => G.coords (p k.succ) c) j := by
  unfold Locks.evalRow Setting.x poly
  have e : ∀ τ : Fin (G.f + 1), p τ * (algebraMap Fq G.F (((j : ℕ) + 1 : ℕ) : Fq)) ^ (τ : ℕ) =
      ((((j : ℕ) + 1 : ℕ) : Fq) ^ (τ : ℕ)) • p τ := by
    intro τ; rw [← map_pow, Algebra.smul_def, mul_comm]
  simp only [e, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp [mul_comm]

/-! ## An honest dealer passes (`HonestPasses`) -/
/-- Values at all parties given by one polynomial of degree `f` over `F_q`. -/
def IsPolyF (y : Party G → Fq) : Prop := ∃ (v : Fq) (coef : Fin G.f → Fq), ∀ j, y j = poly v coef j
/-- Values at all parties given by one packed polynomial. -/
def IsPacked (y : Party G → Fq) : Prop := ∃ m : (Fin G.ν → Fq) × (Fin G.f → Fq), ∀ j, y j = packedAt m j

theorem IsPolyF.add {y y' : Party G → Fq} (h : IsPolyF y) (h' : IsPolyF y') : IsPolyF fun j => y j + y' j := by
  obtain ⟨v, c, hc⟩ := h; obtain ⟨v', c', hc'⟩ := h'
  refine ⟨v + v', c + c', fun j => ?_⟩
  dsimp only; rw [hc, hc']; unfold poly
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; ring
theorem IsPolyF.mul {y : Party G → Fq} (a : Fq) (h : IsPolyF y) : IsPolyF fun j => a * y j := by
  obtain ⟨v, c, hc⟩ := h
  refine ⟨a * v, fun k => a * c k, fun j => ?_⟩
  dsimp only; rw [hc]; unfold poly
  simp only [smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
theorem IsPolyF.zero : IsPolyF (fun _ : Party G => (0 : Fq)) := ⟨0, 0, fun j => by unfold poly; simp⟩
theorem IsPolyF.sum {ι : Type} (s : Finset ι) (y : ι → Party G → Fq) (h : ∀ i ∈ s, IsPolyF (y i)) :
    IsPolyF fun j => ∑ i ∈ s, y i j := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyF.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsPacked.add {y y' : Party G → Fq} (h : IsPacked y) (h' : IsPacked y') : IsPacked fun j => y j + y' j := by
  obtain ⟨m, hm⟩ := h; obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', fun j => ?_⟩
  dsimp only; rw [hm, hm']; unfold packedAt
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
theorem IsPacked.mul {y : Party G → Fq} (a : Fq) (h : IsPacked y) : IsPacked fun j => a * y j := by
  obtain ⟨m, hm⟩ := h
  refine ⟨(fun u => a * m.1 u, fun k => a * m.2 k), fun j => ?_⟩
  dsimp only; rw [hm]; unfold packedAt
  simp only [mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring
theorem IsPacked.zero : IsPacked (fun _ : Party G => (0 : Fq)) := ⟨(0, 0), fun j => by unfold packedAt; simp⟩
theorem IsPacked.sum {ι : Type} (s : Finset ι) (y : ι → Party G → Fq) (h : ∀ i ∈ s, IsPacked (y i)) :
    IsPacked fun j => ∑ i ∈ s, y i j := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPacked.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem poly_apply (v : Op) (coef : Fin G.f → Op) (j : Party G) (k : Fin 17) :
    poly v coef j k = poly (v k) (fun i => coef i k) j := by
  unfold poly; simp [Finset.sum_apply]

theorem honestPasses : HonestPasses := by
  intro G hG w c h hh l
  obtain ⟨ls, hh⟩ := hh
  refine ⟨⟨fun r => ?_, fun r => ?_⟩, rfl⟩
  · -- the test at degree f
    have hu : ∀ x k, IsPolyF (G := G) fun j => (h j).degF x k := by
      intro x k
      rcases x with (⟨a, b⟩ | ⟨⟩) | ⟨v, kk⟩
      · cases b
        · refine ⟨(c.seed a).1 k, fun i => (c.seed a).2 i k, fun j => ?_⟩
          dsimp only; rw [hh j]; exact poly_apply _ _ _ _
        · by_cases ha : a.val < G.ks
          · refine ⟨(ls a).2 k, fun i => c.opCoef a i k, fun j => ?_⟩
            dsimp only; rw [hh j]; simp only [Holding.degF, if_pos ha]; exact poly_apply _ _ _ _
          · refine ⟨0, 0, fun j => ?_⟩
            dsimp only; rw [hh j]; simp only [Holding.degF, if_neg ha]; unfold poly; simp
      · refine ⟨c.master.1 k, fun i => c.master.2 i k, fun j => ?_⟩
        dsimp only; rw [hh j]; exact poly_apply _ _ _ _
      · by_cases hk : k.val < 9
        · refine ⟨G.coords (c.rows v kk 0) ⟨k.val, hk⟩, fun i => G.coords (c.rows v kk i.succ) ⟨k.val, hk⟩, fun j => ?_⟩
          dsimp only; rw [hh j]; simp only [Holding.degF, dif_pos hk]
          exact coords_evalRow _ _ _
        · refine ⟨0, 0, fun j => ?_⟩
          dsimp only; rw [hh j]; simp only [Holding.degF, dif_neg hk]; unfold poly; simp
    have hl : ∀ x k, IsPolyF (G := G) fun j => (h j).low x k := by
      intro x k
      unfold Holding.low
      cases G.lay x k with
      | none => exact IsPolyF.zero
      | some z => exact hu z.1 z.2
    have : IsPolyF (G := G) fun j => RangeKeys.Progress.score (w.f r) (poly (c.maskF r).1 (c.maskF r).2 j) (h j).low := by
      unfold RangeKeys.Progress.score
      exact IsPolyF.add ⟨_, _, fun _ => rfl⟩ (IsPolyF.sum _ _ fun x _ => IsPolyF.mul _
        (IsPolyF.sum _ _ fun k _ => IsPolyF.mul _ (hl x k)))
    obtain ⟨v, coef, hv⟩ := this
    exact ⟨v, coef, fun j => hv j⟩
  · -- the packed test at degree e
    have hp : ∀ a idx, IsPacked (G := G) fun j => (h j).packed a idx := by
      intro a idx
      refine ⟨(fun u => Views.slotVal (St := G.views) (modq (ls a).1.1) idx.divNat u idx.modNat,
        fun k => c.extra a k idx), fun j => ?_⟩
      dsimp only; rw [hh j]; rfl
    have : IsPacked (G := G) fun j => RangeKeys.Progress.score (w.e r) (packedAt (c.maskE r) j)
        (fun a idx => (h j).packed a idx) := by
      unfold RangeKeys.Progress.score
      exact IsPacked.add ⟨c.maskE r, fun _ => rfl⟩ (IsPacked.sum _ _ fun a _ => IsPacked.mul _
        (IsPacked.sum _ _ fun idx _ => IsPacked.mul _ (hp a idx)))
    obtain ⟨m, hm⟩ := this
    exact ⟨m, fun j => hm j⟩

/-! ## False rows are caught (`CatchesRows`) -/
/-- If each coordinate of a row's points at `H` lies on a polynomial of degree `f` over `F_q`, the points lie on a row. -/
theorem fits_of_coords (hG : G.Valid) (H : Finset (Party G)) (y : Party G → G.F)
    (hc : ∀ c : Fin 9, ∃ v coef, ∀ l ∈ H, G.coords (y l) c = poly v coef l) : Fits H y := by
  by_cases hcard : H.card ≤ G.f + 1
  · exact fits_of_card_le hG H hcard y
  · obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq (s := H) (n := G.f + 1) (by omega)
    obtain ⟨p, hp⟩ := fits_of_card_le hG S hScard.le y
    refine ⟨p, fun j hj => ?_⟩
    have hinj : Function.Injective G.coords := hG.2.2.2.2.2.2.2.2.1
    apply hinj
    funext c
    obtain ⟨v, coef, hv⟩ := hc c
    rw [hv j hj, coords_evalRow]
    refine poly_eq_of_agree hG S hScard.ge _ _ _ _ (fun l hl => ?_) j
    rw [← hv l (hSH hl), ← coords_evalRow, ← hp l hl]

theorem catchesRows : CatchesRows := by
  intro G hG H h m hex
  obtain ⟨v0, k0, hfalse⟩ := hex
  have hcoord : ∃ a k, ¬ RangeKeys.Progress.OnPoly (G := G.toSetting) H fun l => (h l).low a k := by
    by_contra hall
    push Not at hall
    apply hfalse
    refine fits_of_coords hG H _ fun c => ?_
    obtain ⟨a, p, hap⟩ := hG.2.2.2.2.2.2.2.2.2.2 v0 k0 c
    obtain ⟨v, coef, hv⟩ := hall a p
    refine ⟨v, coef, fun l hl => ?_⟩
    have := hv l hl
    simp only [Holding.low, hap, Option.map_some, Option.getD_some, Holding.degF, Fin.val_castLE, dif_pos c.isLt] at this
    exact this
  have key := (RangeKeys.Progress.catches _ (Fin 128) G.reps).1 G.toSetting H m (fun l => (h l).low) hcoord
  convert key using 2
  · congr!
  · ext w
    simp only [Set.mem_ofPred_eq, RangeKeys.Progress.OnPoly, RangeKeys.Progress.poly, poly]

end Freshet.Dealing
