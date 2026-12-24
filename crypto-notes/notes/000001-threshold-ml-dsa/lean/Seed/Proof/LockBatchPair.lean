import Seed.Proof.LockBatchRow
/-! Two runs of a row on the same told values move their worlds alike, so the last world fixes the first. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Seed.Keys Seed.Batch
variable {S U V P C R : Type} {p : Setup Zp S U V P} {k : Timelock.Kem C} {L : p.Layout R} {s : S} [Fintype R]

variable (L) in
/-- The value parts differ by d, and the values in use agree. -/
def RelP (d w w' : BWorld p R s) : Prop := (∀ j r, (w.1 j r).1 = (w'.1 j r).1 + (d.1 j r).1) ∧
  ∀ E : Shifts L s, points E w 0 = points E w' 0
/-- The two states agree but for their worlds and the points kept. -/
def Alike (q q' : RowState p R s) : Prop := q.seen = q'.seen ∧ q.y = q'.y ∧ q.r = q'.r ∧ q.z = q'.z

variable {d w w' : BWorld p R s} {q q' : RowState p R s}
theorem RelP.bump (h : RelP L d w w') (D : Finset (p.Party s)) (E : Shifts L s) (b : Place (L.plan s) → Zp[X])
    (e e' : Fin 8224 → Zp) : RelP L d (bump D E b e w) (bump D E b e' w') := by
  refine ⟨fun j r => ?_, fun E' => ?_⟩
  · simp only [Setup.bump, h.1 j r]; ring
  · have := h.2 E'
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · simp only [points, alpha_bump', eval_add]; rw [show (alpha E' w _).eval 0 = _ from congrFun (congrArg Prod.fst this) u]; rfl
    · simp only [points, alpha_bump', eval_add]; rw [show (alpha E' w _).eval 0 = _ from congrFun (congrArg Prod.snd this) u]; rfl
theorem RelP.clean (h : RelP L d w w') (D : Finset (p.Party s)) (g : p.Party s) :
    RelP L d (clean (L.plan s) D g w) (clean (L.plan s) D g w') :=
  ⟨h.1, fun E => by simpa only [points, alpha_clean] using h.2 E⟩

theorem relZ_points (h : RelZ d w w') (E : Shifts L s) (x : Zp) : points E w x = points E w' x := by
  simp only [points, h.alpha E]
theorem relZ_squared (h : RelZ d w w') (E : Shifts L s) (u : Fin 8224) :
    (squared E w u).eval 0 = (squared E w' u).eval 0 := by
  simp only [squared, zeta, h.alpha E, eval_add, eval_finsetSum, eval_mul, h.zero]
theorem relZ_bump (h : RelZ d w w') (D : Finset (p.Party s)) (E : Shifts L s) (b : Place (L.plan s) → Zp[X])
    (e : Fin 8224 → Zp) : RelZ d (bump D E b e w) (bump D E b e w') := by
  refine ⟨fun j r => ?_, h.2.1, fun j r => ⟨?_, (h.2.2 j r).2⟩⟩
  · simp only [Setup.bump, h.1 j r]
  · simp only [Setup.bump, (h.2.2 j r).1, h.alpha E]; ring

theorem relP_look (ha : Alike q q') (h : RelP L d q.w q'.w) (o : Option (Shifts L s × (Fin 205 → Zp[X])))
    (g : p.Party s) : RelP L d (lookW k o q g) (lookW k o q' g) := by
  obtain ⟨e1, e2, e3, e4⟩ := ha
  rcases o with _ | ⟨E, τ⟩
  · simp only [lookW, ← e1]; exact h.clean _ _
  · simp only [lookW, ← e1, ← e2, ← e3, ← e4]
    split_ifs
    · exact (h.bump _ _ _ _ _).clean _ _
    · exact h.clean _ _
theorem relZ_look (ha : Alike q q') (h : RelZ d q.w q'.w) (o : Option (Shifts L s × (Fin 205 → Zp[X])))
    (g : p.Party s) : RelZ d (lookW k o q g) (lookW k o q' g) := by
  obtain ⟨e1, e2, e3, e4⟩ := ha
  rcases o with _ | ⟨E, τ⟩
  · simp only [lookW, ← e1]; exact h.clean _ _
  · simp only [lookW, ← e1, ← e2, ← e3, ← e4]
    split_ifs
    · exact (relZ_bump h _ _ _ _).clean _ _
    · exact h.clean _ _

theorem relP_plant (ha : Alike q q') (h : RelP L d q.w q'.w) (E : Shifts L s) (t : (Fin 8224 → Zp) × Option Forms) :
    Alike (q.plant k E t) (q'.plant k E t) ∧ RelP L d (q.plant k E t).w (q'.plant k E t).w := by
  have hw : RelP L d (q.plant k E t).w (q'.plant k E t).w := by
    simp only [RowState.plant, ← ha.1, ← h.2 E]
    exact h.bump _ _ _ _ _
  refine ⟨⟨ha.1, rfl, rfl, ?_⟩, hw⟩
  show (forms k t.1 _ (points E (q.plant k E t).w 0)).2.2 - _ = (forms k t.1 _ (points E (q'.plant k E t).w 0)).2.2 - _
  rw [hw.2 E]
theorem relZ_plant (ha : Alike q q') (h : RelZ d q.w q'.w) (E : Shifts L s) (t : (Fin 8224 → Zp) × Option Forms) :
    RelZ d (q.plant k E t).w (q'.plant k E t).w := by
  simp only [RowState.plant, ← ha.1, ← relZ_points h E, ← relZ_squared h E]
  exact relZ_bump h _ _ _ _

theorem lastD_eq (ha : Alike q q') {E : Shifts L s} (h : points E q.w 0 = points E q'.w 0) (τ : Fin 205 → Zp[X])
    (a : Vals) : lastD k τ a E q = lastD k τ a E q' := by
  simp only [lastD, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, h]
theorem relP_last (ha : Alike q q') (h : RelP L d q.w q'.w) (τ : Fin 205 → Zp[X]) (a : Vals) (E : Shifts L s)
    (e : lastW k τ a E q = lastW k τ a E q') (j : p.Party s) (r : R) : (d.1 j r).1 = 0 := by
  have h1 := (h.bump q.seen E (lastD k τ a E q) 0 0).1 j r
  have h2 : ((lastW k τ a E q).1 j r).1 = ((lastW k τ a E q').1 j r).1 := by rw [e]
  simp only [lastW, strike, ← lastD_eq ha (h.2 E), ← ha.1] at h2
  exact left_eq_add.mp (h2.symm.trans h1)
theorem relZ_last (ha : Alike q q') (h : RelZ d q.w q'.w) (τ : Fin 205 → Zp[X]) (a : Vals) (E : Shifts L s)
    (e : lastW k τ a E q = lastW k τ a E q') (j : p.Party s) (r : R) : (d.1 j r).2 = 0 := by
  have h1 := relZ_bump h q.seen E (lastD k τ a E q) 0
  have h2 : ((lastW k τ a E q).1 j r).2 = ((lastW k τ a E q').1 j r).2 := by rw [e]
  simp only [lastW, strike, ← lastD_eq ha (relZ_points h E 0), ← ha.1, h1.zero j r] at h2
  exact left_eq_add.mp ((sub_left_injective h2).symm.trans (h1.2.2 j r).1)

/-- The polynomials that share the tail in the seed's game. -/
def tailPoly {K Y : Type} (ω : p.Draws K Y) (s : S) (D : p.Deal) (v : V) (g : Fin 205) : Zp[X] :=
  if h : g.val < p.t v then ∑ i ∈ D.base, Polynomial.C (∏ l ∈ D.base.erase i, (0 - l) / (i - l)) *
    (if i ∈ D.forged then ∑ c ∈ range (p.f s + 1), Polynomial.C (((D.poly i c).1 v).1.2 ⟨g, h⟩) * X ^ c
    else Polynomial.C ((truePad ω s v i 0).1.2 ⟨g, h⟩) +
      ∑ c : Fin (p.f s), Polynomial.C (((ω.coef s i c).1 v).1.2 ⟨g, h⟩) * X ^ (c.val + 1)) else 0

theorem tailPoly_deg {K Y : Type} (ω : p.Draws K Y) (s : S) (D : p.Deal) (v : V) (g : Fin 205) :
    (tailPoly ω s D v g).natDegree ≤ p.f s := by
  unfold tailPoly
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    split_ifs
    · exact natDegree_sum_le_of_forall_le _ _ fun c hc =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hc))
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun c _ =>
        (natDegree_C_mul_X_pow_le _ _).trans c.isLt))
  · simp

theorem evals_tailPoly {K Y : Type} (ω : p.Draws K Y) (s : S) (D : p.Deal) (v : V) (x : Zp) :
    evals (tailPoly ω s D v) x = tail205 p (through D.base (fun i => ((dealt ω s D i x).1 v).1.2) 0) := by
  funext g
  simp only [evals, tailPoly, tail205]
  split_ifs with h
  · simp only [through, eval_finsetSum, eval_mul, eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· * ·) (by congr!) ?_
    unfold dealt
    split_ifs
    · simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · simp only [honest, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  · simp

theorem column_tail {K Y : Type} (ω : p.Draws K Y) (s : S) (D : p.Deal) (v : V) (x : Zp) :
    tail205 p (column ω s D v 0 x).1.2 = evals (tailPoly ω s D v) x := by
  rw [evals_tailPoly]
  simp only [column, through, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
end Seed.Setup.Bt
