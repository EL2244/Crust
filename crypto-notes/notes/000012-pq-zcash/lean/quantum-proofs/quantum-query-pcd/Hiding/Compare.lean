import Hiding.Game
import Hiding.Draws
/-! Comparing two worlds. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' Z : Type} [Fintype M] [Fintype M'] [Fintype Z]
variable {a : ι} {R Pf : Type} [Fintype R] [Fintype Pf]
lemma nn_branch (rq : M → R) (p : R → Pf) (u : Ix C cl Y M → ℂ) : ∑ r, nn (branch rq r (p r) u) = nn u := by
  rw [← cut_fibres (fun x => rq x.2.2) u]
  refine sum_congr rfl fun r _ => ?_
  simp only [nn, branch, cut, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun D _ => sum_congr rfl fun m _ => ?_
  rw [sum_eq_single (p r) (fun q _ n => by simp [n]) (by simp)]
  by_cases rq m = r <;> simp [*]
lemma nn_branch' (rq : M → R) (r) (p p' : Pf) (u : Ix C cl Y M → ℂ) : nn (branch rq r p u) = nn (branch rq r p' u) := by
  simp only [nn, branch, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun D _ => sum_congr rfl fun m _ => ?_
  rw [sum_eq_single p (fun q _ n => by simp [n]) (by simp), sum_eq_single p' (fun q _ n => by simp [n]) (by simp)]
  simp
lemma branch_sub (rq : M → R) (r) (p : Pf) (u v : Ix C cl Y M → ℂ) : branch rq r p (u - v) = branch rq r p u - branch rq r p v :=
  funext fun _ => mul_sub ..
lemma Sm.branch {j} {u : Ix C cl Y M → ℂ} (h : Sm π a j u) (rq : M → R) (r) (p : Pf) : Sm π a j (branch rq r p u) :=
  h.mem Prod.fst fun m => if m.2 = p ∧ rq m.1 = r then 1 else 0
def mm (e : M' → M) (α : M' → ℂ) (u : Ix C cl Y M → ℂ) : Ix C cl Y M' → ℂ := fun x => α x.2.2 * u (x.1, x.2.1, e x.2.2)
/-- op acts on the oracle alone, so it is linear, and relabelling the proof changes no norm -/
structure World.Good (W : World C cl Y R Pf) : Prop where
  sub : ∀ {M : Type} [Fintype M] r g (u v : Ix C cl Y M → ℂ), W.op r g (u - v) = W.op r g u - W.op r g v
  mem : ∀ {M M' : Type} [Fintype M] [Fintype M'] r g (e : M' → M) (α : M' → ℂ) (u : Ix C cl Y M → ℂ), W.op r g (mm e α u) = mm e α (W.op r g u)
  iso : ∀ {M : Type} [Fintype M] r (u : Ix C cl Y M → ℂ), ∑ g, nn (W.op r g u) = nn u
lemma World.Good.br {W : World C cl Y R Pf} (h : W.Good) (rq : M → R) (r g r') (p : Pf) (u : Ix C cl Y M → ℂ) :
    W.op r g (branch rq r' p u) = branch rq r' p (W.op r g u) := h.mem r g Prod.fst (fun m => if m.2 = p ∧ rq m.1 = r' then 1 else 0) u
lemma World.Good.smul {W : World C cl Y R Pf} (h : W.Good) (r g) (α : ℂ) (u : Ix C cl Y M → ℂ) : W.op r g (α • u) = α • W.op r g u :=
  h.mem r g id (fun _ => α) u
lemma cut_rq (rq : M → R) (r) (p : Pf) (u : Ix C cl Y M → ℂ) : nn (branch rq r p u) = nn (cut (fun x => rq x.2.2 = r) u) := by
  simp only [nn, branch, cut, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun D _ => sum_congr rfl fun m _ => ?_
  rw [sum_eq_single p (fun q _ n => by simp [n]) (by simp)]
  by_cases rq m = r <;> simp [*]
lemma World.Good.ask {W : World C cl Y R Pf} (h : W.Good) [Nonempty Pf] (rq : M → R) (u : Ix C cl Y M → ℂ) :
    ∑ r, ∑ g, nn (W.op r g (branch rq r (W.pf r g) u)) = nn u := by
  obtain ⟨p⟩ : Nonempty Pf := inferInstance
  rw [← nn_branch rq (fun _ => p) u]
  refine sum_congr rfl fun r _ => ?_
  rw [← h.iso r]
  exact sum_congr rfl fun g _ => by rw [h.br, h.br, nn_branch']
namespace Att
variable {W W' : World C cl Y R Pf}
lemma acc0 (b) (P : Att π cl a R Pf M) (u) : 0 ≤ P.acc W b u := by
  induction P with
  | done E => exact nn0 _
  | step O J S J' S' k rd iso wt P ih => exact ih _
  | ask rq P ih => exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ih _
lemma acc_total [Nonempty Pf] (h : W.Good) (P : Att π cl a R Pf M) (u) : P.acc W True u + P.acc W False u = nn u := by
  induction P with
  | done E => simpa [acc] using nn_cut_not (fun x : Ix C cl Y _ => E x.2.2) u
  | step O J S J' S' k rd iso wt P ih => exact (ih _).trans (π.nn_hat iso u)
  | ask rq P ih => simp only [acc, ← sum_add_distrib, ih, h.ask]
lemma acc_le [Nonempty Pf] (h : W.Good) (b) (P : Att π cl a R Pf M) (u) : P.acc W b u ≤ nn u := by
  have := P.acc_total h u
  have := P.acc0 (W := W) True u
  have := P.acc0 (W := W) False u
  by_cases e : b
  · rw [eq_true e]; linarith
  · rw [eq_false e]; linarith
lemma acc_smul (h : W.Good) (b) (P : Att π cl a R Pf M) (α : ℂ) (u) : P.acc W b (α • u) = ‖α‖ ^ 2 * P.acc W b u := by
  induction P with
  | done E => rw [acc, acc, ← nn_smul]; congr 1; funext x; simp [cut]
  | step O J S J' S' k rd iso wt P ih => rw [acc, acc, mulVec_smul, ih]
  | ask rq P ih =>
    have : ∀ r (p : Pf), branch rq r p (α • u) = α • branch rq r p u := fun r p => funext fun x => by simp [branch]
    simp only [acc, this, h.smul, ih, mul_sum]
lemma un_step {M' : Type} [Fintype M'] (O : F → Matrix M' M ℂ) (u : Ix C cl Y M → ℂ) (x) (n : π.un (π.hat O *ᵥ u) x ≠ 0) :
    ∃ m, O x.2.1 x.2.2 m ≠ 0 := by
  by_contra c
  have := congrFun (π.un_dg (fun m' f => ¬ ∃ m, O f m' m ≠ 0) (π.hat O *ᵥ u)) x
  rw [cut, if_pos c, mulVec_mulVec, π.hat_mul, show (fun f => Pic.dg (fun m' f => ¬ ∃ m, O f m' m ≠ 0) f * O f) = fun _ => 0 from
    funext fun f => Matrix.ext fun m' m => by
      simp only [Pic.dg, diagonal_mul, Matrix.zero_apply]
      split_ifs with e
      · simp
      · rw [one_mul]; by_contra z; exact e ⟨m, z⟩] at this
  exact n (this.symm.trans (by simp [Pic.un, Pic.hat, mulVec, dotProduct]))
lemma tested_true (P : Att π cl a R Pf M) (K) : P.Tested (fun _ _ => True) K := by
  induction P with
  | done E => trivial
  | step _ _ _ _ _ _ _ _ _ P ih => exact ih _
  | ask rq P ih => exact ⟨fun _ _ _ => trivial, ih _⟩
/-- a change in the law of what is drawn -/
theorem tv [Nonempty Pf] (h : W.Good) (h' : W'.Good) {ζ : ℝ} (z0 : 0 ≤ ζ) (good : R → F → Prop)
    (k : ∀ {M : Type} [Fintype M] r (u : Ix C cl Y M → ℂ) (Φ : Pf → (Ix C cl Y M → ℂ) → ℝ), (∀ x, π.un u x ≠ 0 → good r x.2.1) → (∀ p v, 0 ≤ Φ p v ∧ Φ p v ≤ nn v) →
      (∀ p (α : ℂ) v, Φ p (α • v) = ‖α‖ ^ 2 * Φ p v) → ∑ g, Φ (W.pf r g) (W.op r g u) ≤ ∑ g, Φ (W'.pf r g) (W'.op r g u) + ζ * nn u)
    (b) (P : Att π cl a R Pf M) (u) {K} (tst : P.Tested good K) (hK : ∀ x, π.un u x ≠ 0 → K x.2.2 x.2.1) : P.acc W b u ≤ P.acc W' b u + P.asks * ζ * nn u := by
  induction P with
  | done E => simp [acc, asks]
  | step O J S J' S' k rd iso wt P ih => simpa only [acc, asks, π.nn_hat iso] using ih (π.hat O *ᵥ u) tst (un_step O u)
  | ask rq P ih =>
    simp only [acc, asks]
    refine (sum_le_sum fun r _ => sum_le_sum fun g _ => ih _ tst.2 fun _ _ => trivial).trans ?_
    simp only [sum_add_distrib, ← mul_sum, h.ask]
    have := sum_le_sum fun r (_ : r ∈ univ) => k r (mm id (fun m => if rq m = r then 1 else 0) u) (fun p v => P.acc W' b (branch rq r p v))
      (fun x n => by
        by_cases e : rq x.2.2 = r
        · exact e ▸ tst.1 _ _ (hK x (by simpa [Pic.un, mm, e] using n))
        · exact absurd (by simp [Pic.un, mm, e]) n)
      (fun p v => ⟨acc0 .., (acc_le h' ..).trans ((cut_rq ..).trans_le (cut_le _ _))⟩)
      fun p α v => by rw [← acc_smul h']; congr 1; funext x; simp [branch]
    have e : ∀ r (p : Pf) (v : Ix C cl Y _ → ℂ), branch rq r p (mm id (fun m => if rq m = r then 1 else 0) v) = branch rq r p v :=
      fun r p v => funext fun x => by simp only [branch, mm]; by_cases rq x.2.2.1 = r <;> simp [*]
    have e' : ∑ r, nn (mm id (fun m => if rq m = r then 1 else 0) u) = nn u := by
      rw [← cut_fibres (fun x => rq x.2.2) u]; congr 1; funext r; congr 1; funext x; simp [mm, cut]
    simp only [h.mem, h'.mem, e, sum_add_distrib, ← mul_sum, e'] at this
    simp only [h.br, h'.br]
    push_cast; linarith
end Att
def gap (p q p' q' : ℝ) : ℝ := √((√p - √p') ^ 2 + (√q - √q') ^ 2)
lemma gap_le {Γ I : Type} [Fintype Γ] [Fintype I] (x y : Γ → I → ℂ) (E : I → Prop) :
    gap (∑ γ, nn (cut (fun i => E i ↔ True) (x γ))) (∑ γ, nn (cut (fun i => E i ↔ False) (x γ)))
      (∑ γ, nn (cut (fun i => E i ↔ True) (y γ))) (∑ γ, nn (cut (fun i => E i ↔ False) (y γ))) ≤ nf fun γ => x γ - y γ := by
  have k : ∀ E : I → Prop, (√(∑ γ, nn (cut E (x γ))) - √(∑ γ, nn (cut E (y γ)))) ^ 2 ≤ ∑ γ, nn (cut E (x γ - y γ)) := fun E => by
    have a := nf_add (fun γ => cut E (y γ)) fun γ => cut E (x γ - y γ)
    have b := nf_sub (fun γ => cut E (x γ)) fun γ => cut E (x γ - y γ)
    simp only [cut_sub, add_sub_cancel, sub_sub_cancel] at a b
    simp only [cut_sub]
    rw [← nf_sq fun γ => cut E (x γ) - cut E (y γ)]
    exact sq_le_sq' (by unfold nf at *; linarith) (by unfold nf at *; linarith)
  refine Real.sqrt_le_sqrt ((add_le_add (k _) (k _)).trans_eq ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun γ _ => by simpa using nn_cut_not E (x γ - y γ)
lemma gap_abs {p q p' q' : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (p0' : 0 ≤ p') (q0' : 0 ≤ q') (e : p + q = 1) (e' : p' + q' = 1) :
    |p - p'| ≤ gap p q p' q' := by
  have a := Real.sq_sqrt p0; have b := Real.sq_sqrt q0; have c := Real.sq_sqrt p0'; have d := Real.sq_sqrt q0'
  refine Real.abs_le_sqrt ?_
  generalize √p = x, √q = y, √p' = z, √q' = w at *
  subst a b c d
  have h1 : x ^ 2 - z ^ 2 = (x * w - y * z) * (x * w + y * z) := by linear_combination (-x ^ 2) * e' + z ^ 2 * e
  have h2 : (x * w + y * z) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x * z - y * w)]
  have h3 : (x * w - y * z) ^ 2 ≤ (x - z) ^ 2 + (y - w) ^ 2 := by nlinarith [sq_nonneg (x * z + y * w - 1)]
  rw [h1, mul_pow]
  nlinarith [sq_nonneg (x * w - y * z)]
/-- A relation between families of branches that steps and requests keep, at a cost, bounds the gap. -/
theorem simulate {W W' : World C cl Y R Pf} {n N w : ℕ} {c d : ℝ}
    (Rel : (M : Type) → [Fintype M] → (Γ : Type) → [Fintype Γ] → (Γ' : Type) → [Fintype Γ'] → ℕ → ℕ → ℝ →
      (Γ → Ix C cl Y M → ℂ) → (Γ' → Ix C cl Y M → ℂ) → Prop)
    (fin : ∀ {M Γ Γ' : Type} [Fintype M] [Fintype Γ] [Fintype Γ'] {j i δ x y}, Rel M Γ Γ' j i δ x y → ∀ E : M → Prop,
      gap (∑ γ, nn (cut (fun i => E i.2.2 ↔ True) (x γ))) (∑ γ, nn (cut (fun i => E i.2.2 ↔ False) (x γ)))
        (∑ γ, nn (cut (fun i => E i.2.2 ↔ True) (y γ))) (∑ γ, nn (cut (fun i => E i.2.2 ↔ False) (y γ))) ≤ δ)
    (step : ∀ {M M' Γ Γ' : Type} [Fintype M] [Fintype M'] [Fintype Γ] [Fintype Γ'] {j i δ x y} {O : F → Matrix M' M ℂ} {J S J' S' k},
      Rel M Γ Γ' j i δ x y → π.Reads O J S J' S' → (∀ f, (O f)ᴴ * O f = 1) → (∀ m, π.weight cl {a} (J m) (S m) ≤ k) → j + k ≤ n → i ≤ N →
      Rel M' Γ Γ' (j + k) i (δ + c * √k) (fun γ => π.hat O *ᵥ x γ) fun γ => π.hat O *ᵥ y γ)
    (ask : ∀ {M Γ Γ' : Type} [Fintype M] [Fintype Γ] [Fintype Γ'] {j i δ x y} (rq : M → R), Rel M Γ Γ' j i δ x y → j + w ≤ n → i + 1 ≤ N →
      Rel (M × Pf) (Γ × R × W.G) (Γ' × R × W'.G) (j + w) (i + 1) (δ + d)
        (fun γ => W.op γ.2.1 γ.2.2 (branch rq γ.2.1 (W.pf γ.2.1 γ.2.2) (x γ.1)))
        fun γ => W'.op γ.2.1 γ.2.2 (branch rq γ.2.1 (W'.pf γ.2.1 γ.2.2) (y γ.1)))
    (P : Att π cl a R Pf M) : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {j i δ x y}, Rel M Γ Γ' j i δ x y →
      j + P.wsum + P.asks * w ≤ n → i + P.asks ≤ N →
      gap (∑ γ, P.acc W True (x γ)) (∑ γ, P.acc W False (x γ)) (∑ γ, P.acc W' True (y γ)) (∑ γ, P.acc W' False (y γ)) ≤
        δ + c * P.tsum + P.asks * d := by
  induction P with
  | done E => intro _ _ _ _ j i δ x y h _ _; simpa [Att.tsum, Att.asks, Att.acc] using fin h E
  | step O J S J' S' k rd iso wt P ih =>
    intro _ _ _ _ j i δ x y h l l'
    simp only [Att.wsum, Att.asks] at l l'
    exact (ih (step h rd iso wt (by omega) (by omega)) (by omega) l').trans_eq (by simp only [Att.tsum, Att.asks]; ring)
  | ask rq P ih =>
    intro _ _ _ _ j i δ x y h l l'
    simp only [Att.wsum, Att.asks, add_mul] at l l'
    have := ih (ask rq h (by omega) (by omega)) (by omega) (by omega)
    simp only [Fintype.sum_prod_type] at this
    exact this.trans_eq (by simp only [Att.tsum, Att.asks]; push_cast; ring)
end QueryPcd
