import Aggregate.Flat.Statement.Rounds
import Aggregate.Inner.Proof.Verifier.Dense
open Compressed

/-! # Sum checks on values of the larger field, through a linear map onto the smaller field -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.Link
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open Aggregate.Iop.Fields (K E2 E4 lam p0L p1L)

/-- A point over the smaller field, read in the larger one. -/
def emb (p : ℕ → E2) : ℕ → E4 := fun k => algebraMap E2 E4 (p k)
/-- The map, as a linear map. -/
def lamL (ρ : E2) : E4 →ₗ[E2] E2 := p0L + ρ • p1L
theorem lam_eq (ρ : E2) (e : E4) : lam ρ e = lamL ρ e := rfl
theorem lam_add (ρ : E2) (e e' : E4) : lam ρ (e + e') = lam ρ e + lam ρ e' := (lamL ρ).map_add e e'
theorem lin_mul (L : E4 →ₗ[E2] E2) (z : E2) (e : E4) : L (algebraMap E2 E4 z * e) = z * L e := by
  rw [← Algebra.smul_def, L.map_smul, smul_eq_mul]
theorem lam_mul (ρ z : E2) (e : E4) : lam ρ (algebraMap E2 E4 z * e) = z * lam ρ e := lin_mul (lamL ρ) z e

theorem emb_update (p : ℕ → E2) (k : ℕ) (t : E2) :
    emb (Function.update p k t) = Function.update (emb p) k (algebraMap E2 E4 t) :=
  Function.comp_update (algebraMap E2 E4) p k t
theorem emb_eqv (n : ℕ) (p : ℕ → E2) (j : ℕ) : algebraMap E2 E4 (eqv n p j) = eqv n (emb p) j := by
  unfold eqv
  rw [map_prod]
  exact prod_congr rfl fun b _ => by split_ifs <;> simp [emb]
theorem join_eq (a : ℕ) (v : ℕ → E4) (y : ℕ → E2) : join a v y = ∑ j ∈ range (2 ^ a), eqv a (emb y) j * v j :=
  sum_congr rfl fun j _ => by rw [emb_eqv]
theorem join_congr {a : ℕ} {v t : ℕ → E4} (h : ∀ j < 2 ^ a, v j = t j) (y : ℕ → E2) : join a v y = join a t y :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

theorem mdeg_lam {d : ℕ} {Q : (ℕ → E4) → E4} (h : MDeg d Q) (ρ : E2) : MDeg d fun p => lam ρ (Q (emb p)) := by
  intro p k
  obtain ⟨a, ha⟩ := (h (emb p) k).coeffs
  refine (Deg.sum (range (d + 1)) fun i hi =>
    ((Deg.pow i).const_mul (lam ρ (a i))).mono (Nat.lt_succ_iff.1 (mem_range.1 hi))).congr fun t => ?_
  beta_reduce
  rw [emb_update, ha, lam_eq, map_sum]
  exact sum_congr rfl fun i _ => by rw [mul_comm (a i), ← map_pow, lin_mul, mul_comm, lam_eq]

theorem wSum_lam {wt : E2 → Bool → E2} {wt' : E4 → Bool → E4}
    (hw : ∀ τ b, algebraMap E2 E4 (wt τ b) = wt' (algebraMap E2 E4 τ) b) (Q : (ℕ → E4) → E4) (ρ : E2) :
    ∀ (ks : List ℕ) (p : ℕ → E2), wSum wt (fun p => lam ρ (Q (emb p))) ks p = lam ρ (wSum wt' Q ks (emb p))
  | [], _ => rfl
  | k :: ks, p => by
    rw [wSum, wSum, wSum_lam hw Q ρ ks, wSum_lam hw Q ρ ks, emb_update, emb_update, map_zero, map_one, lam_add,
      show emb p k = algebraMap E2 E4 (p k) from rfl, ← hw, ← hw, lam_mul, lam_mul]
theorem wtEq_emb (τ : E2) (b : Bool) : algebraMap E2 E4 (wtEq τ b) = wtEq (algebraMap E2 E4 τ) b := by
  cases b <;> simp [wtEq]
theorem wtOne_emb (τ : E2) (b : Bool) : algebraMap E2 E4 (wtOne τ b) = wtOne (algebraMap E2 E4 τ) b := map_one _

/-- Two values differ in one of their two parts. -/
theorem part_ne {e e' : E4} (h : e ≠ e') : p0L (e - e') ≠ 0 ∨ p1L (e - e') ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (sub_eq_zero.1 (Fields.partsL_eq_zero _ hn.1 hn.2))

theorem chance_lam {e e' : E4} (h : e ≠ e') : chance {ρ : E2 | lam ρ e = lam ρ e'} ≤ 1 / (Fintype.card E2 : ℚ) := by
  have hd : ∀ x : E4, Deg 1 fun ρ : E2 => lam ρ x := fun x =>
    ((Deg.const 1 (p0L x)).add (Deg.id.const_mul (p1L x))).congr fun t => by
      show _ = p0L x + t * p1L x
      ring
  refine le_trans ((hd e).chance_eq (hd e') fun hall => ?_) (by norm_num)
  have e0 : p0L e = p0L e' := by simpa [lam_eq, lamL] using hall 0
  have e1 : p1L e = p1L e' := by simpa [lam_eq, lamL, e0] using hall 1
  rcases part_ne h with a | a <;> exact a (by rw [map_sub]; simp [e0, e1])

theorem chance_join {a j : ℕ} {v t : ℕ → E4} (hj : j < 2 ^ a) (h : v j ≠ t j) :
    chance {y : Fin a → E2 | join a v (point y) = join a t (point y)} ≤ (a : ℚ) / Fintype.card E2 := by
  obtain ⟨L, hL⟩ : ∃ L : E4 →ₗ[E2] E2, L (v j - t j) ≠ 0 := (part_ne h).elim (fun a => ⟨_, a⟩) fun a => ⟨_, a⟩
  refine le_trans (chance_mono fun y hy => ?_)
    (chance_zero (aff_ext1 a fun i => L (v i - t i)) ⟨bitsOf j, by rwa [sum_eqv_bits hj]⟩)
  have hy' : join a v (pt0 y) = join a t (pt0 y) := hy
  show ∑ i ∈ range (2 ^ a), eqv a (pt0 y) i * L (v i - t i) = 0
  have := congrArg L hy'
  simp only [join, map_sum, lin_mul] at this
  simp only [map_sub, mul_sub, sum_sub_distrib, this, sub_self]

/-- The coins that join the values, with the next map. -/
theorem chance_join_lam {a j : ℕ} {v t : ℕ → E4} (hj : j < 2 ^ a) (h : v j ≠ t j) :
    chance {y : (Fin a → E2) × E2 | lam y.2 (join a v (point y.1)) = lam y.2 (join a t (point y.1))} ≤
      (a + 1 : ℚ) / Fintype.card E2 := by
  refine le_trans (chance_mono fun y hy => Or.inr hy) ((chance_fst_or_snd_le _
    (fun y => {ρ : E2 | lam ρ (join a v (point y)) = lam ρ (join a t (point y))}) (chance_join hj h) (by positivity)
    fun y hy => chance_lam hy).trans_eq (add_div _ _ _).symm)

/-! ## The layers -/

theorem emb_shiftIn (nr a : ℕ) (p y : ℕ → E2) : emb (shiftIn nr a p y) = shiftIn nr a (emb p) (emb y) := by
  funext k
  simp only [emb, shiftIn]
  split_ifs <;> rfl

theorem layersDown_sound {nr : ℕ} {κ : ℚ} {T : ℕ → ℕ → E4} (h3 : 3 ≤ nr) (hκ : 4 / (Fintype.card E2 : ℚ) ≤ κ) :
    ∀ (as : List ℕ), (∀ a ∈ as, a = 1 ∨ a = 2) → ∀ (np : ℕ) (st : E4 × E2 × (ℕ → E2)),
    lam st.2.1 st.1 ≠ lam st.2.1 (ext2 nr np (as.foldr up T) (emb st.2.2)) →
    Doomed (ENNReal.ofReal κ) (fun o => lam o.2.1 o.1 = lam o.2.1 (ext2 nr (np + as.sum) T (emb o.2.2)))
      (layersDown nr as np st)
  | [], _, _, _, h => h
  | a :: as, ha, np, st, h => by
    have a2 := ha a List.mem_cons_self
    rw [List.sum_cons, ← add_assoc]
    refine Doomed.bind (fun c hc v => ?_) (over_sound (eq_sound _)
      (mdeg_lam (layerQ_mdeg nr np a (as.foldr up T)) st.2.1)
      (div_card_le (by rcases a2 with rfl | rfl <;> norm_num) hκ) (layerCoords_nodup h3 np) (lam st.2.1 st.1, st.2.2)
      (by rwa [wSum_lam wtEq_emb, wSum_layer h3]))
    by_cases hp : lam st.2.1 (∏ j, v j) = c.1
    · obtain ⟨j, hj, hne⟩ : ∃ j < 2 ^ a, point v j ≠ ext2 nr np (child a (as.foldr up T) j) (emb c.2) := by
        by_contra hn
        push Not at hn
        refine hc (hp.symm.trans (congrArg _ ?_))
        rw [layerQ, ← Fin.prod_univ_eq_prod_range (fun j => ext2 nr np (child a (as.foldr up T) j) (emb c.2))]
        exact prod_congr rfl fun j _ => by rw [← hn j j.2, point, dif_pos j.2]
      refine doomed_draw_of _ ((chance_join_lam (t := fun j => ext2 nr np (child a (as.foldr up T) j) (emb c.2)) hj hne).trans
        (div_card_le (by rcases a2 with rfl | rfl <;> norm_num) hκ)) fun y hy => doomed_check.2 fun _ =>
        layersDown_sound h3 hκ as (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (np + a) _ fun e => hy ?_
      rw [emb_shiftIn, ext2_shiftIn, ← join_eq] at e
      exact e
    · exact doomed_draw_of ∅ (by rw [chance_empty]; exact le_trans (by positivity) hκ)
        fun _ _ => doomed_check.2 fun e => absurd e hp

end Aggregate.Flat.Link
