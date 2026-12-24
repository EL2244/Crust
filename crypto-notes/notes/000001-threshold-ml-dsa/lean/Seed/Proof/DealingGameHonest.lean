import Seed.Statement.DealingGame
import Seed.Proof.Dealing.Basic
/-! # An honest dealer: its posts pass, and the ideal world's draws map one to one onto the real world's -/
noncomputable section
namespace Seed.DealingGame.Plan
open Classical Finset Polynomial Common Seed.Dealing
variable {F K : Type} [Field F] {p : Plan F}

theorem Ok.ne_zero (hp : p.Ok) {j : F} (hj : j ∈ p.streamed) : j ≠ 0 := fun e => hp.1 (e ▸ hp.2.1 hj)
theorem Ok.card_nodes (hp : p.Ok) : #(insert 0 p.streamed) = p.d + 1 := by
  rw [card_insert_of_notMem fun h => hp.ne_zero h rfl, hp.2.2]

theorem through_natDegree (hp : p.Ok) (c : F) (y : F → F) : (through (p := p) c y).natDegree ≤ p.d := by
  have h := Lagrange.degree_interpolate_lt (fun j => if j = 0 then c else y j) (s := insert 0 p.streamed) (v := id)
    (Set.injOn_id _)
  rw [hp.card_nodes] at h
  exact Polynomial.natDegree_le_iff_degree_le.2 (Order.lt_succ_iff.1 (by exact_mod_cast h))
theorem through_zero (c : F) (y : F → F) : (through (p := p) c y).eval 0 = c :=
  (Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (mem_insert_self 0 _)).trans (if_pos rfl)
theorem through_mem (hp : p.Ok) (c : F) (y : F → F) {j : F} (hj : j ∈ p.streamed) :
    (through (p := p) c y).eval j = y j :=
  (Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (mem_insert_of_mem hj)).trans (if_neg (hp.ne_zero hj))
/-- The constant and the streamed members' values fix a polynomial of degree at most d. -/
theorem through_eq (hp : p.Ok) {c : F} {y : F → F} {P : F[X]} (hP : P.natDegree ≤ p.d) (h0 : P.eval 0 = c)
    (hy : ∀ j ∈ p.streamed, P.eval j = y j) : through (p := p) c y = P := by
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (insert 0 p.streamed) ?_ fun j hj => ?_
  · calc (through (p := p) c y - P).degree ≤ p.d := (Polynomial.degree_sub_le _ _).trans (max_le
          (Polynomial.degree_le_of_natDegree_le (through_natDegree hp c y)) (Polynomial.degree_le_of_natDegree_le hP))
      _ < #(insert 0 p.streamed) := by rw [hp.card_nodes]; exact_mod_cast Nat.lt_succ_self _
  · rcases mem_insert.1 hj with rfl | hj
    · rw [through_zero, h0]
    · rw [through_mem hp c y hj, hy j hj]

/-- Row c of the Hankel matrix, applied to polynomials. -/
def row (g : Weights F p.U p.k) (V : Fin p.U → F[X]) (c : Fin p.k) : F[X] := ∑ i : Fin p.U, C (weight g c i) * V i
theorem row_eval (g : Weights F p.U p.k) (V : Fin p.U → F[X]) (c : Fin p.k) (j : F) :
    (row g V c).eval j = hankel p.k g (fun i => (V i).eval j) c := by
  rw [row, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]; rfl
theorem row_natDegree (g : Weights F p.U p.k) {V : Fin p.U → F[X]} (hV : ∀ i, (V i).natDegree ≤ p.d) (c : Fin p.k) :
    (row g V c).natDegree ≤ p.d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (hV i)

/-- The dealing that the polynomials V and B and the streams pad give. -/
def built (weigh : (F → p.Pt) → Weights F p.U p.k) (pad : F → p.Pt) (V : Fin p.U → F[X]) (B : Fin p.k → F[X]) :
    p.Dealt :=
  let point j : p.Pt := (fun i => (V i).eval j, fun c => (B c).eval j)
  let part j := if j ∈ p.members then point j - pad j else 0
  ⟨V, point, part, fun c => B c + row (weigh part) V c⟩
theorem real_built (x : Fin p.U → F) (ω : p.Draws K) : real x ω = built ω.weigh (fun j => ω.stream j (ω.key j))
    (fun i => through (p := p) (x i) fun j => (ω.stream j (ω.key j)).1 i)
    fun c => through (p := p) (if p.zero then 0 else ω.const c) fun j => (ω.stream j (ω.key j)).2 c := rfl

theorem honestPasses (hp : p.Ok) : p.HonestPasses K := by
  intro x ω
  rw [real_built]
  refine ⟨fun i => ⟨through_natDegree hp _ _, through_zero _ _⟩, fun c => ?_, fun j hj => ⟨?_, fun _ => rfl, fun c => ?_⟩⟩
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (through_natDegree hp _ _)
      (row_natDegree _ (fun _ => through_natDegree hp _ _) c))
  · simp only [built, if_pos hj, add_sub_cancel]
  · simp only [built, Polynomial.eval_add, row_eval]

variable (x : Fin p.U → F) (ω : p.Draws K)
/-- The real draws that give the dealing of the ideal draws ω. The streams at the members' keys and the constants are
set from that dealing, and the fields that the real world does not read keep what was overwritten. -/
def toReal : p.Draws K where
  key := ω.key
  weigh := ω.weigh
  stream j κ := if j ∈ p.members ∧ κ = ω.key j then (ideal x ω).point j - (ideal x ω).part j else ω.stream j κ
  const := if p.zero then ω.const else ω.const - hankel p.k (ω.weigh (ideal x ω).part) x
  part j := if j ∈ p.members then ω.stream j (ω.key j) else ω.part j
  coef i := tailCoeffs p.d (through (p := p) 0 fun j => (ω.part j).1 i)
  resp c := tailCoeffs p.d (through (p := p) 0 fun j => (ω.part j).2 c)

variable {x}
theorem real_toReal (hp : p.Ok) (hx : p.zero → x = 0) : real x (toReal x ω) = ideal x ω := by
  set D := ideal x ω with hD
  have hpad : ∀ j ∈ p.members, (toReal x ω).stream j ((toReal x ω).key j) = D.point j - D.part j := fun j hj =>
    if_pos ⟨hj, rfl⟩
  have hS : ∀ j ∈ p.streamed, (toReal x ω).stream j ((toReal x ω).key j) = D.point j := fun j hj => by
    rw [hpad j (hp.2.1 hj), show D.part j = 0 from if_neg fun h => (mem_sdiff.1 h).2 hj, sub_zero]
  have hV : ∀ i, (D.value i).natDegree ≤ p.d := fun i => poly_natDegree _ _
  have h0 : (fun i => (D.value i).eval 0) = x := funext fun i => poly_eval_zero _ _
  have e1 : (fun i => through (p := p) (x i) fun j => ((toReal x ω).stream j ((toReal x ω).key j)).1 i) = D.value :=
    funext fun i => through_eq hp (hV i) (poly_eval_zero _ _) fun j hj => by rw [hS j hj]; rfl
  have e2 : (fun c => through (p := p) (if p.zero then 0 else (toReal x ω).const c)
      fun j => ((toReal x ω).stream j ((toReal x ω).key j)).2 c) =
      fun c => D.resp c - row (ω.weigh D.part) D.value c := funext fun c => by
    refine through_eq hp ((Polynomial.natDegree_sub_le _ _).trans (max_le (poly_natDegree _ _) (row_natDegree _ hV c)))
      ?_ fun j hj => ?_
    · rw [Polynomial.eval_sub, row_eval, h0, show (D.resp c).eval 0 = if p.zero then 0 else ω.const c from
        poly_eval_zero _ _]
      by_cases hz : p.zero
      · simp [hz, hx hz]
      · simp [hz, toReal, hD]
    · rw [hS j hj, Polynomial.eval_sub, row_eval]; rfl
  rw [real_built, e1, e2]
  have e3 : (fun j => ((fun i => (D.value i).eval j, fun c => (D.resp c - row (ω.weigh D.part) D.value c).eval j) : p.Pt)) =
      D.point := funext fun j => Prod.ext rfl (funext fun c => by simp only [Polynomial.eval_sub, row_eval]; rfl)
  have e4 : (fun j => if j ∈ p.members then D.point j - (toReal x ω).stream j ((toReal x ω).key j) else 0) = D.part :=
    funext fun j => by
      split_ifs with hj
      · rw [hpad j hj, sub_sub_cancel]
      · exact (if_neg fun h => hj (mem_sdiff.1 h).1).symm
  have e3' : ∀ j, ((fun i => (D.value i).eval j, fun c => (D.resp c - row (ω.weigh D.part) D.value c).eval j) : p.Pt) =
      D.point j := congrFun e3
  simp only [built, e3', e4]
  show Dealt.mk D.value D.point D.part
    (fun c => D.resp c - row (ω.weigh D.part) D.value c + row (ω.weigh D.part) D.value c) = D
  simp only [sub_add_cancel]

theorem toReal_injective (hp : p.Ok) (hx : p.zero → x = 0) : Function.Injective (toReal (K := K) x) := by
  intro ω ω' h
  have hD : ideal x ω = ideal x ω' := by rw [← real_toReal ω hp hx, h, real_toReal ω' hp hx]
  have hk : ω.key = ω'.key := (congrArg Draws.key h :)
  have hw : ω.weigh = ω'.weigh := (congrArg Draws.weigh h :)
  have hpart := congrFun (congrArg Draws.part h)
  have hthru : ∀ {y y' : F → F}, tailCoeffs p.d (through (p := p) 0 y) = tailCoeffs p.d (through (p := p) 0 y') →
      ∀ j ∈ p.streamed, y j = y' j := fun {y y'} e j hj => by
    rw [← through_mem hp 0 y hj, ← through_mem hp 0 y' hj, ← poly_tail (through_natDegree hp 0 y),
      ← poly_tail (through_natDegree hp 0 y'), through_zero, through_zero, e]
  have hs : ω.stream = ω'.stream := funext fun j => funext fun κ => by
    by_cases hj : j ∈ p.members ∧ κ = ω.key j
    · have := hpart j
      simp only [toReal, if_pos hj.1] at this
      rw [hj.2, this, hk]
    · have := congrFun (congrFun (congrArg Draws.stream h) j) κ
      simpa only [toReal, ← hk, if_neg hj] using this
  have hc : ω.const = ω'.const := by
    have := congrArg Draws.const h
    simp only [toReal, hD, hw] at this
    split_ifs at this
    · exact this
    · exact sub_left_injective this
  have hcoef : ω.coef = ω'.coef := funext fun i => by
    rw [← tail_poly (x i) (ω.coef i), ← tail_poly (x i) (ω'.coef i)]
    exact congrArg _ (congrFun (congrArg Dealt.value hD) i)
  have hresp : ω.resp = ω'.resp := funext fun c => by
    rw [← tail_poly (if p.zero then 0 else ω.const c) (ω.resp c), ← tail_poly (if p.zero then 0 else ω'.const c) (ω'.resp c)]
    exact congrArg _ (congrFun (congrArg Dealt.resp hD) c)
  have hp' : ω.part = ω'.part := funext fun j => by
    by_cases hj : j ∈ p.members
    · by_cases hS : j ∈ p.streamed
      · exact Prod.ext (funext fun i => hthru (congrFun (congrArg Draws.coef h) i) j hS)
          (funext fun c => hthru (congrFun (congrArg Draws.resp h) c) j hS)
      · simpa only [ideal, if_pos (mem_sdiff.2 ⟨hj, hS⟩)] using congrFun (congrArg Dealt.part hD) j
    · simpa only [toReal, if_neg hj] using hpart j
  cases ω; cases ω'; simp_all
end Seed.DealingGame.Plan
