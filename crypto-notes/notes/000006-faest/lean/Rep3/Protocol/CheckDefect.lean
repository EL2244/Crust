import Rep3.Protocol.CheckLinear
import Rep3.Protocol.CheckPoly
/-! Part (a) of `lem:check`: the defect of each claim is its `c`, evaluated on the errors. -/
namespace Faest.Rep3.Three.Chk
open List (range range')
open Thr.Shamir (Deg)
variable {ι : Type} {p : Plan} {ps : List Product} {T : Tosses} {M E : Memory}

theorem inner_append (a b : Pairs) : inner (a ++ b) M = inner a M + inner b M := total_append ..
theorem inner_flatMap (l : List ι) (f : ι → Pairs) : inner (l.flatMap f) M = total l fun i => inner (f i) M := total_flatMap ..
theorem inner_map (l : List ι) (f : ι → Secret × Secret) : inner (l.map f) M = total l fun i => (f i).1 M * (f i).2 M := total_map ..
theorem inner_weighted (c uv) : inner (weighted c uv) M = c * inner uv M := by
  simp only [weighted, inner, total_map, mul_total, GF.mul_assoc]
theorem inner_range {uv : Pairs} {n} (h : uv.length ≤ n) :
    total (range n) (fun j => (pairAt uv j).1 M * (pairAt uv j).2 M) = inner uv M := by
  have e : (range uv.length).map (pairAt uv) = uv := by
    apply List.ext_getElem (by simp); intro i _ h; simp [pairAt, h]
  rw [total_extend h fun i h => by simp [pairAt, h], ← inner_map, e]
theorem inner_congr {uv : Pairs} {N : Memory} (h : ∀ q ∈ uv, On2 (fun c => M c = N c) q) : inner uv M = inner uv N :=
  total_congr fun q m => by rw [(h q m).1.reads M N fun _ => id, (h q m).2.reads M N fun _ => id]

/-! ## The grids -/

def singleSum (p : Plan) (w : Nat → K) (M : Memory) : K := total p.singles fun s => p.weightOf w s.1 * M (.z s.2)
def pointSum (p : Plan) (w : Nat → K) (M : Memory) (a b : Nat) : K := total p.grids fun h => p.weightOf w h.weight * (h.relation a b).lhs M
def gridSum (p : Plan) (w : Nat → K) (M : Memory) (x y : K) : K :=
  interp p 15 (fun ab => if ab.1 < 8 ∧ ab.2 < 8 then pointSum p w M ab.1 ab.2 else M (.reshared 0 ab)) x y + singleSum p w M

theorem lhs_eq (ρ : Relation) : ρ.lhs M = total ρ.terms fun t => t.1 * M (.z t.2) := by simp only [Relation.lhs, combine, total_map, cell]

theorem claim_zero : (p.claim T 0).c M = gridSum p (T 0) M (T 1 0) (T 1 1) := by
  have i (c : Prop) [Decidable c] (f g : Secret) : (if c then f else g) M = if c then f M else g M := by split <;> rfl
  simp only [Plan.claim, Plan.gridClaim, combine, total_cons, total_map, K.one_mul, gridSum, interp, singleSum, pointSum, cell, i]

theorem inner_grid (w x y) : inner (p.gridPairs w x y) M = total p.grids fun h => p.weightOf w h.weight *
    total (range h.width) fun j => interp p 8 (fun ab => (pairAt (h.relation ab.1 ab.2).pairs j).1 M) x y *
      interp p 8 (fun ab => (pairAt (h.relation ab.1 ab.2).pairs j).2 M) x y := by
  simp only [Plan.gridPairs, inner_flatMap, inner_weighted, inner_map, combinePairs, combine, total_map, interp]

theorem cancel (a b : K) : a + b + a = b := by grind
theorem swap4 (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by grind

theorem relation_defect {ρ : Relation} (v : ρ.Valid ps) (h : p.HasErrors ps T M E) : ρ.lhs M + inner ρ.pairs M = ρ.lhs E := by
  obtain ⟨s, o⟩ := h.operands
  rw [inner_congr (N := .load ps (· s)) (on_operands o v.linear), v.pairs s, lhs_eq, lhs_eq, ← total_add]
  exact total_congr fun t _ => by rw [← (o _).1, ← (o _).2, h.z, ← GF.mul_add, cancel]

theorem deg_grid (w) : Deg2 15 fun x y => inner (p.gridPairs w x y) M := by
  simp only [inner_grid]
  exact ⟨fun y => deg_total fun h _ => Deg.smul (deg_total fun j _ => deg_mul ((deg_interp 8 _).1 y) ((deg_interp 8 _).1 y)) _,
    fun y => deg_total fun h _ => Deg.smul (deg_total fun j _ => deg_mul ((deg_interp 8 _).2 y) ((deg_interp 8 _).2 y)) _⟩

theorem interp_add {n x y} {u v w : Nat × Nat → K} (h : ∀ a b, a < n → b < n → u (a, b) + v (a, b) = w (a, b)) :
    interp p n u x y + interp p n v x y = interp p n w x y := by
  simp only [interp, ← total_add, ← GF.mul_add]
  exact total_congr fun ⟨a, b⟩ m => by rw [h a b (List.mem_range.1 (mem_square.1 m).1) (List.mem_range.1 (mem_square.1 m).2)]

theorem add_congr {a b c d : K} (h : a = c) (k : b = d) : a + b = c + d := by rw [h, k]

theorem grid_defect (hp : p.Valid ps) (go : p.stops (T 0) = false) (h : p.HasErrors ps T M E) :
    (p.claim T 0).c M + inner (p.claim T 0).uv M = (p.claim T 0).c E := by
  have e : inner (p.claim T 0).uv M = inner (p.plain (T 0) (T 1)) M := by
    obtain ⟨s, o⟩ := h.operands
    exact (inner_congr (N := .load ps (· s)) (on_operands o (hp.linear _ _))).trans
      ((hp.same _ _ go s).trans (inner_congr (N := .load ps (· s)) (on_plain (S := fun c => M c = Memory.load ps (· s) c) hp o _ _)).symm)
  rw [e, claim_zero, claim_zero, Plan.plain, inner_append, gridSum, gridSum, swap4]
  refine add_congr ?_ ?_
  · rw [interp_eq hp (deg_grid (p := p) (M := M) (T 0)) (T 1 0) (T 1 1)]
    refine interp_add fun a b ha hb => ?_
    dsimp only
    by_cases c : a < 8 ∧ b < 8
    · rw [ite_eq_left c, ite_eq_left c, pointSum, pointSum, inner_grid, ← total_add]
      refine total_congr fun g hg => ?_
      simp only [interp_point hp (by decide : 8 ≤ 15) c.1 c.2]
      rw [inner_range (hp.width g hg a b c.1 c.2), ← GF.mul_add, relation_defect (hp.relations _ (grid_mem hg c.1 c.2)) h]
    · rw [ite_eq_right c, ite_eq_right c, h.reshared 0 _ (Nat.zero_le _) (mem_slots_zero.2 ⟨⟨ha, hb⟩, c⟩), Plan.sum, cancel]
  · rw [singleSum, singleSum, inner_flatMap, ← total_add]
    refine total_congr fun s _ => ?_
    rw [inner_weighted, ← GF.mul_add, h.z]
    simp only [inner, total_cons, total_nil, cell, K.add_zero, cancel]

/-! ## A fold -/

theorem fits (hp : p.Valid ps) (go : p.stops (T 0) = false) {j} (hj : j < p.folds.length) :
    FoldsFit (p.claim T j).uv.length (p.fold j :: p.folds.drop (j + 1)) := by
  have d {j} (hj : j < p.folds.length) : p.fold j :: p.folds.drop (j + 1) = p.folds.drop j := by simp [Plan.fold, hj]
  induction j with
  | zero => rw [d hj]; exact hp.fit _ _ go
  | succ j ih => rw [d hj, length_succ]; exact (ih (by omega)).2.2.2

/-- The coefficient of `α_k²`. -/
def omitted (p : Plan) (j : Nat) (c : K) (M : Memory) : K := c + total (range' 1 ((p.fold j).k - 1)) fun i => M (.reshared (j + 1) (i, i))

theorem claim_succ (j) : (p.claim T (j + 1)).c M =
    p.alpha T j (p.fold j).k * p.alpha T j (p.fold j).k * omitted p j ((p.claim T j).c M) M +
      total (p.slots (j + 1)) fun ab => p.alpha T j ab.1 * p.alpha T j ab.2 * M (.reshared (j + 1) ab) := by
  simp only [Plan.claim, combine, total_cons, total_map, K.one_mul, cell, omitted]

theorem diagonal {j i} (h : i ∈ range' 1 ((p.fold j).k - 1)) : (i, i) ∈ p.slots (j + 1) := by
  have := List.mem_range'_1.1 h; have := first_le p j
  exact mem_slots.2 (by omega)

theorem total_slots {j} (hk : 1 ≤ (p.fold j).k) (F : Nat → Nat → K) : total (p.indices j) (fun a => total (p.indices j) (F a)) =
    F (p.fold j).k (p.fold j).k + total (p.slots (j + 1)) fun ab => if ab.1 = ab.2 then F ab.1 ab.1 else F ab.1 ab.2 + F ab.2 ab.1 := by
  have km : (p.fold j).k ∈ p.indices j := mem_indices.2 ⟨Nat.le_trans (first_le p j) hk, Nat.le_refl _⟩
  have le (i) (h : i ∈ p.indices j) := (mem_indices.1 h).2
  have nd : (p.indices j).Nodup := List.nodup_range' ..
  rw [Plan.slots, total_filter]
  generalize (p.fold j).k = k at *
  generalize p.indices j = I at *
  have corner := total_single (nodup_square nd) (a := (k, k)) (mem_square.2 ⟨km, km⟩) (f := fun ab => if ab = (k, k) then F k k else 0)
    fun _ _ h => ite_eq_right h
  rw [ite_eq_left rfl] at corner
  have a (i j) : F i j = (if i ≤ j then F i j else 0) + if j < i then F i j else 0 := by
    split <;> split <;> first | omega | simp
  rw [total_congr fun i _ => total_congr fun j _ => a i j, ← corner]
  simp only [total_add]
  rw [total_comm I I fun i j => if j < i then F i j else 0]
  simp only [square, total_flatMap, total_map, ← total_add, Prod.mk.injEq, decide_eq_true_eq]
  refine total_congr fun x hx => total_congr fun y hy => ?_
  have := le x hx; have := le y hy
  clear a corner le
  rcases Nat.lt_trichotomy x y with l | rfl | l
  · rw [ite_eq_left (by omega), ite_eq_left l, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), K.zero_add]
  · by_cases e : x = k
    · simp [e]
    · simp [e, show x < k by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

def gram (p : Plan) (T : Tosses) (M : Memory) (j a b : Nat) : K :=
  total (range (p.fold j).length) fun l => (p.part T j (p.claim T j).uv a l).1 M * (p.part T j (p.claim T j).uv b l).2 M

theorem inner_succ (j) : inner (p.claim T (j + 1)).uv M =
    total (p.indices j) fun a => total (p.indices j) fun b => p.alpha T j a * p.alpha T j b * gram p T M j a b := by
  simp only [Plan.claim, inner_map, combinePairs, combine, total_map, gram]
  rw [total_congr fun l _ => total_mul _ _ _, total_comm]
  refine total_congr fun a _ => ?_
  rw [total_congr fun l _ => mul_total _ _ _, total_comm]
  refine total_congr fun b _ => ?_
  rw [mul_total]
  exact total_congr fun l _ => (by grind : ∀ a b c d : K, a * b * (c * d) = a * c * (b * d)) _ _ _ _

theorem inner_sum (j a b) : inner (p.sum T (j + 1) (a, b)) M = if a = b then gram p T M j a a else gram p T M j a b + gram p T M j b a := by
  simp only [Plan.sum]; split <;> simp only [inner_append, inner_map, gram]

theorem inner_parts {j fs} (h : FoldsFit (p.claim T j).uv.length (p.fold j :: fs)) : inner (p.claim T j).uv M =
    (total (range' 1 ((p.fold j).k - 1)) fun i => gram p T M j i i) + gram p T M j (p.fold j).k (p.fold j).k := by
  obtain ⟨k, e⟩ : ∃ k, (p.fold j).k = k + 1 := ⟨_, (Nat.sub_add_cancel h.1).symm⟩
  rw [← inner_range h.2.1, ← total_perm h.2.2.1, total_flatMap, e, total_range_succ]
  simp only [List.range'_eq_map_range, total_map, Nat.add_sub_cancel, Nat.add_comm 1, gram, Plan.part]

theorem off_diagonal (a b x y e : K) : a * b * (x + y + e) + (a * b * x + b * a * y) = a * b * e := by grind
theorem regroup (c x e g : K) : c + (x + e) + g = c + (x + g) + e := by grind

theorem defect_eq (hp : p.Valid ps) (go : p.stops (T 0) = false) (h : p.HasErrors ps T M E) {j} (hj : j ≤ p.folds.length) :
    (p.claim T j).c M + inner (p.claim T j).uv M = (p.claim T j).c E := by
  induction j with
  | zero => exact grid_defect hp go h
  | succ j ih =>
    have f := fits hp go hj
    rw [claim_succ, claim_succ, inner_succ, total_slots f.1, swap4, ← total_add, ← GF.mul_add, ← ih (by omega), inner_parts f]
    refine add_congr ?_ (total_congr fun ⟨a, b⟩ m => ?_)
    · rw [omitted, total_congr fun i m => by rw [h.reshared _ _ hj (diagonal m), inner_sum, ite_eq_left rfl], total_add, regroup, omitted]
    · rw [h.reshared _ _ hj m, inner_sum]
      dsimp only; split
      · subst b; rw [← GF.mul_add, cancel]
      · exact off_diagonal ..

/-- The defect in step V5, in closed form. -/
theorem defect (hp : p.Valid ps) (go : p.stops (T 0) = false) (h : p.HasErrors ps T M E) :
    p.defect T M = (p.claim T p.folds.length).c E := defect_eq hp go h (Nat.le_refl _)

end Faest.Rep3.Three.Chk
