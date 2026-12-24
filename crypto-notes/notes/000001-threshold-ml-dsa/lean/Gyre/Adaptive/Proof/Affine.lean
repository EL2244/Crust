import Gyre.Adaptive.Statement
import Gyre.Engine.Proof.Inv
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.Points
/-! # Shown and stored values are affine in the coins -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {S S' : Type} {Γ : Suite}

theorem nth_lt {β : Type} [Zero β] {n : ℕ} (v : Fin n → β) (i : ℕ) (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h
theorem nth_ge {β : Type} [Zero β] {n : ℕ} (v : Fin n → β) (i : ℕ) (h : n ≤ i) : nth v i = 0 := dif_neg (by omega)
/-- Value number `i` of a node that shows or tells, or, if `b`, of a node that stores. -/
def pick [Zero S] (b : Bool) (c : Plan S) (i : ℕ) : S := match b, c with
  | false, .show v .. => v.getD i 0 | false, .tell v _ => v.getD i 0 | true, .store _ _ v => nth v i | _, _ => 0
theorem pick_map [Zero S] [Zero S'] (φ : S → S') (h : φ 0 = 0) (b : Bool) (c : Plan S) (i : ℕ) :
    pick b (c.map φ) i = φ (pick b c i) := by
  have e (v : List S) : (v.map φ).getD i 0 = φ (v.getD i 0) := by rw [← h, List.getD_map]
  cases b <;> cases c <;> simp only [pick, Plan.map, h, e]
  unfold nth; split <;> simp [h]
theorem pick_low {f : ℕ} {c : Plan Fq[X]} (h : c.Low f) (b : Bool) (i : ℕ) : (pick b c i).natDegree ≤ f := by
  have e (v : List Fq[X]) (hv : ∀ x ∈ v, x.natDegree ≤ f) : (v.getD i 0).natDegree ≤ f := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : v[i]? with
    | none => simp
    | some x => exact hv x (List.mem_of_getElem? hx)
  cases b <;> cases c <;> simp only [pick, natDegree_zero, Nat.zero_le]
  · exact e _ h.1
  · exact e _ h.1
  · unfold nth; split
    · exact h _
    · simp

variable (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
/-- The picked value as a function of the share of the key and of the tape. -/
def got (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (n : ℕ) (task : Task p) (V : View p) (b : Bool) (i : ℕ) (x : Vec 5 Fq × (ℕ → Fq)) : Fq :=
  pick b ((programIn Γ H E n x.1 x.2 task).run V).1 i
include G in
theorem got_line (n : ℕ) (task : Task p) (V : View p) (b : Bool) (i : ℕ) (x u : Vec 5 Fq × (ℕ → Fq)) (y : Fq) :
    got Γ H E n task V b i (x + y • u) = got Γ H E n task V b i x + y * (got Γ H E n task V b i (x + u) - got Γ H E n task V b i x) := by
  let s1 : Vec 5 Fq[X] := fun k => C (u.1 k) * X + C (x.1 k)
  let τ : ℕ → Fq[X] := fun k => C (u.2 k) * X + C (x.2 k)
  have low := (low_programIn G H E n task s1 τ (f := 1) (fun k => by simp only [s1, Deg]; compute_degree)
    fun k => by simp only [τ, Deg]; compute_degree).run V
  have ev (y : Fq) : got Γ H E n task V b i (x + y • u) = (pick b ((programIn Γ H E n s1 τ task).run V).1 i).eval y := by
    have h1 : (x + y • u).1 = fun k => (s1 k).eval y := by funext k; simp [s1]; ring
    have h2 : (x + y • u).2 = fun k => (τ k).eval y := by funext k; simp [τ]; ring
    rw [got, h1, h2, programIn_eval G, Plan.run_map, pick_map _ eval_zero]
  obtain ⟨a, c, e⟩ := exists_eq_X_add_C_of_natDegree_le_one (pick_low low b i)
  have h0 := ev 0; have h1 := ev 1
  rw [zero_smul, add_zero] at h0; rw [one_smul] at h1
  rw [ev y, h0, h1, e]; simp; ring
include G in
theorem got_affine (n : ℕ) (task : Task p) (V : View p) (b : Bool) (i : ℕ) (x u : Vec 5 Fq × (ℕ → Fq)) (y : Fq) :
    got Γ H E n task V b i (x + y • u) = got Γ H E n task V b i x + y * (got Γ H E n task V b i u - got Γ H E n task V b i 0) := by
  have two : (2 : Fq) ≠ 0 := by decide
  have h1 := got_line G H E n task V b i 0 (x + u) 2⁻¹
  have h2 := got_line G H E n task V b i x (u - x) 2⁻¹
  have e : x + (2⁻¹ : Fq) • (u - x) = 0 + (2⁻¹ : Fq) • (x + u) := by
    have : x = (2⁻¹ : Fq) • (x + x) := by rw [← two_smul Fq x, smul_smul, inv_mul_cancel₀ two, one_smul]
    rw [zero_add]; nth_rw 1 [this]; rw [← smul_add]; congr 1; abel
  have e2 : x + (u - x) = u := by abel
  rw [e, h1, zero_add, e2] at h2
  have h3 := congrArg (2 * ·) h2
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ two, one_mul] at h3
  rw [got_line G]
  linear_combination y * h3

theorem of_plus (ω : Coins p) (U) (c : Poly p) (m : ℕ) (t) : (plus ω U c).of m t = ω.of m t + nth U m t • c := by
  unfold Coins.of nth; split <;> simp [plus]
theorem trim_plus (ω : Coins p) (U) (c : Poly p) (r m : ℕ) (t) :
    trim r ((plus ω U c).of m) t = trim r (ω.of m) t + trim r (nth U m) t • c := by
  unfold trim; split <;> simp [of_plus]
theorem poly_add_smul (a c : Poly p) (x : Fq) : (a + x • c).poly = a.poly + C x * c.poly := by
  simp [Poly.poly, sum_add_distrib, mul_sum, C_mul_monomial]
/-- The change of the extracted value `x`. -/
def tapeOf (U : Fin p.procs → Rows p Fq) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (x : ℕ) : Fq :=
  tape D (fun i => if ((h i).bind (·.points)).isSome then 0 else trim ((h i).elim 0 (·.rows)) (nth U ((M i).getD 0))) x
theorem tapePoly_plus (ω : Coins p) (U) (c : Poly p) (M D h) (x : ℕ) :
    tapePoly (plus ω U c) M D h x = tapePoly ω M D h x + C (tapeOf U M D h x) * c.poly := by
  have row (i : Party p) (t) : rowPoly (plus ω U c) M h i t = rowPoly ω M h i t +
      C ((if ((h i).bind (·.points)).isSome then 0 else trim ((h i).elim 0 (·.rows)) (nth U ((M i).getD 0))) t) * c.poly := by
    unfold rowPoly
    cases hk : h i with
    | none => simp [trim_plus, poly_add_smul]
    | some k => cases hv : k.points <;> simp [hv, trim_plus, poly_add_smul]
  simp only [tapePoly, tapeOf, tape, map_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x / (#D - p.f) < p.rows + 16
  · rw [nth_lt _ _ hx, nth_lt _ _ hx, nth_lt _ _ hx, row, mul_add, map_mul, mul_assoc]
  · rw [nth_ge _ _ (not_lt.1 hx), nth_ge _ _ (not_lt.1 hx), nth_ge _ _ (not_lt.1 hx)]; simp
/-- The slopes of a stored key and of a shown value in the direction `U`. -/
def keySlope (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (U : Fin p.procs → Rows p Fq) (name : Name p) : Vec 5 Fq :=
  match name.view with
  | .dealt D h :: V => fun i => got Γ H E (size (.keygen, name.members) D) (.keygen : Task p) V true i (0, tapeOf U name.members D h) -
      got Γ H E (size (.keygen, name.members) D) (.keygen : Task p) V true i 0
  | _ => 0
def taskSlope (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (U : Fin p.procs → Rows p Fq) : Task p → Vec 5 Fq
  | .sign name .. => keySlope Γ H E U name | _ => 0
def slope (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (U : Fin p.procs → Rows p Fq) (sid : Sid p) : View p → ℕ → Fq
  | .dealt D h :: V => fun i => got Γ H E (size sid D) sid.1 V false i (taskSlope Γ H E U sid.1, tapeOf U sid.2 D h) -
      got Γ H E (size sid D) sid.1 V false i 0
  | _ => 0
include G in
theorem keyPoly_plus (U : Fin p.procs → Rows p Fq) (name : Name p) (ω : Coins p) (c : Poly p) (y : Fq) (i) :
    (keyPoly Γ H E (plus ω U c) name i).eval y = (keyPoly Γ H E ω name i).eval y + c.poly.eval y * keySlope Γ H E U name i := by
  obtain ⟨M, V, rho, t⟩ := name
  match V with
  | .dealt D h :: V =>
    have e (ω : Coins p) (y : Fq) (i : Fin _) : (keyPoly Γ H E ω ⟨M, .dealt D h :: V, rho, t⟩ i).eval y =
        got Γ H E (size (.keygen, M) D) (.keygen : Task p) V true i (0, fun x => (tapePoly ω M D h x).eval y) := by
      have := programIn_eval G H E (size (.keygen, M) D) 0 (tapePoly ω M D h) (.keygen : Task p) y
      simp only [Pi.zero_apply, eval_zero] at this
      rw [got]; erw [this]; rw [Plan.run_map, pick_map _ eval_zero]
      congr 1
      unfold keyPoly; dsimp only
      generalize ((programIn Γ H E (size (.keygen, M) D) 0 (tapePoly ω M D h) (.keygen : Task p)).run V).1 = c
      cases c <;> first | rfl | exact (nth_lt _ _ i.2).symm
    simp only [keySlope]
    rw [e, e, ← got_affine G]; congr 1
    ext k <;> simp [tapePoly_plus, mul_comm]
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => simp [keyPoly, keySlope]
include G in
theorem taskKey_plus (U : Fin p.procs → Rows p Fq) (task : Task p) (ω : Coins p) (c : Poly p) (y : Fq) (i) :
    (task.keyPoly Γ H E (plus ω U c) i).eval y = (task.keyPoly Γ H E ω i).eval y + c.poly.eval y * taskSlope Γ H E U task i := by
  cases task with
  | keygen => simp [Task.keyPoly, taskSlope]
  | sign name w B => exact keyPoly_plus G H E U name ω c y i
include G in
theorem sharing_eval (ω : Coins p) (sid : Sid p) (D h) (V : View p) (y : Fq) :
    (sharing Γ H E ω sid (.dealt D h :: V)).1.map (eval y) = ((programIn Γ H E (size sid D)
      (fun i => (sid.1.keyPoly Γ H E ω i).eval y) (fun x => (tapePoly ω sid.2 D h x).eval y) sid.1).run V).1 := by
  rw [programIn_eval G, Plan.run_map]; rfl
include G in
/-- A shown value moves by a multiple of `c` that reads neither the coins nor `c`. -/
theorem shown_plus (U : Fin p.procs → Rows p Fq) (sid : Sid p) (V : View p) (ω : Coins p) (c : Poly p) (y : Fq) (i) :
    (pick false (sharing Γ H E (plus ω U c) sid V).1 i).eval y =
      (pick false (sharing Γ H E ω sid V).1 i).eval y + c.poly.eval y * slope Γ H E U sid V i := by
  match V with
  | .dealt D h :: V =>
    rw [← pick_map _ eval_zero, ← pick_map _ eval_zero, sharing_eval G, sharing_eval G]
    refine Eq.trans ?_ (got_affine G H E _ sid.1 V false i (_, _) (taskSlope Γ H E U sid.1, tapeOf U sid.2 D h) (c.poly.eval y))
    unfold got; congr 4
    · funext k; simp [taskKey_plus G]
    · funext k; simp [tapePoly_plus, mul_comm]
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => simp [sharing, pick, slope]
include G in
/-- Two changes of the coins that agree at `y` give the same program there. -/
theorem sharing_plus_at (ω : Coins p) (U) (c c' : Poly p) (y : Fq) (hy : c.poly.eval y = c'.poly.eval y) (sid : Sid p) (V : View p) :
    (sharing Γ H E (plus ω U c) sid V).1.map (eval y) = (sharing Γ H E (plus ω U c') sid V).1.map (eval y) := by
  match V with
  | .dealt D h :: V =>
    simp only [sharing_eval G, taskKey_plus G, tapePoly_plus, eval_add, eval_mul, hy]
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => rfl
theorem plus_zero (ω : Coins p) (U) : plus ω U 0 = ω := by funext n r; simp [plus]
include G in
/-- Where `c` vanishes, nothing moves. -/
theorem sharing_plus_root (ω : Coins p) (U) (c : Poly p) (y : Fq) (hy : c.poly.eval y = 0) (sid : Sid p) (V : View p) :
    (sharing Γ H E (plus ω U c) sid V).1.map (eval y) = (sharing Γ H E ω sid V).1.map (eval y) := by
  rw [sharing_plus_at G H E ω U c 0 y (by rw [hy]; simp [Poly.poly]), plus_zero]
end Gyre.Adaptive
