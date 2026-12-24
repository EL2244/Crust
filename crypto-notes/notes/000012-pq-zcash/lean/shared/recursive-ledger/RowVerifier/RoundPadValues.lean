import RowVerifier.ArithmeticValues
/-! Values of rounds, pads, kernels and the public part. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.BlakeRowVerifier.Emb
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env) (ch : Tm → Bool) (c : Par)
theorem l_r2 (r) : e.l ρ (r2 r) = (e.l ρ r).map fun x => x + x ^ 2 := by
  have := e.l_sqStep ρ r; unfold r2; generalize sqStep r = s at *
  induction r generalizing s with
  | nil => rfl
  | cons a r ih => cases s with | nil => cases this | cons b s => simp only [l, List.map_cons, List.cons.injEq, List.zipWith_cons_cons, v_ad2] at *; exact ⟨by rw [this.1], ih s this.2⟩
theorem v_plain (q T rs) : e.v ρ (plain ch q T) = runR (stP id) rs (e.v ρ T) (q.map (e.rv ρ)) := by
  have := e.l_r2 ρ (q.map (·.2)); unfold plain; generalize r2 _ = s at *
  induction q generalizing s T rs with
  | nil => rfl
  | cons a r ih => cases s with
    | nil => cases this
    | cons b s =>
      simp only [l, List.map_cons, List.cons.injEq, List.zip_cons_cons, List.foldl_cons, runR] at *; rw [ih _ _ s this.2]; congr 1
      simp only [v_dot, ps, List.map, List.sum_cons, List.sum_nil, this.1, stP, rv, id]; ring
theorem v_pc (r t) : e.l ρ (pc ch r t).1 = (pw (e.l ρ r)).map (e.v ρ t * ·) ∧ e.v ρ (pc ch r t).2 = e.v ρ t * (e.l ρ r).prod := by
  have := e.l_r2 ρ r; unfold pc; generalize r2 _ = s at *
  induction r generalizing s with
  | nil => simp [l, pw]
  | cons a r ih => cases s with
    | nil => cases this
    | cons b s =>
      simp only [l, List.map_cons, List.cons.injEq, List.zip_cons_cons, List.foldr_cons, pw_cons, v_mu, List.prod_cons] at *; have i := ih s this.2
      rw [i.1, i.2, this.1]; exact ⟨⟨rfl, by ring, rfl⟩, by ring⟩
def y1 (ta rh s : List E) : List E := (ta.zip (rh.zip s)).flatMap fun x => [ad [x.1, x.2.1], ad [x.1, x.2.2]]
theorem v_y1 (A : List F) : ∀ (q : List Rd) (ta s : List E) (rs : List F) (T : F), e.l ρ s = (e.l ρ (q.map (·.2))).map (· ^ 2) → e.l ρ ta = A.drop rs.length → ta.length = q.length → (∀ x ∈ q, x.1.length = 2) →
    e.l ρ (y1 ta (q.map (·.2)) s) = ((e.l ρ (q.map (·.2))).zipIdx rs.length).flatMap (fun x => [A.getD x.2 0 + x.1, A.getD x.2 0 + x.1 ^ 2]) ∧
    T + e.ps ρ ((y1 ta (q.map (·.2)) s).zip (q.flatMap (·.1))) = runR (stE id A) rs T (q.map (e.rv ρ))
  | [], _, _, _, _, _, _, _, _ => by simp [y1, l, ps, runR]
  | _ :: _, [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h, _, _, _ => by cases h
  | (m, x) :: q, t :: ta, b :: s, rs, T, h, k, n, z => by
    obtain ⟨u, w, rfl⟩ := List.length_eq_two.1 (z _ (.head _))
    have a : A.getD rs.length 0 = e.v ρ t := by have := congrArg (·.getD 0 0) k; simpa [l] using this.symm
    simp only [l, List.map_cons, List.cons.injEq] at h
    have i := v_y1 A q ta s (rs ++ [e.v ρ x]) (stE id A rs T (e.rv ρ ([u, w], x)).1 (e.v ρ x)) h.2 (by have := congrArg List.tail k; simpa [l] using this) (by simpa using n) fun y m => z y (.tail _ m)
    simp only [y1, l, ps, List.length_append, List.length_singleton, List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.zipIdx_cons, List.sum_cons, runR, v_ad2, a, h.1] at i ⊢
    refine ⟨by rw [i.1], Eq.trans ?_ i.2⟩; simp only [stE, rv, id, g, a, List.getD_cons_zero, List.getD_cons_succ]; ring
theorem v_sw {q : List Rd} (h : q.length = 7) (T) : e.v ρ (sw ch q T) = runR (stS id) [] (e.v ρ T) (q.map (e.rv ρ)) := by
  obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ := q <;> simp only [List.length, reduceCtorEq, Nat.reduceAdd, Nat.reduceEqDiff, Nat.add_one_ne_zero] at h
  simp only [sw, v_dot, ps, v_ad, l, List.map, List.zipIdx, List.zip_cons_cons, List.sum_cons, List.sum_nil, runR, stS, rv, id, List.length, List.nil_append, List.cons_append, Nat.reduceAdd]
  iterate 7 rw [e.v_fr ρ rfl (by dsimp only; decide) (by decide)]
  dsimp only; generalize 2 ^ 2 ^ 0 = a, 2 ^ 2 ^ 1 = a, 2 ^ 2 ^ 2 = a, 2 ^ 2 ^ 3 = a, 2 ^ 2 ^ 4 = a, 2 ^ 2 ^ 5 = a, 2 ^ 2 ^ 6 = a; ring
theorem φ_xor (l : List K) : e.φ (SlotPrograms.xor l) = (l.map e.φ).sum := by induction l with | nil => exact e.φ0 | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih, ← e.xor]; rfl
/-- tables of the operands' weights -/
def Tb (gA gB : Array E) (pq : E) (G : ℕ → ℕ → F) : Prop := ∀ l < 64, e.v ρ (gA.getD l E0) = G 0 l ∧ e.v ρ (gB.getD l E0) = G 1 l ∧ e.φ (p2 l) * e.v ρ pq = G 2 l
variable {gA gB pq G} (h : e.Tb ρ gA gB pq G)
include h
theorem v_kern (k l) : e.v ρ (kern c gA gB k l).1 + e.φ (kern c gA gB k l).2 * e.v ρ pq = c.P.kern G k l := by
  simp only [kern, v_ad, φ_xor, SlotPrograms.Prog.kern, Emb.l]; induction c.P.kinds.getD k [] with
  | nil => simp
  | cons q z ih =>
    have a := h ((l + q.r) % 64) (Nat.mod_lt _ (by omega)); have b := h (((l + q.r) % 64 + 63) % 64) (Nat.mod_lt _ (by omega))
    rw [List.map_cons (f := fun x : Pc => x.kern G l), List.map_cons (a := q)]; generalize List.map (fun x : Pc => x.kern G l) z = S, List.map _ z = y at *
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons, Pc.kern, sum_range_succ, sum_range_zero, ← a.1, ← a.2.1, ← a.2.2, ← b.2.2]
    cases q.m0.testBit _ <;> cases q.m1.testBit _ <;> cases q.f.testBit 0 <;> cases q.f.testBit 1 <;> cases q.f.testBit 2 <;> cases q.f.testBit 3 <;> cases q.m2.testBit _ <;>
      simp only [if_true, if_false, Bool.false_eq_true, and_true, and_false, e.xor, φ0, List.map, List.sum_cons, List.sum_nil, List.append_nil, List.cons_append, List.nil_append, false_and] <;> linear_combination ih
theorem v_kap {r : List E} (n : r.length = 6) (k) : e.v ρ (kap ch c gA gB pq (eq6 ch r) k) = c.P.kap G (e.l ρ r) k := by
  have z : (eq6 ch r).zip (R 64 (kern c gA gB k)) = R 64 fun i => (g (eq6 ch r) i, kern c gA gB k i) := List.ext_getElem (by simp [R, eq6_len ch n]) fun i a b => by
    have : i < (eq6 ch r).length := by simp at a; omega
    simp [R, g, this]
  simp only [kap, z, v_dot, ps, v0, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v_ad, l, SlotPrograms.Prog.kap]
  simp only [R, List.map_map]; simp only [← R.eq_1, sum_R, Function.comp, v_cm, k0, add_zero, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i m => by have := mem_range.1 m; rw [← e.v_kern ρ c h, e.v_eq6 ρ ch n (by omega) this, l]; ring
omit h
theorem φ_sum (x : K) : e.φ x = ∑ l ∈ range 64, e.φ (p2 l) * bK (x.getLsbD l) := by
  have : ∀ n ≤ 64, e.φ (x &&& ~~~(BitVec.allOnes 64 <<< n)) = ∑ l ∈ range n, e.φ (p2 l) * bK (x.getLsbD l) := fun n => by
    induction n with
    | zero => intro _; simp [φ0']
    | succ n ih =>
      intro a; rw [sum_range_succ, ← ih (by omega), show x &&& ~~~(BitVec.allOnes 64 <<< (n + 1)) = x &&& ~~~(BitVec.allOnes 64 <<< n) ^^^ if x.getLsbD n then p2 n else 0 from ?_, e.xor]
      · cases x.getLsbD n <;> simp [bK, φ0']
      · refine BitVec.eq_of_getLsbD_eq fun i m => ?_
        have s : ∀ k, (~~~(BitVec.allOnes 64 <<< k)).getLsbD i = decide (i < k) := fun k => by rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]; by_cases u : i < k <;> simp [m, u]; omega
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, s, s]
        by_cases u : i = n
        · subst u; cases x.getLsbD i <;> simp [p2, m]
        · have : (if x.getLsbD n then p2 n else 0).getLsbD i = false := by split <;> simp [p2, Ne.symm u]
          rw [this, Bool.xor_false, decide_eq_decide.2 (show i < n + 1 ↔ i < n by omega)]
  rw [← this 64 le_rfl, show ~~~(BitVec.allOnes 64 <<< 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
end CompiledCircuits.BlakeRowVerifier.Emb
