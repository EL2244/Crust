import LedgerRules.SigWitnessFill
import LedgerRules.SigLayerOpenings
/-! One layer: the planned rows of a windowed digest vanish. -/
set_option linter.unusedSimpArgs false
namespace ByteSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
variable {ρ : Env} {g : Bool → Bool → K → L K → L K} {d : Nat} {y : L K}
def Rw.val (ρ : Env) (r : Rw) : RV := (VL ρ r.x, r.tag.v ρ, r.n ρ)
def cV : List RV → Bool
  | [] => true
  | r :: _ => r.2.2 = 15
def tV : List RV → Bool
  | [] => true
  | r :: l => cV l && cV (r :: l)
theorem v_c : ∀ l, (cOf l).v ρ = bitK (cV (l.map (Rw.val ρ)))
  | [] => rfl
  | r :: l => (v_pick r (fun _ => r.tag) r.tag).2.2 l
theorem v_t : ∀ l, (tOf l).v ρ = bitK (tV (l.map (Rw.val ρ)))
  | [] => rfl
  | r :: l => by rw [tOf, v_gt, v_c, v_c, List.map_cons, tV]; cases cV (l.map _) <;> cases cV (_ :: _) <;> rfl
def okV (g : Bool → Bool → K → L K → L K) (d : Nat) (e : List (L K)) : Nat → List RV → Prop
  | _, [] => True
  | j, r :: l => (if r.2.2 = 15 then tV l = false ∧ g (!cV l) (cV l) r.2.1 r.1 = (l.headD r).1 ∧ r.2.1 = (l.headD r).2.1
      else g false false r.2.1 r.1 = e.getD (base d j + r.2.2) (0, 0) ∧ r.2.1 = .twoPow 64 (base d j + r.2.2)) ∧ okV g d e (j + 1) l
def tagV (p : Nat) : List RV → K
  | [] => 0
  | r :: l => (if (cV (r :: l)).toNat + (tV (r :: l)).toNat = p then r.2.1 else 0) ^^^ tagV p l
theorem tags_val (p) : ∀ l, tags ρ p l = tagV p (l.map (Rw.val ρ))
  | [] => rfl
  | r :: l => by simp only [tags, pos, VB, v_c, v_t, tags_val p l, List.map_cons, tagV, BitVec.ofNat_eq_ofNat, bitK_one, Bool.decide_eq_true]; rfl
theorem rows_van {f} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (c.v ρ) (VL ρ x)) :
    ∀ l j, okV g d (e.map (VL ρ)) j (l.map (Rw.val ρ)) → Van ρ (rows f d e j l)
  | [], _, _ => nofun
  | r :: l, j, ⟨a, b⟩ => by
    have y := hf (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x
    have n : (l.map (Rw.val ρ)).headD (r.val ρ) = (l.headD r).val ρ := by cases l <;> rfl
    have w : (e.map (VL ρ)).getD (base d j + r.n ρ) (0, 0) = VL ρ (e.getD (base d j + r.n ρ) (cs 0, cs 0)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases e[base d j + r.n ρ]? <;> rfl
    have z : ∀ a b : K, a = b → a ^^^ b = 0 := fun _ _ h => by simp [h]
    simp only [VB, v_x2, v_c, v_t, List.map_cons, tV, cV.eq_2] at y
    rw [n] at a; simp only [Rw.val, w] at a y
    simp only [rows, Van, List.forall_mem_cons, (v_pick r _ _).1, v_co, true_and, v_gt, v_c, v_t, List.map_cons, cV.eq_2, Rw.val]
    by_cases q : r.n ρ = 15 <;> simp only [q, ite_true, ite_false, v_cs] at a y ⊢
    · have : VL ρ (f _ _ r.tag r.x) = _ := y.trans (.trans (by cases cV (l.map _) <;> rfl) a.2.1)
      exact ⟨by rw [a.1]; rfl, z _ _ (congrArg Prod.fst this), z _ _ (congrArg Prod.snd this), z _ _ a.2.2, rows_van hf l _ b⟩
    · have : VL ρ (f _ _ r.tag r.x) = _ := y.trans (.trans (by cases cV (l.map _) <;> rfl) a.1)
      exact ⟨rfl, z _ _ (congrArg Prod.fst this), z _ _ (congrArg Prod.snd this), z _ _ a.2, rows_van hf l _ b⟩
theorem digit_le (y i) : digit y i ≤ 3 := by unfold digit; cases y.1.getLsbD i <;> cases y.2.getLsbD i <;> decide
theorem plan_ok {e : List (L K)} : ∀ vs i j, i + vs.length ≤ 64 → win d y i j vs.length → (∀ t v, vs[t]? = some v → e.getD (i + t) (0, 0) = run (g · · (.twoPow 64 (i + t))) (digit y (i + t)) v) →
    okV g d e j (plan g d y i j vs) ∧ j + (plan g d y i j vs).length = d ∧ ∀ p b, (tagV p (plan g d y i j vs)).getLsbD b = (i ≤ b && b < i + vs.length && p < digit y b)
  | [], i, j, _, w, _ => ⟨trivial, by simpa [win, plan] using w, by simp [plan, tagV]⟩
  | v :: l, i, j, n, w, h => by
    simp only [List.length_cons, win, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at w n
    obtain ⟨a, b, c⟩ := plan_ok l (i + 1) _ (by omega) w.2 fun t u q => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (t + 1) u q
    have h0 := h 0 v rfl; have w1 := w.1; have le := digit_le y i
    have k : ∀ p b (z : Bool), (z = (b = i && p < digit y i)) → (z ^^ (i + 1 ≤ b && b < i + 1 + l.length && p < digit y b)) = (i ≤ b && b < i + (l.length + 1) && p < digit y b) := by
      intro p b z q; subst q; by_cases u : b = i
      · subst u; simp
      · rw [Bool.eq_iff_iff]; simp [u]; omega
    rw [plan, List.length_cons]; rw [Nat.add_zero] at h0
    generalize plan g d y (i + 1) _ l = P at *
    have i64 : i < 64 := by omega
    obtain q | q | q | q : digit y i = 0 ∨ digit y i = 1 ∨ digit y i = 2 ∨ digit y i = 3 := by omega
    · simp only [q, chain, List.nil_append, Nat.add_zero] at *
      exact ⟨a, b, fun p u => by rw [c, ← k p u false (by simp)]; simp⟩
    all_goals
      rw [q] at a b h0 w1 k ⊢
      obtain ⟨w1, w2⟩ := w1.resolve_left (by decide)
      simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one] at *
      rw [Nat.mod_eq_of_lt (by omega)]
      generalize hb : base d _ = B at w1 w2
      have o1 : i - B ≠ 15 := by omega
      have o2 : B + (i - B) = i := by omega
      refine ⟨by simpa [chain, okV, cV, tV, o1, o2, hb, run, a, -List.getD_eq_getElem?_getD] using h0.symm, by simp [chain]; omega, fun p u => ?_⟩
      simp only [chain, List.cons_append, List.nil_append, tagV, ← BitVec.xor_assoc]
      rw [BitVec.getLsbD_xor, c]; apply k
      have t : (BitVec.twoPow 64 i).getLsbD u = decide (u = i) := by rw [BitVec.getLsbD_twoPow]; simp only [i64, eq_comm (a := i), decide_true, Bool.true_and]
      rcases p with _ | _ | _ | p <;> simp [cV, tV, o1, t, -BitVec.getLsbD_twoPow]
theorem plan_lt : ∀ vs i j, ∀ r ∈ plan g d y i j vs, r.2.2 < 16
  | [], _, _ => nofun
  | v :: l, i, j => by
    have : ∀ t o p v, o < 16 → ∀ r ∈ chain g t o p v, r.2.2 < 16 := fun t o p => by
      induction p with
      | zero => exact fun _ _ => nofun
      | succ p ih => intro v h; simp only [chain, List.forall_mem_cons]; exact ⟨by split <;> omega, ih _ h⟩
    exact List.forall_mem_append.2 ⟨this _ _ _ _ (Nat.mod_lt _ (by decide)), plan_lt l _ _⟩
theorem layer_full {f l vs} {y : L Tm} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (c.v ρ) (VL ρ x)) (n : vs.length = 63)
    (s : sumOk d (VL ρ y)) (w : win d (VL ρ y) 0 0 63) (he : e.map (VL ρ) = ends g (VL ρ y) vs) (hl : l.map (Rw.val ρ) = plan g d (VL ρ y) 0 0 vs) : Van ρ (layer f d y e l) := by
  obtain ⟨a, -, c⟩ := plan_ok (g := g) (e := ends g (VL ρ y) vs) vs 0 0 (by omega) (n ▸ w) fun t v q => by simp [ends, List.getD_eq_getElem?_getD, q]
  obtain ⟨c2, c1, c0⟩ := v_cov (ρ := ρ) l
  simp only [sumOk, Bool.and_eq_true, beq_iff_eq] at s
  have p : pop (y.1.v ρ) ≤ 64 := fsum_le ..
  have q : pop (y.2.v ρ) ≤ 64 := fsum_le ..
  simp only [layer, Van, List.forall_mem_cons, v_xs, v_x2, List.map_cons, List.foldr_cons, List.map_nil, List.foldr_nil, c0, c1, c2, v_band, tags_val, hl]
  refine ⟨?_, ?_, ?_, ?_, rows_van hf _ _ (by rwa [he, hl])⟩
  · rw [v_add, v_sc, v_cs, show (2 : K) = 2#64 from rfl, kmul_two _ (by rw [v_pop]; omega), v_pop, ← s.2]
    apply BitVec.xor_eq_zero_iff.2; apply BitVec.eq_of_toNat_eq; simp [v_pop]
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i h
    have z : i < 63 ∨ digit (VL ρ y) i = 0 := if u : i = 63 then .inr (u ▸ s.1) else .inl (by omega)
    have r : digit (VL ρ y) i = ((y.1.v ρ).getLsbD i).toNat + 2 * ((y.2.v ρ).getLsbD i).toNat := rfl
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, c, n]
    generalize digit (VL ρ y) i = D, (y.1.v ρ).getLsbD i = A, (y.2.v ρ).getLsbD i = B at z r ⊢
    subst r; by_cases u : i < 63 <;> cases A <;> cases B <;> simp [u] at z ⊢
end ByteSigSet
