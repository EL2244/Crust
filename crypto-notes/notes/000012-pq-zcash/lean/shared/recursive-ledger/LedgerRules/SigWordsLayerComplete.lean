import LedgerRules.SigWordsFill
import LedgerRules.SigWordsLayerOpen
/-! One layer: the planned rows of a windowed digest vanish. -/
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (Van VB v_pick v_co)
variable {ρ : Env} {g : Bool → Bool → K × K → L K → L K} {v d : Nat} {y : Dg}
def Rw.val (ρ : Env) (r : Rw) : RV := (VL ρ r.x, VP ρ r.tag, r.s.n ρ)
def cV : List RV → Bool
  | [] => true
  | r :: _ => r.2.2 = 15
def tV : List RV → Bool
  | [] => true
  | r :: l => cV l && cV (r :: l)
theorem v_c : ∀ l, (cOf l).v ρ = bitK (cV (l.map (Rw.val ρ)))
  | [] => rfl
  | r :: l => v_c0 r l
theorem v_t : ∀ l, (tOf l).v ρ = bitK (tV (l.map (Rw.val ρ)))
  | [] => rfl
  | r :: l => by rw [tOf, v_gt, v_c, v_c, List.map_cons, tV]; cases cV (l.map _) <;> cases cV (_ :: _) <;> rfl
def okV (g : Bool → Bool → K × K → L K → L K) (v d : Nat) (e : List (L K)) : Nat → List RV → Prop
  | _, [] => True
  | j, r :: l => (if r.2.2 = 15 then tV l = false ∧ g (!cV l) (cV l) r.2.1 r.1 = (l.headD r).1 ∧ r.2.1 = (l.headD r).2.1
      else g false false r.2.1 r.1 = e.getD (base v d j + r.2.2) (0, 0, 0) ∧ r.2.1 = tg (base v d j + r.2.2)) ∧ okV g v d e (j + 1) l
def tagV (p b : Nat) : List RV → Bool
  | [] => false
  | r :: l => ((cV (r :: l)).toNat + (tV (r :: l)).toNat = p && bt r.2.1.1 r.2.1.2 b) ^^ tagV p b l
theorem tags_val (p b) : ∀ l, bt (tags ρ (·.tag.1) p l) (tags ρ (·.tag.2) p l) b = tagV p b (l.map (Rw.val ρ))
  | [] => bt_zero b
  | r :: l => by
    simp only [tags, bt_xor, pos, VB, v_c, v_t, tags_val p b l, List.map_cons, tagV, BitVec.ofNat_eq_ofNat, bitK_one, Bool.decide_eq_true]
    split <;> simp [*, show bt 0#64 0#64 b = false from bt_zero b] <;> rfl
theorem rows_van {f} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (VP ρ c) (VL ρ x)) :
    ∀ l j, okV g v d (e.map (VL ρ)) j (l.map (Rw.val ρ)) → Van ρ (rows f v d e j l)
  | [], _, _ => nofun
  | r :: l, j, ⟨a, b⟩ => by
    have y := hf (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x
    have n : (l.map (Rw.val ρ)).headD (r.val ρ) = (l.headD r).val ρ := by cases l <;> rfl
    have z : ∀ a b : K, a = b → a ^^^ b = 0 := fun _ _ h => by simp [h]
    simp only [VB, v_x2, v_c, v_t, List.map_cons, tV, cV.eq_2] at y
    rw [n] at a; simp only [Rw.val, v_getD] at a y
    simp only [rows, Van, List.forall_mem_cons, (v_pick r.s _ _).1, v_pickC, v_co, true_and, v_gt, v_c, v_t, List.map_cons, cV.eq_2, Rw.val]
    by_cases q : r.s.n ρ = 15 <;> simp only [q, ite_true, ite_false, v_cs] at a y ⊢
    · have : VL ρ (f _ _ r.tag r.x) = _ := y.trans (.trans (by cases cV (l.map _) <;> rfl) a.2.1)
      exact ⟨by rw [a.1]; rfl, z _ _ (congrArg (·.1) this), z _ _ (congrArg (·.2.1) this), z _ _ (congrArg (·.2.2) this), z _ _ (congrArg (·.1) a.2.2), z _ _ (congrArg (·.2) a.2.2), rows_van hf l _ b⟩
    · have : VL ρ (f _ _ r.tag r.x) = _ := y.trans (.trans (by cases cV (l.map _) <;> rfl) a.1)
      exact ⟨rfl, z _ _ (congrArg (·.1) this), z _ _ (congrArg (·.2.1) this), z _ _ (congrArg (·.2.2) this), z _ _ (congrArg (·.1) a.2), z _ _ (congrArg (·.2) a.2), rows_van hf l _ b⟩
theorem digit_le (y i) : digit y i ≤ 3 := by unfold digit; cases bt y.a y.c i <;> cases bt y.b y.d i <;> decide
theorem plan_ok {e : List (L K)} : ∀ vs i j, i + vs.length ≤ 128 → win v d y i j vs.length → (∀ t x, vs[t]? = some x → e.getD (i + t) (0, 0, 0) = run (g · · (tg (i + t))) (digit y (i + t)) x) →
    okV g v d e j (plan g v d y i j vs) ∧ j + (plan g v d y i j vs).length = d ∧ ∀ p b, tagV p b (plan g v d y i j vs) = (i ≤ b && b < i + vs.length && p < digit y b)
  | [], i, j, _, w, _ => ⟨trivial, by simpa [win, plan] using w, by simp [plan, tagV]⟩
  | x :: l, i, j, n, w, h => by
    simp only [List.length_cons, win, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at w n
    obtain ⟨a, b, c⟩ := plan_ok l (i + 1) _ (by omega) w.2 fun t u q => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (t + 1) u q
    have h0 := h 0 x rfl; have w1 := w.1; have le := digit_le y i
    have k : ∀ p b (z : Bool), (z = (i = b && p < digit y i)) → (z ^^ (i + 1 ≤ b && b < i + 1 + l.length && p < digit y b)) = (i ≤ b && b < i + (l.length + 1) && p < digit y b) := by
      intro p b z q; subst q; by_cases u : i = b
      · subst u; simp
      · rw [Bool.eq_iff_iff]; simp [u]; omega
    rw [plan, List.length_cons]; rw [Nat.add_zero] at h0
    generalize plan g v d y (i + 1) _ l = P at *
    have t := bt_tg (show i < 128 by omega)
    obtain q | q | q | q : digit y i = 0 ∨ digit y i = 1 ∨ digit y i = 2 ∨ digit y i = 3 := by omega
    · simp only [q, chain, List.nil_append, Nat.add_zero] at *
      exact ⟨a, b, fun p u => by rw [c, ← k p u false (by simp)]; simp⟩
    all_goals
      rw [q] at a b h0 w1 k ⊢
      obtain ⟨w1, w2⟩ := w1.resolve_left (by decide)
      simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one] at *
      rw [Nat.mod_eq_of_lt (by omega)]
      generalize hb : base v d _ = B at w1 w2
      have o1 : i - B ≠ 15 := by omega
      have o2 : B + (i - B) = i := by omega
      refine ⟨by simpa [chain, okV, cV, tV, o1, o2, hb, run, a, -List.getD_eq_getElem?_getD] using h0.symm, by simp [chain]; omega, fun p u => ?_⟩
      simp only [chain, List.cons_append, List.nil_append, tagV, ← Bool.xor_assoc]
      rw [c]; apply k
      rcases p with _ | _ | _ | p <;> simp [cV, tV, o1, t]
theorem plan_lt : ∀ vs i j, ∀ r ∈ plan g v d y i j vs, r.2.2 < 16
  | [], _, _ => nofun
  | x :: l, i, j => by
    have : ∀ t o p x, o < 16 → ∀ r ∈ chain g t o p x, r.2.2 < 16 := fun t o p => by
      induction p with
      | zero => exact fun _ _ => nofun
      | succ p ih => intro x h; simp only [chain, List.forall_mem_cons]; exact ⟨by split <;> omega, ih _ h⟩
    exact List.forall_mem_append.2 ⟨this _ _ _ _ (Nat.mod_lt _ (by decide)), plan_lt l _ _⟩
theorem bt_ext {a b c d : K} (h : ∀ i, bt a b i = bt c d i) : a = c ∧ b = d :=
  ⟨BitVec.eq_of_getLsbD_eq fun i m => by simpa [bt, m] using h i, BitVec.eq_of_getLsbD_eq fun i _ => by simpa [bt] using h (i + 64)⟩
/-- no digit from v on -/
theorem Low.digit (hv : 65 ≤ v) (l : Low (v - 65 + 1) y) {i} (h : v ≤ i) : bt y.a y.c i = false ∧ bt y.b y.d i = false := by
  have l := l.le (show _ ≤ i - 64 by omega)
  simp only [bt, show ¬i < 64 by omega, ite_false]; exact ⟨Nat.testBit_lt_two_pow l.1, Nat.testBit_lt_two_pow l.2⟩
theorem layer_full {f l vs} {y : D Tm} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (VP ρ c) (VL ρ x)) (hv : 65 ≤ v ∧ v ≤ 80) (n : vs.length = v) (hy : Low (v - 65 + 1) (V4 ρ y))
    (s : sumOk d (V4 ρ y)) (w : win v d (V4 ρ y) 0 0 v) (he : e.map (VL ρ) = ends g (V4 ρ y) vs) (hl : l.map (Rw.val ρ) = plan g v d (V4 ρ y) 0 0 vs) : Van ρ (layer f v d y e l) := by
  obtain ⟨a, -, c⟩ := plan_ok (v := v) (g := g) (e := ends g (V4 ρ y) vs) vs 0 0 (by omega) (by rw [n]; exact w) fun t x q => by simp [ends, List.getD_eq_getElem?_getD, q]
  have hd : d < 2 ^ 64 := by
    have p : ∀ x : K, ChainSigSet.pop x ≤ 64 := fun _ => ChainSigSet.fsum_le ..
    have := p (V4 ρ y).a; have := p (V4 ρ y).b; have := p (V4 ρ y).c; have := p (V4 ρ y).d
    simp only [sumOk, tot, beq_iff_eq] at s; omega
  have t : ∀ p i, bt (tags ρ (·.tag.1) p l) (tags ρ (·.tag.2) p l) i = decide (p < (bt (y.a.v ρ) (y.c.v ρ) i).toNat + 2 * (bt (y.b.v ρ) (y.d.v ρ) i).toNat) := fun p i => by
    rw [tags_val, hl, c, n]; by_cases u : i < v
    · simp [u]; rfl
    · have := hy.digit hv.1 (Nat.le_of_not_lt u); simp only [mapD] at this; simp [u, this]
  have t0 := bt_ext (c := y.a.v ρ ^^^ y.b.v ρ ^^^ (y.a.v ρ &&& y.b.v ρ)) (d := y.c.v ρ ^^^ y.d.v ρ ^^^ (y.c.v ρ &&& y.d.v ρ)) fun i => (t 0 i).trans (by
    rw [bt_xor, bt_xor, bt_and]; cases bt (y.a.v ρ) _ i <;> cases bt (y.b.v ρ) _ i <;> rfl)
  have t1 := bt_ext (c := y.b.v ρ) (d := y.d.v ρ) fun i => (t 1 i).trans (by cases bt (y.a.v ρ) _ i <;> cases bt (y.b.v ρ) _ i <;> rfl)
  have t2 := bt_ext (c := y.a.v ρ &&& y.b.v ρ) (d := y.c.v ρ &&& y.d.v ρ) fun i => (t 2 i).trans (by rw [bt_and]; cases bt (y.a.v ρ) _ i <;> cases bt (y.b.v ρ) _ i <;> rfl)
  exact List.forall_mem_cons.2 ⟨(v_sum _ _ hd (hy.le (by omega))).2 s, List.forall_mem_append.2 ⟨van_cover.2 ⟨t0.1, t1.1, t2.1⟩,
    List.forall_mem_append.2 ⟨van_cover.2 ⟨t0.2, t1.2, t2.2⟩, rows_van hf _ _ (by rwa [he, hl])⟩⟩⟩
end WordSigSet
