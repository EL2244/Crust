import QuantumEngine.LayerAbstractSteps
/-! The swap on a set of name cells: lookups and repeats. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y Pt Val Pl : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [LinearOrder X]

theorem sw_thin' {B : Type} [Fintype B] (ℓ : Lens B (Option Y)) {p : B → Prop} {s : ℝ} (h : Bd (Qd ℓ * pj p) s)
    (x : Reg B ℂ) : ‖pj (fun b => ¬ p b) (ℓ.op sw x)‖ ≤ ‖pj (fun b => ¬ p b) x‖ + 2 * s * ‖x‖ := by
  have a := ((proj_bd (pj_proj p).compl).con h.two) x
  have b := ((proj_bd (pj_proj p).compl).con (uni_bd (sw_uni ℓ))) ((1 - pj p) x)
  rw [one_mul, ← Module.End.mul_apply, ← Qd_sw] at b
  rw [pj_not, ← Qd_sw, ← Module.End.mul_apply, show (1 - pj p) * (1 - 2 * Qd ℓ) = (1 - pj p) * (1 - 2 * Qd ℓ) * (1 - pj p)
    - (1 - pj p) * (2 * (Qd ℓ * pj p)) + (pj p - pj p * pj p) by noncomm_ring, (pj_proj p).idem, sub_self, add_zero]
  exact (norm_sub_le _ _).trans (add_le_add b a)
theorem uni_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E}
    (u : Uni U) (x : E) : ‖U x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (u.norm x)
abbrev PD (q : DB X Y → Prop) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := pj fun b => q b.1.2
theorem PD_Cx {q : DB X Y → Prop} {x : X} (h : ∀ D v, q (Function.update D x v) ↔ q D) :
    Commute (PD q : S2 W X Y Pt Val →ₗ[ℂ] _) (Cx x) := (at' fun _ => x).pj_op (fun b v => h b.1.2 v) _
theorem Call_sym (s : Finset X) : (Call s : S2 W X Y Pt Val →ₗ[ℂ] _)† = Call s := by
  induction s using Finset.induction_on with
  | empty => exact adj_one
  | insert x s hx ih =>
    rw [show (Call (insert x s) : S2 W X Y Pt Val →ₗ[ℂ] _) = Cx x * Call s from
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx, adj_mul, ih, show (Cx x : S2 W X Y Pt Val →ₗ[ℂ] _)† = Cx x from
      sym_adj (sw_sym _), (Call_comm fun x' _ => Cx_comm x x').eq]
/-- q reads, among the cells of s, only those of t, and a swap there adds at most ε. -/
theorem call_grow {q : DB X Y → Prop} (t : Finset X) {ε : ℝ} (s : Finset X)
    (h : ∀ x ∈ s, x ∉ t → ∀ D v, q (Function.update D x v) ↔ q D)
    (k : ∀ x ∈ t, ∀ v : S2 W X Y Pt Val, ‖PD q (Cx x v)‖ ≤ ‖PD q v‖ + ε * ‖v‖) (v : S2 W X Y Pt Val) :
    ‖PD q (Call s v)‖ ≤ ‖PD q v‖ + (s ∩ t).card * ε * ‖v‖ := by
  induction s using Finset.induction_on with
  | empty => rw [show (Call ∅ : S2 W X Y Pt Val →ₗ[ℂ] _) = 1 from rfl]; simp
  | insert x s hx ih =>
    have ih := ih fun y hy => h y (mem_insert_of_mem hy)
    rw [show (Call (insert x s) : S2 W X Y Pt Val →ₗ[ℂ] _) = Cx x * Call s from
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx, Module.End.mul_apply]
    by_cases c : x ∈ t
    · have := k x c (Call s v)
      rw [uni_eq (Call_uni s)] at this
      rw [insert_inter_of_mem c, card_insert_of_notMem fun m => hx (mem_inter.1 m).1]
      push_cast; linarith
    · rw [insert_inter_of_notMem c, ← Module.End.mul_apply, (PD_Cx (h x (mem_insert_self _ _) c)).eq, Module.End.mul_apply,
        show ‖Cx x (PD q (Call s v))‖ = _ from uni_eq (sw_uni _) _]
      exact ih
theorem cell_thin {q : DB X Y → Prop} {x : X} {m : ℕ} (h0 : ∀ D, q D → D x ≠ none)
    (h : ∀ D, (univ.filter fun y => q (Function.update D x (some y))).card ≤ m) (v : S2 W X Y Pt Val) :
    ‖PD q (Cx x v)‖ ≤ ‖PD q v‖ + √(2 * m / Fintype.card Y) * ‖v‖ ∧
    ‖PD (fun D => ¬ q D) (Cx x v)‖ ≤ ‖PD (fun D => ¬ q D) v‖ + √(2 * m / Fintype.card Y) * ‖v‖ := by
  have c := cardY (Y := Y)
  have t := Qd_thin (at' fun _ : W => x) (p := fun b : B2 W X Y Pt Val => q b.1.2) (ϱ := m / Fintype.card Y) (by positivity)
    (fun b k => h0 (Function.update b.1.2 x none) k (by simp)) fun b => by
      rw [div_mul_cancel₀ _ c.ne']; exact_mod_cast h b.1.2
  have e : √(2 * m / Fintype.card Y) = 2 * √(m / Fintype.card Y / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e]; exact ⟨sw_thin _ (Real.sqrt_nonneg _) t v, sw_thin' _ t v⟩
theorem pj_zero {B : Type} [Fintype B] {q : B → Prop} {v : Reg B ℂ} (h : ∀ b, v b ≠ 0 → ¬ q b) : ‖pj q v‖ = 0 := by
  rw [pj_supp (x := v) (q := fun _ => False) fun b hb => iff_false_intro (h b hb), pj_false fun _ => not_false]; simp
/-- The cell x changes between y and not y. -/
theorem flip (s : Finset X) (x : X) (y : Y) (c : Prop) {v : S2 W X Y Pt Val} (h : ∀ b, v b ≠ 0 → (b.1.2 x = some y ↔ c)) :
    ‖PD (fun D => ¬ (D x = some y ↔ c)) (Call s v)‖ ^ 2 ≤ (if x ∈ s then 2 / Fintype.card Y else 0 : ℝ) * ‖v‖ ^ 2 := by
  have t := cell_thin (W := W) (Pt := Pt) (Val := Val) (q := fun D => D x = some y) (x := x) (m := 1) (fun D e => by simp [e])
    fun D => by simp [Finset.filter_eq']
  have g := call_grow (q := fun D => ¬ (D x = some y ↔ c)) {x} (ε := √(2 * (1 : ℕ) / Fintype.card Y)) s
    (fun z _ n D v => by rw [Function.update_of_ne fun e => n (mem_singleton.2 e.symm)]) (fun z hz v => by
      rw [mem_singleton.1 hz]
      by_cases k : c
      · simpa only [k, iff_true] using (t v).2
      · simpa only [k, iff_false, not_not] using (t v).1) v
  rw [pj_zero (v := v) fun b hb => not_not.2 (h b hb), zero_add] at g
  refine (pow_le_pow_left₀ (norm_nonneg _) g 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  split_ifs with k <;> simp [k]
variable {pl : X → Pl}
theorem lk_hit {D : DB X Y} {π : Pl} {y : Y} {x : X} (h : lk pl D π y = x) : pl x = π ∧ D x = some y :=
  (mem_filter.1 (Finset.mem_of_min h)).2
theorem lk_le {D : DB X Y} {π : Pl} {y : Y} {x : X} (h : pl x = π) (k : D x = some y) : lk pl D π y ≤ x :=
  Finset.min_le (mem_filter.2 ⟨mem_univ _, h, k⟩)
/-- One lookup. -/
theorem look (s : Finset X) (π : Pl) (y : Y) (v : S2 W X Y Pt Val) :
    ∑ a, ‖PD (fun D => lk pl D π y = a) (Call s v) - Call s (PD (fun D => lk pl D π y = a) v)‖ ^ 2
      ≤ 10 * (s.filter fun x => pl x = π).card / Fintype.card Y * ‖v‖ ^ 2 := by
  set κ : ℝ := 2 * (s.filter fun x => pl x = π).card / Fintype.card Y with hκ
  have κ0 : 0 ≤ κ := by positivity
  have cnt : ∀ z : ℝ, ∑ x, (if pl x = π then (if x ∈ s then 2 / Fintype.card Y else 0 : ℝ) * z else 0) = κ * z := fun z => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
      show (univ.filter fun x => pl x = π ∧ x ∈ s) = s.filter fun x => pl x = π by ext; simp [and_comm], hκ]; ring
  set M : WithTop X → S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := fun a => PD fun D => lk pl D π y = a with hM
  have o : Orth M := pj_orth fun _ _ _ a b => a.symm.trans b
  have a1 : ∀ a, ‖(1 - M a) (Call s (M a v))‖ ^ 2 ≤ κ * ‖M a v‖ ^ 2 := fun a => by
    by_cases z : M a v = 0
    · simp [z]
    obtain ⟨b0, -, h0⟩ := pj_support z
    rw [← cnt, hM, ← pj_not]
    refine (pj_union (r := fun (x : X) (b : B2 W X Y Pt Val) => (pl x = π ∧ x ≤ a) ∧ ¬ (b.1.2 x = some y ↔ x = a))
      (fun b n => ?_) _).trans (Finset.sum_le_sum fun x _ => ?_)
    · rcases lt_or_gt_of_ne n with l | l
      · obtain ⟨x, e⟩ := WithTop.ne_top_iff_exists.1 l.ne_top
        exact ⟨x, ⟨(lk_hit e.symm).1, e ▸ l.le⟩, fun k => n (e.symm.trans (k.1 (lk_hit e.symm).2))⟩
      · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.1 l.ne_top
        exact ⟨x, ⟨(lk_hit h0).1, le_rfl⟩, fun k => l.not_ge (lk_le (lk_hit h0).1 (k.2 rfl))⟩
    · by_cases c : pl x = π ∧ x ≤ a
      · simp only [c, true_and, if_true]
        exact flip s x y _ fun b hb => ⟨fun k => le_antisymm c.2 ((pj_ne hb).1 ▸ lk_le c.1 k),
          fun k => (lk_hit ((pj_ne hb).1.trans k.symm)).2⟩
      · rw [pj_false fun b k => c k.1]
        simp only [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
        split_ifs <;> positivity
  set R : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := ∑ a, M a * Call s * PD fun D => a < lk pl D π y with hR
  have r : Bd R √κ := (bd_sq (Real.sqrt_nonneg _)).2 fun u => by
    rw [Real.sq_sqrt κ0, hR, LinearMap.sum_apply, ← cnt]
    simp only [Module.End.mul_apply]
    rw [o.norm_mix]
    refine le_trans (le_of_eq ((Fintype.sum_option _).trans ?_)) (Finset.sum_le_sum (f := fun x : X =>
      ‖M x (Call s (PD (fun D => (x : WithTop X) < lk pl D π y) u))‖ ^ 2) fun x _ => ?_)
    · refine (congrArg (· + _) (show ‖M ⊤ (Call s (PD (fun D => ⊤ < lk pl D π y) u))‖ ^ 2 = 0 by
        rw [show (PD fun D => ⊤ < lk pl D π y : S2 W X Y Pt Val →ₗ[ℂ] _) = 0 from pj_false fun b => not_top_lt]
        simp)).trans (zero_add _)
    · split_ifs with c c'
      · have := flip s x y False (v := PD (fun D => (x : WithTop X) < lk pl D π y) u) fun b hb =>
          iff_false_intro fun k => (pj_ne hb).1.not_ge (lk_le c k)
        rw [if_pos c'] at this
        exact (pow_le_pow_left₀ (norm_nonneg _) (pj_mono (fun b k n => n.1 (lk_hit k).2) _) 2).trans
          (this.trans (mul_le_mul_of_nonneg_left ((pj_proj _).le u) (by positivity)))
      · have := flip s x y False (v := PD (fun D => (x : WithTop X) < lk pl D π y) u) fun b hb =>
          iff_false_intro fun k => (pj_ne hb).1.not_ge (lk_le c k)
        rw [if_neg c', zero_mul] at this
        exact (pow_le_pow_left₀ (norm_nonneg _) (pj_mono (fun b k n => n.1 (lk_hit k).2) _) 2).trans
          (this.trans_eq (zero_mul _).symm)
      · rw [show M x = 0 from pj_false fun b k => c (lk_hit k).1]; simp
  have e : ∀ a, M a * (R + R†) = M a * Call s * (1 - M a) := fun a => by
    have e1 : M a * R = M a * Call s * PD fun D => a < lk pl D π y := by
      rw [hR, Finset.mul_sum, Finset.sum_eq_single a (fun a' _ ne => by
        rw [← mul_assoc, ← mul_assoc, o.orth _ _ ne.symm, zero_mul, zero_mul]) (by simp), ← mul_assoc, ← mul_assoc,
        (o.proj a).idem]
    have e2 : M a * R† = M a * Call s * PD fun D => lk pl D π y < a := by
      rw [show (PD fun D => lk pl D π y < a : S2 W X Y Pt Val →ₗ[ℂ] _) = ∑ a' ∈ univ.filter (· < a), M a' from
        ((pj_sum _ (p := fun a' (b : B2 W X Y Pt Val) => lk pl b.1.2 π y = a') fun _ _ _ _ _ a b => a.symm.trans b).trans
          (pj_congr fun b => by simp)).symm, hR, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [adj_mul, adj_mul, sym_adj (pj_proj _).sym, Call_sym, sym_adj (o.proj a').sym, ← mul_assoc, ← mul_assoc]
      split_ifs with c
      · rw [show M a * PD (fun D => a' < lk pl D π y) = M a from pj_mul_of fun b k => c.trans_eq k.symm]
      · rw [show M a * PD (fun D => a' < lk pl D π y) = 0 from (pj_mul _ _).trans (pj_false fun b k => c (k.2.trans_eq k.1)),
          zero_mul, zero_mul]
    rw [mul_add, e1, e2, ← mul_add]
    congr 1
    ext u b
    simp only [hM, LinearMap.add_apply, LinearMap.sub_apply, PiLp.add_apply, PiLp.sub_apply, pj_ap, Module.End.one_apply]
    rcases lt_trichotomy a (lk pl b.1.2 π y) with l | l | l
    · simp [l, l.not_gt, l.ne']
    · simp [l]
    · simp [l, l.not_gt, l.ne]
  have b1 := (o.sum_le univ _).trans ((bd_sq (by positivity)).1 (r.add (r.adj (Real.sqrt_nonneg _))) v)
  have b2 := (Finset.sum_le_sum fun a (_ : a ∈ univ) => a1 a).trans ((Finset.mul_sum _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left (o.sum_le univ v) κ0))
  rw [← two_mul, mul_pow, Real.sq_sqrt κ0] at b1
  refine le_trans (le_of_eq ?_) ((add_le_add b1 b2).trans_eq (by rw [hκ]; ring))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Module.End.mul_apply (M a) (R + R†), e, ← norm_neg ((1 - M a) _), ← map_neg, Module.End.mul_apply,
    Module.End.mul_apply, ← (o.proj a).split]
  congr 2
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, map_neg]
  show M a _ - Call s (M a v) = _
  abel

variable {Lab : Type}
/-- The value of the tree fixes all answers. -/
def Tr.Lists : Tr Pl X Y Lab → Prop
  | .ret _ => True
  | .ask _ _ k => (∀ a, (k a).Lists) ∧ ∀ a a' f f', (k a).eval f = (k a').eval f' → a = a'
/-- On every path the weights lam of the places asked sum to at most Λ. -/
def Tr.Wt (lam : Pl → ℝ) : Tr Pl X Y Lab → ℝ → Prop
  | .ret _, Λ => 0 ≤ Λ
  | .ask π _ k, Λ => ∀ a, (k a).Wt lam (Λ - lam π)
theorem Tr.Wt.nonneg {lam : Pl → ℝ} (l0 : ∀ π, 0 < lam π) {t : Tr Pl X Y Lab} : ∀ {Λ}, t.Wt lam Λ → 0 ≤ Λ := by
  induction t with
  | ret l => exact fun h => h
  | ask π y k ih => exact fun h => by linarith [ih ⊤ (h ⊤), l0 π]
theorem tree [Fintype Lab] {lam : Pl → ℝ} (l0 : ∀ π, 0 < lam π) (s : Finset X) (t : Tr Pl X Y Lab) :
    ∀ Λ, t.Lists → t.Wt lam Λ → ∀ v : S2 W X Y Pt Val,
    ∑ l, ‖PD (fun D => t.eval (lk pl D) = l) (Call s v) - Call s (PD (fun D => t.eval (lk pl D) = l) v)‖ ^ 2
      ≤ Λ * (10 / Fintype.card Y * ∑ b, (∑ x ∈ s, t.count (lk pl b.1.2) (pl x) / lam (pl x)) * ‖v b‖ ^ 2) := by
  induction t with
  | ret l0 =>
    intro Λ _ _ v
    refine le_of_eq ((Finset.sum_eq_zero fun l _ => ?_).trans (by simp [Tr.count]))
    rw [← Module.End.mul_apply, (Call_comm fun x _ => PD_Cx fun _ _ => Iff.rfl).eq]; simp
  | ask π y k ih =>
    intro Λ ls wt v
    have Λ0 := (wt ⊤).nonneg l0
    have lπ := l0 π
    set E : WithTop X → S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := fun a => PD fun D => lk pl D π y = a with hE
    set M : WithTop X → Lab → S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := fun a l => PD fun D => (k a).eval (lk pl D) = l
      with hM
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 10 / Fintype.card Y * ∑ b, (∑ x ∈ s, (k (lk pl b.1.2 π y)).count (lk pl b.1.2) (pl x) / lam (pl x))
      * ‖v b‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 10 * (s.filter fun x => pl x = π).card / Fintype.card Y * ‖v‖ ^ 2 := ⟨_, rfl⟩
    have ρ0 : 0 ≤ ρ := hρ ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => mul_nonneg
      (Finset.sum_nonneg fun x _ => div_nonneg (Nat.cast_nonneg _) (l0 _).le) (sq_nonneg _))
    have α0 : 0 ≤ α := by rw [hα]; positivity
    have t1 : ∑ i : WithTop X × Lab, ‖M i.1 i.2 (Call s (E i.1 v)) - Call s (M i.1 i.2 (E i.1 v))‖ ^ 2
        ≤ √((Λ - lam π) * ρ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun a _ => ih a _ (ls.1 a) (wt a) (E a v)).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, hρ]
      congr 2
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (lk pl b.1.2 π y) (fun a _ ne => by simp [hE, pj_ap, ne.symm]) (by simp)]
      simp [hE, pj_ap]
    have t2 : ∑ i : WithTop X × Lab, ‖M i.1 i.2 (E i.1 (Call s v) - Call s (E i.1 v))‖ ^ 2 ≤ √α ^ 2 := by
      rw [Real.sq_sqrt α0, Fintype.sum_prod_type, hα]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (look (pl := pl) s π y v)
      exact pj_parts (fun b : B2 W X Y Pt Val => (k a).eval (lk pl b.1.2)) (E a (Call s v) - Call s (E a v))
    have t := tri (univ : Finset Bool) (fun c (i : WithTop X × Lab) => if c then
      M i.1 i.2 (E i.1 (Call s v) - Call s (E i.1 v)) else M i.1 i.2 (Call s (E i.1 v)) - Call s (M i.1 i.2 (E i.1 v)))
      (fun c => if c then √α else √((Λ - lam π) * ρ)) (fun c _ => by split_ifs <;> positivity) fun c _ => by
        cases c
        · simpa only [Bool.false_eq_true, if_false] using t1
        · simpa only [if_true] using t2
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, map_sub, sub_add_sub_cancel] at t
    rw [Fintype.sum_prod_type_right] at t
    refine (Finset.sum_le_sum fun l _ => ?_).trans (t.trans ?_)
    · by_cases c : ∃ D : DB X Y, (Tr.ask π y k).eval (lk pl D) = l
      · obtain ⟨D, c⟩ := c
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a => ‖M a l (E a (Call s v)) - Call s (M a l (E a v))‖ ^ 2)
          (fun a _ => sq_nonneg _) (mem_univ (lk pl D π y)))
        rw [show (PD fun D => (Tr.ask π y k).eval (lk pl D) = l : S2 W X Y Pt Val →ₗ[ℂ] _)
          = M (lk pl D π y) l * E (lk pl D π y) from ((pj_mul _ _).trans (pj_congr fun b => ⟨fun z => by
            show (k (lk pl b.1.2 π y)).eval _ = l
            rw [show lk pl b.1.2 π y = _ from z.2]; exact z.1, fun z => by
              have := ls.2 _ _ _ _ (z.trans c.symm)
              exact ⟨this ▸ z, this⟩⟩)).symm]
        rfl
      · rw [show (PD fun D => (Tr.ask π y k).eval (lk pl D) = l : S2 W X Y Pt Val →ₗ[ℂ] _) = 0 from
          pj_false fun b z => c ⟨_, z⟩]
        simp only [LinearMap.zero_apply, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]; positivity
    · have e : 10 / Fintype.card Y * ∑ b, (∑ x ∈ s, (Tr.ask π y k).count (lk pl b.1.2) (pl x) / lam (pl x)) * ‖v b‖ ^ 2
          = α / lam π + ρ := by
        have c : ∑ x ∈ s, ((if π = pl x then 1 else 0 : ℕ) : ℝ) / lam (pl x) = (s.filter fun x => pl x = π).card / lam π := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by by_cases c : pl x = π <;> simp [c, eq_comm (a := π)]
        simp only [Tr.count, Nat.cast_add, add_div, Finset.sum_add_distrib, c, add_mul, ← Finset.mul_sum, mul_add]
        rw [hα, hρ, reg_norm]; ring
      rw [e, add_sq, Real.sq_sqrt α0, Real.sq_sqrt (by positivity), mul_assoc, ← Real.sqrt_mul α0]
      have g : √(α * ((Λ - lam π) * ρ)) ≤ (lam π * ρ + (Λ - lam π) * (α / lam π)) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
        have : α * ((Λ - lam π) * ρ) = lam π * ρ * ((Λ - lam π) * (α / lam π)) := by field_simp
        nlinarith [sq_nonneg (lam π * ρ - (Λ - lam π) * (α / lam π))]⟩
      have : lam π * (α / lam π) = α := by field_simp
      nlinarith
theorem tree_near [Fintype Lab] {lam : Pl → ℝ} (l0 : ∀ π, 0 < lam π) {s : Finset X} {k : ℕ} (hs : s.card ≤ k)
    {t : Tr Pl X Y Lab} {Λ : ℝ} (ls : t.Lists) (wt : t.Wt lam Λ) (few : ∀ D π, (t.count (lk pl D) π : ℝ) ≤ lam π) :
    Near (fun l => (PD fun D => t.eval (lk pl D) = l : S2 W X Y Pt Val →ₗ[ℂ] _)) (Call s) √(10 * Λ * k / Fintype.card Y) := by
  have Λ0 := wt.nonneg l0
  refine ⟨Real.sqrt_nonneg _, fun v => (tree l0 s t Λ ls wt v).trans ?_⟩
  rw [Real.sq_sqrt (by positivity), reg_norm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun b => (k : ℝ) * ‖v b‖ ^ 2)
    fun b _ => mul_le_mul_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => (div_le_one (l0 _)).2 (few _ _)).trans
      (by simpa using hs)) (sq_nonneg _)) (by positivity)) Λ0).trans_eq ?_
  rw [← Finset.mul_sum]; ring

/-- D without the cells of s. -/
def off (s : Finset X) (D : DB X Y) : DB X Y := fun x => if x ∈ s then none else D x
theorem off_upd {s : Finset X} {x : X} (h : x ∈ s) (D : DB X Y) (v : Option Y) : off s (Function.update D x v) = off s D :=
  funext fun z => by
    unfold off; split_ifs with c
    exacts [rfl, Function.update_of_ne (fun e : z = x => c (e ▸ h)) _ _]
theorem nfill_off (s : Finset X) (D : DB X Y) : nfill (off s D) ≤ nfill D ∧ nfill D ≤ nfill (off s D) + s.card := by
  refine ⟨Finset.card_le_card fun x h => ?_, le_trans (Finset.card_le_card fun x h => ?_) (Finset.card_union_le _ _)⟩
  all_goals by_cases c : x ∈ s <;> simp_all [off]
theorem rep_call {s : Finset X} {k j : ℕ} (hs : s.card ≤ k) {v : S2 W X Y Pt Val}
    (h : ∀ b, v b ≠ 0 → nfill (off s b.1.2) ≤ j ∧ ¬ Rep b.1.2) :
    ‖PD Rep (Call s v)‖ ^ 2 ≤ 2 * k * (j + 2 * k) / Fintype.card Y * ‖v‖ ^ 2 := by
  have k1 : (s.card : ℝ) ≤ k := by exact_mod_cast hs
  have fx := pj_fix_iff.1 ((LinearMap.congr_fun (Call_comm (s := s) fun x hx => PD_Cx
    (q := fun D => nfill (off s D) ≤ j ∧ ¬ Rep (off s D)) fun D v => by rw [off_upd hx]).eq v).trans
    (congrArg (Call s) (pj_fix_iff.2 fun b hb => ⟨(h b hb).1, fun ⟨x, x', ne, a, e⟩ => (h b hb).2 ⟨x, x', ne, by
      by_cases c : x ∈ s <;> by_cases c' : x' ∈ s <;> simp_all [off]⟩⟩)))
  have a1 : ∀ x ∈ s, ‖PD (fun D => nfill (off s D) ≤ j ∧ D x ≠ none ∧ ∃ z, off s D z = D x) (Call s v)‖ ^ 2
      ≤ 2 * j / Fintype.card Y * ‖v‖ ^ 2 := fun x hx => by
    have g := call_grow (q := fun D => nfill (off s D) ≤ j ∧ D x ≠ none ∧ ∃ z, off s D z = D x) {x} s
      (fun z hz n D v => by rw [off_upd hz, Function.update_of_ne fun e => n (mem_singleton.2 e.symm)])
      (fun z hz v => (cell_thin (m := j) (fun D c => mem_singleton.1 hz ▸ c.2.1) (fun D => by
        obtain rfl := mem_singleton.1 hz
        by_cases c : nfill (off s D) ≤ j
        · refine le_trans (Finset.card_le_card_of_injOn some (fun y m => ?_) (Option.some_injective _).injOn)
            ((Finset.card_image_le (f := off s D)).trans c)
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_image, Set.mem_image, off_upd hx,
            Function.update_self] at m ⊢
          exact m.2.2.imp fun z e => ⟨by simp [e], e⟩
        · simp [off_upd hx, c]) v).1) v
    rw [pj_zero (v := v) fun b hb ⟨_, n, z, e⟩ => (h b hb).2 ⟨x, z, fun c => by simp_all [off], n, by
      by_cases c : z ∈ s <;> simp_all [off]⟩, zero_add, inter_singleton_of_mem hx, card_singleton] at g
    refine (pow_le_pow_left₀ (norm_nonneg _) g 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; simp
  have a2 : ∀ x x', x' < x → ‖PD (fun D => D x ≠ none ∧ D x = D x') (Call s v)‖ ^ 2 ≤ 8 / Fintype.card Y * ‖v‖ ^ 2 :=
    fun x x' l => by
    have g := call_grow (q := fun D => D x ≠ none ∧ D x = D x') {x, x'} s
      (fun z hz n D v => by
        simp only [mem_insert, mem_singleton, not_or] at n
        rw [Function.update_of_ne (Ne.symm n.1), Function.update_of_ne (Ne.symm n.2)])
      (fun z hz v => (cell_thin (m := 1) (fun D c => by
        rcases mem_insert.1 hz with e | e
        · exact e ▸ c.1
        · rw [mem_singleton.1 e, ← c.2]; exact c.1) (fun D => Finset.card_le_one.2 fun y m y' m' => by
        rcases mem_insert.1 hz with e | e
        · simp only [e, mem_filter, Function.update_self, Function.update_of_ne l.ne] at m m'
          exact Option.some_injective _ (m.2.2.trans m'.2.2.symm)
        · simp only [mem_singleton.1 e, mem_filter, Function.update_self, Function.update_of_ne l.ne'] at m m'
          exact Option.some_injective _ (m.2.2.symm.trans m'.2.2)) v).1) v
    rw [pj_zero (v := v) fun b hb c => (h b hb).2 ⟨x, x', l.ne', c⟩, zero_add] at g
    have c : ((s ∩ {x, x'}).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card inter_subset_right).trans Finset.card_le_two
    refine (pow_le_pow_left₀ (norm_nonneg _) (g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c
      (Real.sqrt_nonneg _)) (norm_nonneg _))) 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have half : ∑ x : s, ∑ x' : s, (if x'.1 < x.1 then 1 else 0 : ℝ) ≤ k ^ 2 / 2 := by
    have e : ∑ x : s, ∑ x' : s, (if x'.1 < x.1 then 1 else 0 : ℝ) = ∑ x : s, ∑ x' : s, (if x.1 < x'.1 then 1 else 0 : ℝ) :=
      Finset.sum_comm
    have b : ∑ x : s, ∑ x' : s, ((if x'.1 < x.1 then 1 else 0 : ℝ) + if x.1 < x'.1 then 1 else 0) ≤ ∑ x : s, ∑ x' : s, 1 :=
      Finset.sum_le_sum fun (x : s) _ => Finset.sum_le_sum fun (x' : s) _ => by
        split_ifs with a b
        exacts [absurd a b.not_gt, by norm_num, by norm_num, by norm_num]
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at b
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg _) k1]
  refine (pj_le_or' (q := fun b : B2 W X Y Pt Val => ∃ x : s, nfill (off s b.1.2) ≤ j ∧ b.1.2 x.1 ≠ none ∧ ∃ z, off s b.1.2 z = b.1.2 x.1)
    (r := fun b => ∃ x : s, ∃ x' : s, x'.1 < x.1 ∧ b.1.2 x.1 ≠ none ∧ b.1.2 x.1 = b.1.2 x'.1) _
    fun b hb ⟨x, x', ne, a, e⟩ => ?_).trans ((add_le_add ((pj_union (fun b c => c) _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun (x : s) _ => a1 x.1 x.2)) ((pj_union (fun b c => c) _).trans (Finset.sum_le_sum
        (g := fun x : s => ∑ x' : s, (if x'.1 < x.1 then 1 else 0 : ℝ) * (8 / Fintype.card Y * ‖v‖ ^ 2)) fun x _ =>
        (pj_union (fun b c => c) _).trans (Finset.sum_le_sum fun x' _ => ?_)))).trans ?_)
  · have u := fx b hb
    by_cases c : x ∈ s <;> by_cases c' : x' ∈ s
    · rcases lt_or_gt_of_ne ne with l | l
      exacts [Or.inr ⟨⟨x', c'⟩, ⟨x, c⟩, l, e ▸ a, e.symm⟩, Or.inr ⟨⟨x, c⟩, ⟨x', c'⟩, l, a, e⟩]
    · exact Or.inl ⟨⟨x, c⟩, u.1, a, x', (if_neg c').trans e.symm⟩
    · exact Or.inl ⟨⟨x', c'⟩, u.1, e ▸ a, x, (if_neg c).trans e⟩
    · exact absurd ⟨x, x', ne, by simpa [off, c, c'] using ⟨a, e⟩⟩ u.2
  · split_ifs with c
    · simpa only [c, true_and, one_mul] using a2 x x' c
    · rw [pj_false fun b k => c k.1]; simp
  · simp only [← Finset.sum_mul, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right k1 (by positivity))
      (mul_le_mul_of_nonneg_right half (by positivity))).trans_eq (by ring)

end QueryEngine
