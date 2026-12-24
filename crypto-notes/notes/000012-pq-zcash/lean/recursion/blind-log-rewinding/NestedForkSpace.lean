import BlindLogExtraction
open Finset Classical
namespace Blind
set_option autoImplicit false
/-! The three families of forks of `blind` exist on one nested product space. -/
section
variable {R R' Z Z' D : Type} [Fintype R] [Fintype R'] [Fintype Z] [Fintype Z'] [Fintype D] {L : ℕ}

noncomputable def Fork.comap {pr : R → ℝ} (F : Fork pr Z D L) (e : R' ≃ R) (pr' : R' → ℝ)
    (h : ∀ r, pr' r = pr (e r)) (g : Z → Z') : Fork pr' Z' D L where
  thr r := F.thr (e r)
  ctx r := g (F.ctx (e r))
  run r := F.run (e r)
  tape r := F.tape (e r)
  q := F.q
  nu z' := ∑ z, if g z = z' then F.nu z else 0
  mu := F.mu
  q0 := F.q0
  nu0 z' := Finset.sum_nonneg fun z _ => by split_ifs; exacts [F.nu0 z, le_rfl]
  nu1 := by rw [Finset.sum_comm]; simpa using F.nu1
  mu0 := F.mu0
  mu1 := F.mu1
  law f := by
    have a := F.law fun z => f (g z)
    rw [← e.sum_comp] at a
    simp only [h]
    rw [a]; congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [ite_mul]

noncomputable def tw {C : Type} [Fintype C] (L : ℕ) (p : D → ℝ) (ev : C → D → Prop)
    (T : C → Fin L → D) : ℝ := ∏ c, ∏ i, (if ev c (T c i) then p (T c i) else 0) / mass p (ev c)

theorem tw0 {C : Type} [Fintype C] (L : ℕ) (p : D → ℝ) (ev : C → D → Prop) (p0 : ∀ d, 0 ≤ p d)
    (pos : ∀ c, 0 < mass p (ev c)) (T : C → Fin L → D) : 0 ≤ tw L p ev T :=
  Finset.prod_nonneg fun c _ => Finset.prod_nonneg fun i _ =>
    div_nonneg (by split_ifs <;> simp [p0]) (pos c).le

theorem tw1 {C : Type} [Fintype C] [DecidableEq C] (L : ℕ) (p : D → ℝ) (ev : C → D → Prop)
    (pos : ∀ c, 0 < mass p (ev c)) : ∑ T, tw L p ev T = 1 := by
  have m1 : ∀ c, ∑ d, (if ev c d then p d else 0) / mass p (ev c) = 1 := fun c => by
    rw [← Finset.sum_div]; exact div_self (pos c).ne'
  have hw : ∀ c, ∑ t : Fin L → D, ∏ i, (if ev c (t i) then p (t i) else 0) / mass p (ev c) = 1 :=
    fun c => by
      have := Ex_pi (fun d => (if ev c d then p d else 0) / mass p (ev c)) L (fun _ => 1)
      rw [Ex_const _ (m1 c)] at this
      simpa using this
  unfold tw
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
    (fun c (t : Fin L → D) => ∏ i, (if ev c (t i) then p (t i) else 0) / mass p (ev c))]
  simp only [hw, Finset.prod_const_one]

theorem jobFork {E A Y : Type} [Fintype E] [Fintype A] [Fintype Y] (L' : ℕ) (pE : E → ℝ)
    (E0 : ∀ e, 0 ≤ pE e) (evG : A → E → Prop) (posG : ∀ a, 0 < mass pE (evG a)) (a : A)
    (g : ({b // b ≠ a} → Fin L' → E) → Y) :
    ∃ G : Fork (fun r : E × (A → Fin L' → E) => pE r.1 * tw L' pE evG r.2) Y E L', ∀ r,
        (G.thr r ↔ evG a r.1) ∧ G.ctx r = g (fun b => r.2 b.1) ∧ G.run r = r.1 ∧
        G.tape r = List.ofFn (r.2 a) ∧ G.q = mass pE (evG a) := by
  let e : E × (A → Fin L' → E) ≃ ({b // b ≠ a} → Fin L' → E) × E × (Unit → Fin L' → E) :=
      { toFun := fun r => (fun b => r.2 b.1, r.1, fun _ => r.2 a)
        invFun := fun x => (x.2.1, fun b => if h : b = a then x.2.2 () else x.1 ⟨b, h⟩)
        left_inv := fun r => by
          refine Prod.ext rfl (funext fun b => ?_)
          by_cases h : b = a <;> simp [h]
        right_inv := fun x => by
          refine Prod.ext (funext fun b => ?_) (Prod.ext rfl (funext fun _ => ?_))
          · simp [b.2]
          · simp }
  let F0 := Fork.ofEvent (C := Unit) L' (tw L' pE fun b : {b // b ≠ a} => evG b.1) pE
      (fun _ => evG a) (tw0 L' pE _ E0 fun b => posG b.1) (tw1 L' pE _ fun b => posG b.1) E0
      (fun _ => posG a) ()
  refine ⟨@Fork.comap _ _ _ _ _ (_) _ _ _ _ _ _ F0 e _ (fun r => ?_) g, fun r => ⟨Iff.rfl, rfl, rfl, rfl, rfl⟩⟩
  simp only [e, Equiv.coe_fn_mk, tw, Fintype.prod_unique]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]; ring

theorem coinFork {E Z : Type} [Fintype E] [Fintype Z] (pE : E → ℝ) (E0 : ∀ e, 0 ≤ pE e)
    (nu : Z → ℝ) (n0 : ∀ z, 0 ≤ nu z) (n1 : ∑ z, nu z = 1) (ev : E → Prop) (pos : 0 < mass pE ev) :
    ∃ H : Fork (fun r : E × Z => pE r.1 * nu r.2) Z E 0, ∀ r,
        (H.thr r ↔ ev r.1) ∧ H.ctx r = r.2 ∧ H.run r = r.1 ∧ H.q = mass pE ev := by
  let e : E × Z ≃ Z × E × (Unit → Fin 0 → E) :=
      { toFun := fun r => (r.2, r.1, fun _ i => i.elim0)
        invFun := fun x => (x.2.1, x.1)
        left_inv := fun r => rfl
        right_inv := fun x => Prod.ext rfl (Prod.ext rfl (funext fun _ => funext fun i => i.elim0)) }
  let F0 := Fork.ofEvent (C := Unit) 0 nu pE (fun _ => ev) n0 n1 E0 (fun _ => pos) ()
  refine ⟨@Fork.comap _ _ _ _ _ (_) _ _ _ _ _ _ F0 e _ (fun r => ?_) id, fun r => ⟨Iff.rfl, rfl, rfl, rfl⟩⟩
  simp [e, mul_comm]
end

/-- D: runs of M; E = run with its line tapes; R = E with one tape of probes a job. Line and coin
forks see all probe tapes, a job sees any function of the other jobs' tapes. -/
theorem nested {D C A Bd Y : Type} [Fintype D] [Fintype C] [Fintype A] [Fintype Bd] [Fintype Y]
    (L L' : ℕ) (p : D → ℝ) (p0 : ∀ d, 0 ≤ p d) (p1 : ∑ d, p d = 1)
    (evF : C → D → Prop) (posF : ∀ c, 0 < mass p (evF c))
    (pE : D × (C → Fin L → D) → ℝ) (hE : pE = fun e => p e.1 * tw L p evF e.2)
    (evG : A → D × (C → Fin L → D) → Prop) (posG : ∀ a, 0 < mass pE (evG a))
    (evH : Bd → D × (C → Fin L → D) → Prop) (posH : ∀ a, 0 < mass pE (evH a))
    (g : ∀ a : A, ({b // b ≠ a} → Fin L' → D × (C → Fin L → D)) → Y)
    (pr : (D × (C → Fin L → D)) × (A → Fin L' → D × (C → Fin L → D)) → ℝ)
    (hpr : pr = fun r => pE r.1 * tw L' pE evG r.2) :
      (∀ r, 0 ≤ pr r) ∧ ∑ r, pr r = 1 ∧
      (∃ F : C → Fork pr (A → Fin L' → D × (C → Fin L → D)) D L, ∀ c r,
        ((F c).thr r ↔ evF c r.1.1) ∧ (F c).ctx r = r.2 ∧ (F c).run r = r.1.1 ∧
        (F c).tape r = List.ofFn (r.1.2 c) ∧ (F c).q = mass p (evF c) ∧
        (F c).mu = fun d => (if evF c d then p d else 0) / mass p (evF c)) ∧
      (∃ G : A → Fork pr Y (D × (C → Fin L → D)) L', ∀ a r,
        ((G a).thr r ↔ evG a r.1) ∧ (G a).ctx r = g a (fun b => r.2 b.1) ∧ (G a).run r = r.1 ∧
        (G a).tape r = List.ofFn (r.2 a) ∧ (G a).q = mass pE (evG a)) ∧
      (∃ H : Bd → Fork pr (A → Fin L' → D × (C → Fin L → D)) (D × (C → Fin L → D)) 0, ∀ a r,
        ((H a).thr r ↔ evH a r.1) ∧ (H a).ctx r = r.2 ∧ (H a).run r = r.1 ∧
        (H a).q = mass pE (evH a)) := by
  subst hpr
  have E0 : ∀ e, 0 ≤ pE e := fun e => by rw [hE]; exact mul_nonneg (p0 _) (tw0 L p evF p0 posF _)
  have E1 : ∑ e, pE e = 1 := by
    rw [hE, Fintype.sum_prod_type]; simp only [← Finset.mul_sum, tw1 L p evF posF, mul_one, p1]
  have G0 := tw0 L' pE evG E0 posG
  have G1 := tw1 L' pE evG posG
  refine ⟨fun r => mul_nonneg (E0 _) (G0 _), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, G1, mul_one, E1]
  · refine ⟨fun c => (Fork.ofEvent L (tw L' pE evG) p evF G0 G1 p0 posF c).comap
      (Equiv.prodComm _ _) _ (fun r => ?_) id, fun c r => ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have : pE r.1 = p r.1.1 * tw L p evF r.1.2 := by rw [hE]
    rw [this]; show _ = tw L' pE evG r.2 * p r.1.1 * tw L p evF r.1.2; ring
  · choose G hG using fun a => jobFork L' pE E0 evG posG a (g a)
    exact ⟨G, hG⟩
  · choose H hH using fun a => coinFork pE E0 _ G0 G1 (evH a) (posH a)
    exact ⟨H, hH⟩

theorem pay_nonneg {D : Type} (New : List D → D → Prop) (c : D → ℝ) (hc : ∀ d, 0 ≤ c d) (d : D)
    (pre l : List D) : 0 ≤ pay New c d pre l := by
  induction l generalizing pre with
  | nil => simp [pay]
  | cons h t ih => have := ih (h :: pre); have := hc h; simp only [pay]; split_ifs <;> linarith

#print axioms nested
end Blind
