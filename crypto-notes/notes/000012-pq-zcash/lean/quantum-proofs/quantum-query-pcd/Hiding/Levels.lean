import Hiding.LevelChain
import Hiding.Good
/-! The honest world against the world with round cells and Hid programmed. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Lv
variable {M M' : Type} [Fintype M] [Fintype M'] {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (r : X × Θ) {n : ℕ}
lemma lev_mm (t g) (e : M' → M) (α : M' → ℂ) (u : Zk.St C Cu Y M) : (S.lev t).op r g (mm e α u) = mm e α ((S.lev t).op r g u) := by
  have : ∀ w v n P (u : Zk.St C Cu Y M), S.prog w v n P (mm e α u) = mm (Prod.map e id) (fun x => α x.1) (S.prog w v n P u) :=
    fun w v n P u => funext fun x => by simp only [Zk.prog, act, ten, mm, Prod.map, id]; ring
  simp only [Zk.lev, Zk.levOp, S.calls_mm, this]
  funext x; simp only [slice, mm, Pi.smul_apply, smul_eq_mul, Prod.map, id]; ring
lemma lev_sub (t g) (u v : Zk.St C Cu Y M) : (S.lev t).op r g (u - v) = (S.lev t).op r g u - (S.lev t).op r g v := by
  have : ∀ w v n P (u u' : Zk.St C Cu Y M), S.prog w v n P (u - u') = S.prog w v n P u - S.prog w v n P u' :=
    fun w v n P u u' => funext fun x => by simp only [Zk.prog, act, ten, Pi.sub_apply]; ring
  simp only [Zk.lev, Zk.levOp, S.calls_sub, this]
  funext x; simp only [slice, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
lemma sum_lev (V : S.Rec → Zk.St C Cu Y (M × Sp Cu Y)) :
    ∑ g : S.Rec × Sp Cu Y, nn (amp (Non × Ω1 × Ω2) • slice g.2 (V g.1)) = (Fintype.card (Non × Ω1 × Ω2) : ℝ)⁻¹ * ∑ g, nn (V g) := by
  rw [Fintype.sum_prod_type, mul_sum]
  simp only [nn_smul, ← mul_sum, sum_slice, amp_sq]
lemma cpos : (0 : ℝ) < Fintype.card (Non × Ω1 × Ω2) := by exact_mod_cast Fintype.card_pos
lemma lev_con {t} (l : S.l ≤ t) (u : Zk.St C Cu Y M) : ∑ g, nn ((S.lev t).op r g u) ≤ nn u := by
  refine (sum_lev S fun g => S.levOp t r g u).trans_le ?_
  rw [inv_mul_le_iff₀ cpos]
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (norm S r t (fun _ => True) (fun _ => True) u)
  rw [Zk.levOp, ccongr S (Q' := S.has (S.dat r g) g.2.2.2.1 g.1 (¬ S.lv t g.2.2.2.1 ·)) fun f => ⟨fun x => x.2, fun x => ⟨fun i c => by
    have := i.2; omega, x⟩⟩, has_prog S _ _ _ fun k x => x, cc, Zk.prog, nn_act, nn_ten', nn_spare, cw, if_pos (by simp [canon]), mul_comm]
  congr 2
  exact ccongr S (fun f => ⟨fun x => ⟨fun i _ => x.2 i (by have := i.2; omega), fun k c => x.1 k c.2⟩, fun x => ⟨fun k c => x.2 k ⟨trivial, c⟩,
    fun i _ => x.1 i trivial⟩⟩) _
lemma lv0 (v k) : ¬ S.lv 0 v k := by simp [Zk.lv]
lemma lev_zero (g z) (u : Zk.St C Cu Y M) : (S.lev 0).op r (g, z) u = unif z • S.real.op r g u := by
  have e : S.cells (S.dat r g) g.2.2.2.1 g.1 (S.lv 0 g.2.2.2.1) = ∅ := by simp [Zk.cells, lv0]
  have p : ∀ u : Zk.St C Cu Y M, S.prog (S.dat r g) g.2.2.2.1 g.1 (S.lv 0 g.2.2.2.1) u = ten u fun _ => unif := fun u => by
    rw [Zk.prog, e]; funext x; simp [act, ten, Zk.spare, cut, lv0, exch, Function.Involutive.toPerm]
  simp only [Zk.lev, Zk.levOp, Zk.real, p, cten, cc]
  rw [ccongr S (Q' := fun f => S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) f ∧ S.has (S.dat r g) g.2.2.2.1 g.1 (fun _ => True) f)
    fun f => ⟨fun x => ⟨fun i _ => (Nat.eq_zero_or_pos i.1).elim (fun c => x.2 i c.le) (x.1.1 i), fun k _ => x.1.2 k (lv0 S _ k)⟩,
      fun x => ⟨⟨fun i _ => x.1 i trivial, fun k _ => x.2 k trivial⟩, fun i _ => x.1 i trivial⟩⟩]
  funext x; simp only [slice, ten, Pi.smul_apply, smul_eq_mul]; ring
def ind {R : Type} (rq : M → R) (r : R) : M → ℂ := fun m => if rq m = r then 1 else 0
lemma nn_br {R Pf : Type} [Fintype R] [Fintype Pf] (rq : M → R) (r) (p : Pf) (u : Zk.St C Cu Y M) :
    nn (branch rq r p u) = nn (mm id (ind rq r) u) := by
  rw [cut_rq]; congr 1; funext x; simp [mm, cut, ind]
lemma sum_ind {R : Type} [Fintype R] (rq : M → R) (u : Zk.St C Cu Y M) : ∑ r, nn (mm id (ind rq r) u) = nn u := by
  rw [← cut_fibres (fun x => rq x.2.2) u]; congr 1; funext r; congr 1; funext x; simp [mm, cut, ind]
lemma lev_br {R Q : Type} [Fintype Q] (t g) (rq : M → R) (r' : R) (p : Q) (u : Zk.St C Cu Y M) :
    (S.lev t).op r g (branch rq r' p u) = branch rq r' p ((S.lev t).op r g u) :=
  lev_mm S r t g Prod.fst (fun m => if m.2 = p ∧ rq m.1 = r' then 1 else 0) u
lemma diff_br {R Q : Type} [Fintype R] [Fintype Q] (t) (g : S.Rec × Sp Cu Y) (rq : M → R) (r' : R) (p : Q) (u : Zk.St C Cu Y M) :
    nn ((S.lev 0).op r g (branch rq r' p u) - (S.lev t).op r g (branch rq r' p u)) =
      nn (amp (Non × Ω1 × Ω2) • slice g.2 (S.levOp 0 r g.1 (mm id (ind rq r') u) - S.levOp t r g.1 (mm id (ind rq r') u))) := by
  have a := lev_br S r 0 g rq r' p u
  have b := lev_br S r t g rq r' p u
  have c := lev_mm S r 0 g id (ind rq r') u
  have d := lev_mm S r t g id (ind rq r') u
  rw [a, b, ← branch_sub, nn_br]
  congr 1
  funext x
  have := congrFun c x
  have := congrFun d x
  simp only [Zk.lev, mm, slice, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub] at *
  simp only [*]
def Rel (M : Type) [Fintype M] (Γ : Type) [Fintype Γ] (Γ' : Type) [Fintype Γ'] (j _i : ℕ) (δ : ℝ) (x : Γ → Zk.St C Cu Y M) (y : Γ' → Zk.St C Cu Y M) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (e : Γ' ≃ Γ × Z) (s : Z → ℂ), nn s = 1 ∧ nf (fun γ => s (e γ).2 • x (e γ).1 - y γ) ≤ δ ∧
    (∀ γ, Sm S.π none j (x γ)) ∧ ∑ γ, nn (x γ) ≤ 1
lemma spread {Γ Γ' Z : Type} [Fintype Γ] [Fintype Γ'] [Fintype Z] (e : Γ' ≃ Γ × Z) {s : Z → ℂ} (h : nn s = 1) (ψ : Γ → ℝ) :
    ∑ γ, ‖s (e γ).2‖ ^ 2 * ψ (e γ).1 = ∑ γ, ψ γ := by
  rw [Equiv.sum_comp e fun x => ‖s x.2‖ ^ 2 * ψ x.1, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => by simp only []; rw [← sum_mul, show ∑ z, ‖s z‖ ^ 2 = 1 from h, one_mul]
end Lv
open Lv in
theorem Zk.far_levels {M : Type} [Fintype M] {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {n : ℕ}
    (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) :
    S.far S.real (S.lev (S.l + S.height)) P m0 ≤ P.asks * (4 * (S.l + S.height : ℕ) * √(n * η)) := by
  have p0 : Nonempty (Pf Y D Dig Non m) := ⟨S.L.pf (fun _ => S.L.d0) S.L.n0 0⟩
  have := simulate (W := S.real) (W' := S.lev (S.l + S.height)) (n := n) (N := P.asks) (w := S.w) (c := 0) (d := 4 * (S.l + S.height : ℕ) * √(n * η))
    (Rel S) (fun {M Γ Γ' _ _ _ j i δ x y} ⟨Z, _, e, s, s1, h, _⟩ E => by
      refine le_trans (le_of_eq ?_) ((gap_le _ _ fun x => E x.2.2).trans h)
      have : ∀ {I : Type} (E : I → Prop) (α : ℂ) (v : I → ℂ), cut E (α • v) = α • cut E v := fun E α v => funext fun x => by simp [cut]
      simp only [this, nn_smul]
      rw [spread e s1 fun γ => nn (cut (fun i => E i.2.2 ↔ True) (x γ)), spread e s1 fun γ => nn (cut (fun i => E i.2.2 ↔ False) (x γ))])
    (fun ⟨Z, _, e, s, s1, h, sm, n1⟩ rd iso wt l _ => ⟨Z, _, e, s, s1, by
      rw [zero_mul, add_zero]; exact (nf_le fun γ => by rw [← mulVec_smul, ← mulVec_sub, S.π.nn_hat iso]).trans h,
      fun γ => (sm γ).hat rd wt (l.trans room), by simpa only [S.π.nn_hat iso] using n1⟩)
    (fun {M Γ Γ' _ _ _ j i δ x y} rq ⟨Z, _, e, s, s1, h, sm, n1⟩ l _ => ⟨Z × Sp Cu Y, inferInstance,
      { toFun := fun γ => (((e γ.1).1, γ.2.1, γ.2.2.1), (e γ.1).2, γ.2.2.2)
        invFun := fun γ => (e.symm (γ.1.1, γ.2.1), γ.1.2.1, γ.1.2.2, γ.2.2)
        left_inv := fun γ => by simp; rfl
        right_inv := fun γ => by simp }, fun z => s z.1 * unif z.2, by
        simp only [nn, Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum]
        rw [show ∑ z : Sp Cu Y, ‖unif z‖ ^ 2 = 1 from nn_unif]; simpa [nn] using s1, ?_, fun γ => ?_, ?_⟩) P
    (Γ := Unit) (Γ' := Unit) (j := 0) (i := 0) (δ := 0) (x := fun _ => S.start m0) (y := fun _ => S.start m0)
    ⟨Unit, inferInstance, (Equiv.prodPUnit _).symm, fun _ => 1, by simp [nn], by simp [nf, nn], fun _ => S.start_sm m0, by simp [S.start_nn]⟩
    (by omega) (by omega)
  · simpa [Zk.far] using this
  · set t := S.l + S.height
    let pf := fun γ : Γ' × (X × Θ) × (S.lev t).G => (S.lev t).pf γ.2.1 γ.2.2
    have a : nf (fun γ : Γ' × (X × Θ) × (S.lev t).G => (S.lev t).op γ.2.1 γ.2.2 (branch rq γ.2.1 (pf γ) (s (e γ.1).2 • x (e γ.1).1 - y γ.1))) ≤ δ := by
      refine le_trans (Real.sqrt_le_sqrt ?_) h
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun γ _ => ?_
      rw [Fintype.sum_prod_type, ← sum_ind rq]
      refine sum_le_sum fun r _ => le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (lev_con S r (Nat.le_add_right S.l S.height) _)
      beta_reduce
      rw [lev_br, nn_br, lev_mm]
    have b : nf (fun γ : Γ' × (X × Θ) × (S.lev t).G => s (e γ.1).2 • ((S.lev 0).op γ.2.1 γ.2.2 (branch rq γ.2.1 (pf γ) (x (e γ.1).1)) -
        (S.lev t).op γ.2.1 γ.2.2 (branch rq γ.2.1 (pf γ) (x (e γ.1).1)))) ≤ 4 * (t : ℕ) * √(n * η) := by
      refine nf_le_of_sq (by positivity) ?_
      rw [Fintype.sum_prod_type]
      simp only [nn_smul, ← mul_sum]
      have k : ∀ γ, ∑ g : (X × Θ) × (S.lev t).G, nn ((S.lev 0).op g.1 g.2 (branch rq g.1 ((S.lev t).pf g.1 g.2) (x γ)) -
          (S.lev t).op g.1 g.2 (branch rq g.1 ((S.lev t).pf g.1 g.2) (x γ))) ≤ (4 * (t : ℕ) * √(n * η)) ^ 2 * nn (x γ) := fun γ => by
        rw [Fintype.sum_prod_type, ← sum_ind rq, mul_sum]
        refine sum_le_sum fun r _ => ?_
        have c := sq_le_of_nf (Lv.chain S r (u := mm id (ind rq r) (x γ)) ((sm γ).mem id (ind rq r)) l room η0 t)
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (nn0 _)), mul_left_comm, ← inv_mul_le_iff₀ cpos, ← sum_lev] at c
        refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (c.trans_eq (by ring))
        exact diff_br S r t g rq r _ _
      refine (sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (k _) (by positivity)).trans ?_
      rw [spread e s1 fun γ => _ * nn (x γ), ← mul_sum]
      exact mul_le_of_le_one_right (by positivity) n1
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans (add_le_add a b))
    congr 1; funext ⟨γ, r, g, z⟩
    have sm : ∀ (α : ℂ) (p : Pf Y D Dig Non m) (u : Zk.St C Cu Y M), (S.lev t).op r (g, z) (branch rq r p (α • u)) = α • (S.lev t).op r (g, z) (branch rq r p u) :=
      fun α p u => (congrArg _ (funext fun x => by simp [branch, mm])).trans (lev_mm S r t (g, z) id (fun _ => α) (branch rq r p u))
    have q := lev_sub S r t (g, z) (branch rq r (pf (γ, r, g, z)) (s (e γ).2 • x (e γ).1)) (branch rq r (pf (γ, r, g, z)) (y γ))
    rw [sm] at q
    simp only [branch_sub, q, lev_zero, Equiv.coe_fn_mk, smul_sub, mul_smul]
    rw [sub_add_sub_cancel']
    rfl
  · have := (sm_pre S γ.2.1 ((sm γ.1).branch rq γ.2.1 (S.real.pf γ.2.1 γ.2.2)) (l.trans room) 0 (fun _ => True) (fun _ => True) γ.2.2).mem id
      fun _ => amp (Non × Ω1 × Ω2)
    rw [ccongr S (Q := pre S γ.2.1 0 (fun _ => True) (fun _ => True) γ.2.2) (Q' := fun f => S.told γ.2.1 γ.2.2.2.1 γ.2.2.2.2.2.1 γ.2.2.2.2.2.2 (fun _ => True) f ∧
      S.has (S.dat γ.2.1 γ.2.2) γ.2.2.2.2.2.1 γ.2.2.1 (fun _ => True) f) fun f => and_congr_right fun _ => forall_congr' fun k => by simp [lv0]] at this
    exact Sm.mono this (by unfold Zk.w; omega)
  · simpa only [Fintype.sum_prod_type, S.good_real.ask] using n1
end QueryPcd
