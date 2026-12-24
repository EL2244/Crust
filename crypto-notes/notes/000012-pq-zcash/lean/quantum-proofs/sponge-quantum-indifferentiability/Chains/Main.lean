import Chains.IdealWorld
import Chains.Plan
import Indifferentiability.Main
/-! The summation: Theorem 25. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
variable {W : Type} [Fintype W] {J : ℕ}
theorem addF_inj {N : Type} (f : c.Inp → R × C) {j : ℕ} (on : W → Bool) (str : W → Fin (j + 1) → c.Inp) :
    Function.Injective fun x : Regs W R C J × N => (addF f on str x.1, x.2) := fun _ _ h =>
  Prod.ext (reg_inj (g := fun w i => if h : on w ∧ i < j + 1 then f (str w ⟨i, h.2⟩) else 0) (Prod.mk.inj h).1) (Prod.mk.inj h).2
section run
variable {N : Type} [Fintype N] (f : c.Inp → R × C) {P : (W → Option X) → Matrix (Regs W R C J × N) (Regs W R C J × N) ℂ} (u : ∀ ad, UniM (P ad))
include u
theorem mat_nm (q : Query c W J) (ψ : Regs W R C J × N → ℂ) : nm (q.mat f P *ᵥ ψ) = nm ψ := by
  refine (uni_gram ?_).nm fun _ _ => trivial
  cases q
  exacts [u _, QueryEngine.pm_uni (addF_inj f _ _)]
theorem out_nm (A : Dist c W R J) (m : N) : nm (A.out f P m) = 1 := by
  have k : ∀ l, (∀ s ∈ l, UniM s.2) → ∀ ψ, nm (run f P l ψ) = nm ψ := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons s l ih =>
      intro h ψ
      rw [run, ih fun s a => h s (List.mem_cons_of_mem _ a), (lft_gram (h s List.mem_cons_self)).nm fun _ _ => trivial, mat_nm f u]
  rw [Dist.out, k _ A.uni, ← A.unit]
  exact nm_of_inner (by simp [Fintype.sum_prod_type, apply_ite])
end run
def realP (h : X → R × C) (ad : W → Option X) : Matrix (Regs W R C J × Unit) (Regs W R C J × Unit) ℂ :=
  pm fun x => (addZ x.1 (((ad x.1.1).map h).getD 0), x.2)
theorem realP_uni (h : X → R × C) (ad : W → Option X) : UniM (realP (J := J) h ad) :=
  QueryEngine.pm_uni (addZ_inj fun x : W × Unit => ((ad x.1).map h).getD 0)
variable (c)
/-- The real state with the work registers at 0. -/
def ext (φ : Regs W R C J × Unit → ℂ) : Ext c W R J → ℂ := pk (fun x => some (x.1, 0)) *ᵥ φ
variable {c}
theorem ext_ap (φ : Regs W R C J × Unit → ℂ) (a : Ext c W R J) : ext c φ a = if a.2 = 0 then φ (a.1, ()) else 0 := by
  obtain ⟨a, z⟩ := a
  by_cases b : z = 0 <;> simp [ext, pk, mulVec, dotProduct, Fintype.sum_prod_type, b, eq_comm (a := (0 : Fin c.cap → R × C))]
theorem ext_nm (φ : Regs W R C J × Unit → ℂ) : nm (ext c φ) = nm φ :=
  (pk_gram (S := fun _ => True) fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 rfl).nm fun _ _ => trivial
theorem ext_pm (σ : Regs W R C J → Regs W R C J) (τ : Ext c W R J → Ext c W R J) (h : ∀ a, τ (a, 0) = (σ a, 0)) (φ : Regs W R C J × Unit → ℂ) :
    pm τ *ᵥ ext c φ = ext c (pm (fun x => (σ x.1, x.2)) *ᵥ φ) := by
  simp only [ext, mulVec_mulVec, pm_pk, pk_mul, Option.bind_some, h]
theorem ext_lft (v : Matrix (Regs W R C J) (Regs W R C J) ℂ) (φ : Regs W R C J × Unit → ℂ) : lft v *ᵥ ext c φ = ext c (lft v *ᵥ φ) := by
  funext a
  rw [ext_ap]
  by_cases b : a.2 = 0 <;> simp [mulVec, dotProduct, ext_ap, lft, Fintype.sum_prod_type (α₂ := Unit),
    Fintype.sum_prod_type (α₂ := Fin c.cap → R × C), b]
/-- After queries of cost t, both worlds are near one vector, of length at most β, on collision-free databases. -/
def Joint (β ε₁ ε₂ : ℝ) (t : ℕ) (φ : (X → R × C) → Regs W R C J × Unit → ℂ) (φ' : (c.Inp → R × C) → Regs W R C J × Mem c R → ℂ) : Prop :=
  ∃ ψ, Rel ε₁ (fun h => ext c (φ h)) ψ ∧
    On (fun x => x.1.2 = 0 ∧ CF c x.2 ∧ size x.2 ≤ t) ψ ∧ nm ψ ≤ β ∧ nm (emb φ' - TA *ᵥ ψ) ≤ ε₂
variable {t s : ℕ} {β ε₁ ε₂ : ℝ} {φ : (X → R × C) → Regs W R C J × Unit → ℂ} {φ' : (c.Inp → R × C) → Regs W R C J × Mem c R → ℂ}
theorem Joint.act (j : Joint β ε₁ ε₂ t φ φ') {n : ℕ} {K : Fin n → Matrix (Regs W R C J) (Regs W R C J) ℂ} (u : Parts K) :
    ∃ b x y, Le2 b β ∧ Le2 x ε₁ ∧ Le2 y ε₂ ∧ ∀ i, Joint (b i) (x i) (y i) t (fun h => lft (K i) *ᵥ φ h) fun F => lft (K i) *ᵥ φ' F := by
  obtain ⟨ψ, r, o, n, e⟩ := j
  have u' := u.lft (B := Fin c.cap → R × C)
  have k := fun i => rel_act (f := fun h => ext c (φ h)) (ψ := ψ) (lft (K i))
  simp only [ext_lft] at k
  refine ⟨_, _, _, u'.lft.le n, u'.lft.le (show nm (packed (fun h => ext c (φ h)) - ψ) ≤ ε₁ from r), u'.lft.le e, fun i => ⟨_, k i,
    keeps_of (fun x x' b z => ?_) _ o, le_rfl, le_of_eq ?_⟩⟩
  · simp only [lft, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at z
    rw [z.1, z.2.1]; exact b
  · rw [← emb_unit, mulVec_mulVec, TA, bk_lft, ← mulVec_mulVec, ← mulVec_sub]
theorem Joint.query (j : Joint β ε₁ ε₂ t φ φ') (z : ∀ i < s, zeta C i ≤ 1 / 2) (q : Query c W J) (l : t + q.cost ≤ s) :
    Joint β (ε₁ + (∑ i ∈ Ico t (t + q.cost), e₁ C i) * β) (ε₂ + (∑ i ∈ Ico t (t + q.cost), e₂ C i) * β) (t + q.cost)
      (fun h => q.mat (c.hash h) (realP h) *ᵥ φ h) fun F => q.mat F (sim F) *ᵥ φ' F := by
  obtain ⟨ψ, r, o, n, e⟩ := j
  obtain ad | ⟨k, j, on, str, short, same⟩ := q
  · simp only [Query.cost, Query.mat, Nat.Ico_succ_singleton, sum_singleton] at l ⊢
    have z0 : ∀ a : Ext c W R J, (primCall ad).act a 0 = a := fun a => by simp [primCall, addZ]
    have kz : Keeps (fun x => x.1.2 = 0) (fun x => x.1.2 = 0) ((primCall ad : Call (Ext c W R J) _ _).sw (Fresh c)) := bk_keeps fun a v o D z => by
      obtain ⟨E, -, k⟩ := mv_nz z; exact o E k
    have o' : On (fun x => CF c x.2 ∧ size x.2 ≤ t) ψ := o.mono fun _ b => b.2
    refine ⟨HX (primCall ad) c *ᵥ ψ, ?_, fun x b => ⟨?_, HX_keeps _ ψ o' x b⟩, (HX_con _ _ fun _ _ => trivial).trans n, ?_⟩
    · convert (r.call (ok := Fresh c) n (o.mono fun _ b => b.2.2) (primCall ad) (lkH_reads (c := c) _ fun a _ => z0 a) zeta0 (z t l) fun D b => fresh_many b).mono
        (show _ ≤ _ + e₁ C t * β from add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ((nm0 _).trans n))) using 1
      swap; · rfl
      funext h
      refine (ext_pm (fun a => addZ a (((ad a.1).map h).getD 0)) _ (fun a => ?_) _).symm
      simp only [primCall, Call.fn]
      rcases ad a.1 with _ | x <;> simp [addZ]
    · refine (kz.mul (look_keeps fun a D a' b k => ?_)).mul kz ψ (o.mono fun _ b => b.1) x b
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 k; exact b
    · have p := prim_step (primCall ad) (z t l) ψ o'
      have p' := SX_con (primCall ad) (emb φ' - TA *ᵥ ψ) fun _ _ => trivial
      rw [← mulVec_mulVec, ← mulVec_mulVec] at p
      rw [mulVec_sub] at p'
      rw [← emb_prim ad]
      exact (nm_tri _ _ _).trans (add_le_add (p'.trans e) (p.trans (mul_le_mul_of_nonneg_left n (by positivity))))
  · simp only [Query.cost, Query.mat] at l ⊢
    obtain ⟨χ, r', o', n', e'⟩ := cons_step on str short same l z r (fun π x b => by
      rw [ext_ap] at b; exact (ite_ne_right_iff.1 b).1) o n
    have p' := XF_con on str (emb φ' - TA *ᵥ ψ) fun _ _ => trivial
    rw [mulVec_sub] at p'
    refine ⟨χ, ?_, o', n', ?_⟩
    · convert r' using 1
      funext h
      exact (ext_pm (addF (c.hash h) on str) _ (fun _ => rfl) _).symm
    · rw [← emb_cons]
      exact (nm_tri _ _ _).trans (add_le_add (p'.trans e) e')
theorem Joint.init {i : Regs W R C J → ℂ} (hi : nm i = 1) {d : ∀ x : Regs W R C J × Mem c R, Decidable (x.2 = (fun _ => none, fun _ => none))} :
    Joint (c := c) 1 0 0 0 (fun _ x => if x.2 = () then i x.1 else 0)
    fun _ x => @ite _ (x.2 = (fun _ => none, fun _ => none)) (d x) (i x.1) 0 := by
  have k : ∀ a : Ext c W R J, ext c (fun x => if x.2 = () then i x.1 else 0) a = if a.2 = 0 then i a.1 else 0 := fun a => by simp [ext_ap]
  have n : nm (ext c fun x : Regs W R C J × Unit => if x.2 = () then i x.1 else 0) = 1 := by rw [ext_nm, start_nm, hi]
  refine ⟨_, rel_init _, fun x b => ?_, ?_, ?_⟩
  · have a : x.2 = fun _ => none := by_contra fun n => b (if_neg n)
    beta_reduce at b ⊢
    rw [if_pos a, k] at b; rw [a]; exact ⟨(ite_ne_right_iff.1 b).1, cf_empty, by simp [size]⟩
  · rw [← n]; exact (nm_of_inner (by simp [Fintype.sum_prod_type (α₂ := DB X R C), apply_ite])).le
  · refine le_of_eq ((congrArg nm (sub_eq_zero.2 ?_)).trans nm_zero)
    rw [funext k]
    convert emb_init (c := c) i
theorem Joint.close (j : Joint β ε₁ ε₂ t φ φ') : Close (dens φ) (dens φ') (ε₁ + ε₂) := by
  obtain ⟨ψ, r, -, -, e⟩ := j
  have g : Gram (fun _ => True) (TA : Matrix (Ext c W R J × Ideal c R) _ ℂ) := bk_gram fun _ => T_gram _
  refine ⟨(Fin c.cap → R × C) × Ideal c R, inferInstance, fun x => ((TA : Matrix (_ × Ideal c R) _ ℂ) *ᵥ packed fun h => ext c (φ h)) ((x.1, x.2.1), x.2.2),
    fun x => emb φ' ((x.1, x.2.1), x.2.2), fun a a' => ?_, fun a a' => emb_dens a a', ?_⟩
  · simp only [Fintype.sum_prod_type (α₁ := Fin c.cap → R × C), TA, bk_mv, (T_gram _).inner (fun _ _ => trivial) fun _ _ => trivial, packed_inner, ext_ap]
    rw [sum_eq_single 0 (fun z _ b => by simp [b]) (by simp)]; simp [SpongeIndiff.dens]
  · have k := g.nm (v := (packed fun h => ext c (φ h)) - ψ) fun _ _ => trivial
    rw [mulVec_sub] at k
    rw [nm_rev] at e
    refine le_trans (le_of_eq (nm_of_inner ?_)) ((nm_tri _ _ _).trans (add_le_add (k.trans_le r) e))
    simp only [Fintype.sum_prod_type (α₂ := (Fin c.cap → R × C) × Ideal c R), Fintype.sum_prod_type (α₁ := Fin c.cap → R × C),
      Fintype.sum_prod_type (α₂ := Ideal c R), Fintype.sum_prod_type (α₂ := Fin c.cap → R × C), Pi.sub_apply]
theorem real_one (A : Dist c W R J) : pr A.real (fun _ => True) = 1 := dens_one fun h => out_nm _ (realP_uni h) A ()
theorem ideal_one (A : Dist c W R J) : pr A.ideal (fun _ => True) = 1 := dens_one fun F => out_nm _ (sim_uni F) A _
theorem plan_indiff (c2 : 2 ≤ Fintype.card C) (p : Plan (Regs W R C J) (Query c W J)) {i : Regs W R C J → ℂ} (hi : nm i = 1)
    (hs : p.cost (Query.cost c) = s) :
    Close (p.state (fun h q => q.mat (c.hash h) (realP h)) fun _ x => if x.2 = () then i x.1 else 0)
      (p.state (fun F q => q.mat F (sim F)) fun _ x => if x.2 = (fun _ => none, fun _ => none) then i x.1 else 0)
      (22 * √s ^ 3 / √(Fintype.card C)) := by
  have c0 : 0 < √(Fintype.card C : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  by_cases l : 36 * s ≤ Fintype.card C
  · have z : ∀ j < s, zeta C j ≤ 1 / 2 := fun j hj => by
      have : ((2 * j + 1) * 2 : ℝ) ≤ Fintype.card C := by exact_mod_cast (by omega)
      rw [zeta, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) two_pos]; linarith
    have B0 : ∀ t, 0 ≤ ∑ j ∈ Ico t s, (e₁ C j + e₂ C j) := fun t => sum_nonneg fun j _ => by rw [e₁, e₂]; positivity
    refine (Plan.close (c := Query.cost c) (s := s)
      (G := fun t δ φ φ' => ∃ β ε₁ ε₂, Joint β ε₁ ε₂ t φ φ' ∧ ε₁ + ε₂ + β * ∑ j ∈ Ico t s, (e₁ C j + e₂ C j) ≤ δ)
      ?g0 ?g1 ?g2 p 0 _ _ _ (by omega) ⟨1, 0, 0, Joint.init hi, le_rfl⟩).mono ?_
    case g0 =>
      rintro t δ φ φ' ts ⟨β, ε₁, ε₂, j, d⟩
      exact j.close.mono (le_trans (le_add_of_nonneg_right (mul_nonneg (let ⟨_, _, _, b, _⟩ := j; (nm0 _).trans b) (B0 t))) d)
    case g1 =>
      rintro t δ φ φ' q ts ⟨β, ε₁, ε₂, j, d⟩
      have k := j.query z q ts
      refine ⟨_, _, _, k, le_trans (le_of_eq ?_) d⟩
      rw [← sum_Ico_consecutive _ (Nat.le_add_right t (Query.cost c q)) ts]; simp only [sum_add_distrib]; ring
    case g2 =>
      rintro t δ φ φ' n K u ⟨β, ε₁, ε₂, j, d⟩
      obtain ⟨_, _, _, b1, x1, y1, m⟩ := j.act u
      exact ⟨_, ((x1.add y1).add (b1.mul (B0 t))).mono d, fun i => ⟨_, _, _, m i, le_rfl⟩⟩
    rw [zero_add, zero_add, one_mul, ← range_eq_Ico]
    refine (sum_le_card_nsmul _ _ (22 * √s / √(Fintype.card C)) fun i hi => ?_).trans_eq (by
      rw [card_range, nsmul_eq_mul, pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)]; ring)
    have i1 : (i + 1 : ℝ) ≤ s := by exact_mod_cast mem_range.1 hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have r2 : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have a : √(zeta C i) ≤ √2 * ((√(Fintype.card C))⁻¹ * √(i + 1)) := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity), QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _), zeta,
        div_eq_inv_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
    have p : 0 ≤ (√(Fintype.card C : ℝ))⁻¹ := by positivity
    have d := mul_le_mul_of_nonneg_right r2 (show 0 ≤ (√(Fintype.card C : ℝ))⁻¹ * √(i + 1) by positivity)
    have b := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt i1) p
    have b' := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.2 (show (1 : ℝ) ≤ s by linarith)) p
    rw [e₁, e₂, div_eq_mul_inv]
    linarith
  · refine (Plan.far (fun h => mat_nm _ (realP_uni h)) (fun F => mat_nm _ (sim_uni F)) p (fun _ => (start_nm _).trans hi)
      fun _ => (start_nm _).trans hi).mono ((le_div_iff₀ c0).2 ?_)
    have s1 : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega))
    have a : √(Fintype.card C : ℝ) ≤ 6 * √s := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast (by omega)⟩
    have b : √(s : ℝ) ≤ √s ^ 3 := le_self_pow₀ s1 (by norm_num)
    nlinarith
theorem ofList_state {Ω N : Type} [Fintype Ω] [Fintype N] (f : Ω → c.Inp → R × C) (P : Ω → _) :
    ∀ l u (φ : Ω → Regs W R C J × N → ℂ), (Plan.ofList l u).state (fun ω q => Query.mat (f ω) (P ω) q) φ = dens fun ω => run (f ω) (P ω) l (φ ω)
  | [], _, _ => rfl
  | s :: l, u, φ => by simp only [Plan.ofList, Plan.state, Fintype.sum_unique, ofList_state f P l, run]
theorem indiff (c2 : 2 ≤ Fintype.card C) (A : Dist c W R J) : Close A.real A.ideal (22 * √A.cost ^ 3 / √(Fintype.card C)) := by
  have := plan_indiff c2 (.ofList A.prog A.uni) A.unit (ofList_cost _ _ _)
  rw [ofList_state, ofList_state] at this
  unfold Dist.real Dist.ideal Dist.idealWith Dist.out; convert this <;> rfl
/-! The oracles see only the address, the output register and their own memory. -/
theorem realP_local (h : X → R × C) : (realP h : _ → Matrix (Regs W R C J × Unit) _ ℂ) = fun ad => atAddr ad fun q => query h fun _ => q :=
  funext fun ad => (atAddr_pm ad fun q x => (x.1 + (q.map h).getD 0, x.2)).symm
/-- The part of the simulator before its query. -/
def mid (q : Option X) : Matrix ((R × C) × Mem c R) ((R × C) × Mem c R) ℂ :=
  bk (fun _ => swp (parM q)) * pm (fun x => (x.1 + (case x.2.1 q).val x.2, x.2)) * bk fun _ => swp (parM q)
theorem mid_uni (q : Option X) : UniM (mid q : Matrix (_ × Mem c R) _ ℂ) :=
  have m := @QueryEngine.IdealPermModel.RegisterAdd.mul ((R × C) × Mem c R) _
  have b := gram_uni (bk_gram (T := fun _ => True) fun _ : R × C => swp_gram (parM_wf (c := c) (R := R) q))
  m (m b (QueryEngine.pm_uni fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨a, rfl⟩ := Prod.mk.inj h; exact Prod.ext (add_right_cancel a) rfl)) b
theorem mid_none : (mid none : Matrix (_ × Mem c R) _ ℂ) = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have b : ∀ v : (R × C) × Mem c R → ℂ, bk (fun _ => swp (parM none)) *ᵥ v = v := fun v => funext fun ⟨a, s⟩ => by
    rw [bk_mv]; exact congrFun (swp_none _) s
  rw [mid, ← mulVec_mulVec, ← mulVec_mulVec, b, b, one_mulVec, pm_pk]
  simpa [case, Case.val] using pk_one v
theorem sim_local (F : c.Inp → R × C) : (sim F : _ → Matrix (Regs W R C J × Mem c R) _ ℂ) = fun ad => atAddr ad fun q =>
    query F (fun s : Mem c R => (case s.1 q).name) * mid q := funext fun ad => by
  simp only [mid, query, ← atAddr_mul, atAddr_pm, atAddr_bk]; rfl
/-- The simulator as an oracle on the address, the output register and its memory. -/
def simAt (F : c.Inp → R × C) (q : Option X) : Matrix ((R × C) × Mem c R) ((R × C) × Mem c R) ℂ :=
  query F (fun s : Mem c R => (case s.1 q).name) * mid q
theorem world_indiff (c2 : 2 ≤ Fintype.card C) (p : Plan (Regs W R C J) (Query c W J)) {i : Regs W R C J → ℂ} (hi : nm i = 1) :
    Close (world p i c.hash (fun h q => query h fun _ => q) ()) (world p i (fun F => F) simAt (fun _ => none, fun _ => none))
      (22 * √(p.cost (Query.cost c)) ^ 3 / √(Fintype.card C)) ∧
    pr (world p i c.hash (fun h q => query h fun _ => q) ()) (fun _ => True) = 1 ∧
    pr (world p i (fun F => F) simAt (fun _ => none, fun _ => none)) (fun _ => True) = 1 := by
  have a := plan_indiff c2 p hi rfl
  have b := Plan.one (fun h => mat_nm (c.hash h) (realP_uni h)) p (φ := fun _ x => if x.2 = () then i x.1 else 0) fun _ => (start_nm _).trans hi
  have d := Plan.one (fun F => mat_nm F (sim_uni F)) p (φ := fun _ x => if x.2 = (fun _ => none, fun _ => none) then i x.1 else 0)
    fun _ => (start_nm _).trans hi
  simp only [realP_local, sim_local] at a b d
  unfold world simAt
  exact ⟨by convert a; simp, by convert b; simp, by convert d⟩
theorem world_ofList (A : Dist c W R J) : A.real = world (.ofList A.prog A.uni) A.init c.hash (fun h q => query h fun _ => q) () ∧
    A.ideal = world (.ofList A.prog A.uni) A.init (fun F => F) simAt (fun _ => none, fun _ => none) ∧ ∀ {N : Type} [Fintype N] S (n : N),
      A.idealWith (fun F ad => atAddr ad (S F)) n = world (.ofList A.prog A.uni) A.init (fun F => F) S n := by
  unfold world simAt Dist.real Dist.ideal Dist.idealWith Dist.out
  simp only [ofList_state, ← realP_local, ← sim_local]
  refine ⟨?_, ?_, fun _ _ => ?_⟩ <;> first | trivial | congr

end ChainIndiff
