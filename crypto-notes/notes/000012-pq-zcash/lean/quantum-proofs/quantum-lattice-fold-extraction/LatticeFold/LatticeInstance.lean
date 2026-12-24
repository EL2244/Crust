import LatticeFold.Forking
import LatticeFold.NormalForm
import LatticeFold.ViewProof
/-! The extraction theorem for the lattice commitment: the adversaries of step (v) as attacks on views. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets

section plan
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O H : Type} [Fintype H] {n : ℕ}
/-- What a branch of the first stage hands to the adversary "viewer": its state, and the data of the moments. -/
structure Plan (E X Lb : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) where
  v : E
  (T₀ T₁ : E →ₗ[ℂ] E)
  P : Fin n → E →ₗ[ℂ] E
  u : Fin n → Lb
  B : Fin n → X → E →ₗ[ℂ] E
def Plan.adv (a : Plan E X Lb n) : Adv E X Lb n := viewer a.T₀ a.T₁ a.P a.u a.B
/-- Prepare the state c·v from ψ. -/
def prepare (ψ : E) (c : ℝ) (v : E) : E →ₗ[ℂ] E := LinearMap.toSpanSingleton ℂ E ((c : ℂ) • v) ∘ₗ innerₛₗ ℂ ψ
/-- The first stage and the first move in one: from ψ, the branch h arises with the amplitude c h. -/
def joined (ψ : E) (c : H → ℝ) : {n : ℕ} → (H → Plan E X Lb n) → Adv E X Lb n
  | 0, a => .done (∑ h, (prepare ψ (c h) (a h).v)† ∘ₗ (a h).T₁ ∘ₗ prepare ψ (c h) (a h).v)
  | _ + 1, a => .move (H × Bool) inferInstance
      (fun z => (if z.2 then (a z.1).P 0 else 1 - (a z.1).P 0) * prepare ψ (c z.1) (a z.1).v)
      (fun z => if z.2 then some ((a z.1).u 0) else none) (fun z => (a z.1).B 0) fun z => if z.2 then
        viewer (a z.1).T₀ (a z.1).T₁ (Fin.tail (a z.1).P) (Fin.tail (a z.1).u) (Fin.tail (a z.1).B) else .done (a z.1).T₀

theorem prepare_ap (ψ : E) (c : ℝ) (v x : E) : prepare ψ c v x = ⟪ψ, x⟫_ℂ • (c : ℂ) • v := rfl
theorem joined_val [Fintype X] [Fintype O] {ψ : E} (u : ‖ψ‖ = 1) (c : H → ℝ) (a : H → Plan E X Lb n) (V : Lb → X → Prop)
    (g : ℕ → X → O) : (joined ψ c a).val V g ψ = ∑ h, c h ^ 2 * (a h).adv.val V g (a h).v := by
  have e : ∀ h, prepare ψ (c h) (a h).v ψ = (c h : ℂ) • (a h).v := fun h => by
    rw [prepare_ap, inner_self_eq_norm_sq_to_K, u]; simp
  have s : ∀ h, c h ^ 2 * (a h).adv.val V g (a h).v = (a h).adv.val V g (prepare ψ (c h) (a h).v ψ) := fun h => by
    obtain ⟨T, k⟩ := Adv.quad (V := V) g (a h).adv
    rw [e, k, k, ev_vsmul]
  simp only [s]
  cases n with
  | zero => simp only [joined, Adv.val, ev_sum, ev_conj, Plan.adv, viewer]
  | succ n => simp only [joined, Adv.val, Plan.adv, viewer, Fintype.sum_prod_type]; rfl
theorem viewer_fair {T₀ T₁ : E →ₗ[ℂ] E} (a : Pos T₀ ∧ T₀ ≼ 1) (b : Pos T₁ ∧ T₁ ≼ 1) {P : Fin n → E →ₗ[ℂ] E} (u : Fin n → Lb)
    {B : Fin n → X → E →ₗ[ℂ] E} (p : ∀ j, Proj (P j)) (o : ∀ j, Orth (B j)) : (viewer T₀ T₁ P u B).Ok := by
  induction n with
  | zero => exact b
  | succ n ih =>
    refine ⟨fun v => ?_, fun h => ⟨o 0, ?_⟩⟩
    · simpa using ((p 0).pyth v).le
    · cases h
      · exact a
      · exact ih _ (fun j => p _) fun j => o _
theorem joined_ok {ψ : E} (u : ‖ψ‖ = 1) {c : H → ℝ} {a : H → Plan E X Lb n} (ok : ∀ h, (a h).adv.Ok)
    (w : ∑ h, c h ^ 2 * ‖(a h).v‖ ^ 2 ≤ 1) : (joined ψ c a).Ok := by
  have k : ∀ x, ∑ h, ‖prepare ψ (c h) (a h).v x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    simp only [prepare_ap, norm_smul (⟪ψ, x⟫_ℂ), mul_pow, nsmul, ← mul_sum]
    refine (mul_le_of_le_one_right (sq_nonneg _) w).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    simpa [u] using norm_inner_le_norm (𝕜 := ℂ) ψ x
  cases n with
  | zero =>
    refine ⟨Pos.sum _ fun h _ => (ok h).1.conj _, fun x => ?_⟩
    rw [ev_sum, ev_one]
    exact (sum_le_sum fun h _ => (ev_conj _ _ _).trans_le (((ok h).2 _).trans_eq (ev_one _))).trans (k x)
  | succ n =>
    refine ⟨fun x => ?_, fun z => (ok z.1).2 z.2⟩
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun h _ => (ok h).1 _).trans (k x)
theorem seq_le₁ {f : Fin n → E →ₗ[ℂ] E} (h : ∀ j, Proj (f j)) (x : E) : ‖seq f x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := by
  rw [one_mul]
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => exact (ih (fun j => h _) _).trans ((h 0).le x)
theorem effects {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (J : E →ₗ[ℂ] F)
    (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) {T : F →ₗ[ℂ] F} (p : Pos T) (l : ∀ x, ev T x ≤ ‖x‖ ^ 2) :
    (Pos (1 - J† ∘ₗ J) ∧ 1 - J† ∘ₗ J ≼ 1) ∧ Pos (J† ∘ₗ T ∘ₗ J) ∧ J† ∘ₗ T ∘ₗ J ≼ 1 :=
  ⟨⟨⟨sym_one.sub (show (J† ∘ₗ J).IsSymmetric from fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]), fun x => by rw [ev_sub, ev_one, ev_gram']; linarith [hJ x]⟩,
    fun x => by rw [ev_sub, ev_gram']; linarith [sq_nonneg ‖J x‖]⟩,
    p.conj J, fun x => (ev_conj _ _ _).trans_le ((l _).trans ((hJ x).trans_eq (ev_one x).symm))⟩
end plan

namespace Run
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)
/-- The branch l of the first stage of step (v), for the test "some step rejects" (true) or the freshness test (false). -/
def plan (i : Bool) (l : 𝕊.St × 𝕊.Dg × 𝕊.Msg) : Plan (Reg 𝕊.Prf 𝔯.X) (𝕊.Zm × 𝕊.Rg) 𝕊.Cm 𝕊.k where
  v := col (fun a => if (a.1.1, a.1.2 0, a.2.1 0) = l then 𝔯.holds a else 0) (𝔯.start 1)
  T₀ := if i then 1 else 0
  T₁ := if i then 1 - 𝔯.back† ∘ₗ 𝔯.back else 𝔯.back† ∘ₗ 𝔯.staleAny ∘ₗ 𝔯.back
  P j := blk fun a => 𝔯.forkEq a j
  u := 𝔯.P.U l.2.2
  B j o := blk fun a => (𝔯.Amp j a.1)† * (𝔯.diag fun s b => 𝔯.pair a j s b = o) * 𝔯.Amp j a.1
/-- The two tests of step (v). -/
def viewTest {V : Type} [Fintype V] (i : Bool) (g : 𝕊.Zm × 𝕊.Rg → V) : ℝ := if i then 𝔯.viewStop g else 𝔯.viewStale g
theorem plan_val {V : Type} [Fintype V] (i : Bool) (g : 𝕊.Zm × 𝕊.Rg → V) :
    ∑ l, (𝔯.plan i l).adv.val 𝔯.P.opens (fun _ => g) (𝔯.plan i l).v = 𝔯.viewTest i g := by
  cases i <;> rfl
theorem holds_orth₁ : Orth 𝔯.holds :=
  ⟨fun _ => 𝔯.diag_proj _, fun a b ne => by
    rw [holds, holds, diag_mul, ← 𝔯.diag_false]
    congr; ext s x; exact iff_false_intro fun k => ne (k.1.2.symm.trans k.2.2)⟩
theorem back_le₁ (x) : ‖𝔯.back x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [back, row_ap, reg_norm x]
  refine (𝔯.holds_orth₁.norm_mix fun a => (seq (𝔯.forkEq a))† (x a)).trans_le (sum_le_sum fun a _ => ?_)
  exact ((𝔯.holds_orth₁.proj a).le _).trans ((adj_bound zero_le_one (seq_le₁ fun j => 𝔯.fork_proj _ _ _) _).trans_eq (one_mul _))
theorem start_norm₁ : ‖𝔯.start 1‖ ^ 2 = 1 := by
  rw [start, LinearMap.toSpanSingleton_apply, one_smul, ← ev_gram', anc_iso, ev_one, 𝔯.𝒜.φ_norm]
theorem plan_mass (i) : ∑ l, ‖(𝔯.plan i l).v‖ ^ 2 ≤ 1 := by
  simp only [plan, col_norm, apply_ite (fun T : 𝔯.X →ₗ[ℂ] 𝔯.X => ‖T (𝔯.start 1)‖ ^ 2), LinearMap.zero_apply, norm_zero]
  rw [sum_comm]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq, mem_univ, if_true]
  exact (𝔯.holds_orth₁.sum_le _ _).trans_eq 𝔯.start_norm₁
variable {𝔯}
theorem staleAny_effect₁ (h : 𝔯.Sane) (x) : 0 ≤ ev 𝔯.staleAny x ∧ ev 𝔯.staleAny x ≤ ‖x‖ ^ 2 := by
  simp only [staleAny, ev_blk, ev_smul, ev_sum]
  rw [reg_norm x]
  refine ⟨sum_nonneg fun n _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => (stale_pos h j).nonneg _),
    sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (stale_le h j _).trans_eq (ev_one _))
      (by positivity)).trans ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) inv_mul_le_one
theorem plan_ok (h : 𝔯.Sane) (i l) : (𝔯.plan i l).adv.Ok := by
  have sy : 𝔯.staleAny.IsSymmetric := blk_sym fun _ => sym_rsmul (Pos.sum _ fun j _ => stale_pos h j).sym _
  refine viewer_fair ?_ ?_ _ (fun j => blk_proj fun a => 𝔯.fork_proj _ _ _) fun j => ⟨fun o => blk_proj fun a => ?_, fun o o' ne => ?_⟩
  · cases i
    · exact ⟨Pos.zero, fun x => by simp [plan]⟩
    · exact ⟨Proj.one.pos, fun x => le_rfl⟩
  · have := effects 𝔯.back 𝔯.back_le₁ ⟨sy, fun x => (staleAny_effect₁ h x).1⟩ fun x => (staleAny_effect₁ h x).2
    cases i
    · simpa only [plan, Bool.false_eq_true, if_false] using this.2
    · simpa only [plan, if_true] using this.1
  · simpa only [fr, LinearMap.adjoint_adjoint] using fr_proj (𝔯.Amp_uni j a.1).adj (𝔯.diag_proj _)
  · show blk _ * blk _ = 0
    rw [blk_mul, ← blk_zero]; congr; funext a
    have := fr_mul (𝔯.Amp_uni j a.1).adj (𝔯.diag fun s b => 𝔯.pair a j s b = o) (𝔯.diag fun s b => 𝔯.pair a j s b = o')
    rw [diag_mul, show (fun s b => 𝔯.pair a j s b = o ∧ 𝔯.pair a j s b = o') = fun _ _ => False from
      funext₂ fun _ _ => eq_false fun k => ne (k.1.symm.trans k.2), diag_false] at this
    simpa only [fr, LinearMap.adjoint_adjoint, mul_zero, zero_mul] using this
/-- The same run, with the number of queries written as q. -/
def setq (𝔯 : Run 𝕊 μ0 ε A) (q : ℕ) : Run 𝕊 μ0 ε A := { 𝔯 with 𝒜 := { 𝔯.𝒜 with q := q } }
theorem setq_eq {q : ℕ} (h : 𝔯.𝒜.q = q) : 𝔯.setq q = 𝔯 := by subst h; rfl
end Run
/-- The registers of the extractor for q queries: the copy, the ancillas, the prover and the table. -/
abbrev Big (𝕊 : Sets) (A : Type) (q : ℕ) := Reg 𝕊.Prf (Reg (Fin (q + 1) × (𝕊.O × 𝕊.Ω)) (Sp A 𝕊.Pt 𝕊.Val))
instance (𝕊 : Sets) (A : Type) [Fintype A] (q : ℕ) : NormedAddCommGroup (Big 𝕊 A q) := PiLp.normedAddCommGroup _ _
instance (𝕊 : Sets) (A : Type) [Fintype A] (q : ℕ) : InnerProductSpace ℂ (Big 𝕊 A q) := PiLp.innerProductSpace _
instance (𝕊 : Sets) (A : Type) [Fintype A] (q : ℕ) : FiniteDimensional ℂ (Big 𝕊 A q) := inferInstance

/-- The sets 𝕊 with the ring Rp, the vectors (x₁, x₂, x₃) and their commitments. -/
@[reducible] def Sets.lattice (𝕊 : Sets) (m n t : ℕ) : Sets :=
  { 𝕊 with Zm := Idx m n t → 𝕊.Rg, Cm := Fin n ⊕ Fin t → 𝕊.Rg, fZm := inferInstance, fCm := inferInstance,
           aZm := inferInstance, aCm := inferInstance, mZm := inferInstance, mCm := inferInstance }

section lattice
variable {𝕊 : Sets} {R : Type} [CommRing R] {p h f Q m n t : ℕ} (c : Cyc R 𝕊.Rg p h f Q) {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
  {A K : Type} [Fintype A] [Fintype K]
/-- The keys: A, uniform, and all others, with the weights w. -/
abbrev Keys (𝕊 : Sets) (K : Type) (m n t : ℕ) := K × Matrix (Fin n ⊕ Fin t) (Fin m) 𝕊.Rg
def keyw (w : K → ℝ) (κ : Keys 𝕊 K m n t) : ℝ := w κ.1 * flat _ κ.2
/-- The protocols use the commitment [A | I], and 𝒪 is the set of pairs whose representative op is short. -/
structure Lattice (𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A) (μ2 : Idx m n t → R) (τ β : ℝ)
    (op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R) : Prop where
  lift : ∀ o, ((fun j => c.red ((op o).1 j)), c.red (op o).2) = o
  com : ∀ κ z, (𝔯 κ).P.Com z = Cyc.com κ.2 z
  short : ∀ κ o, (𝔯 κ).P.Op o ↔ IsUnit o.2 ∧ c.sq (op o).2 ≤ 4 * τ ∧
    ∑ j, c.sq (Cyc.cen μ2 (op o).1 (op o).2 j) ≤ 4 * (2 * β) ^ 2
/-- The attack on views that step (v) makes: draw the other keys, run the first stage, and play as "viewer". -/
def attack (w : K → ℝ) (𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A) (q : ℕ) (μ2 : Idx m n t → R) (τ β : ℝ)
    (op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R) (ψ : Big (𝕊.lattice m n t) A q) (i : Bool) :
    Cyc.Attack R 𝕊.Rg (Big (𝕊.lattice m n t) A q) ((Idx m n t → 𝕊.Rg) × 𝕊.Rg) m n t 𝕊.k :=
  ⟨μ2, τ, β, op, fun M => joined ψ (fun z : K × 𝕊.St × 𝕊.Dg × 𝕊.Msg => √(w z.1))
    fun z => ((𝔯 (z.1, M)).setq q).plan i z.2, ψ⟩

variable {c} {w : K → ℝ} {𝔯 : Keys 𝕊 K m n t → Run (𝕊.lattice m n t) μ0 ε A} {q : ℕ} {μ2 : Idx m n t → R} {τ β : ℝ}
  {op : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → (Idx m n t → R) × R} {ψ : Big (𝕊.lattice m n t) A q}
theorem attack_ok (l : Law w) (s : ∀ κ, (𝔯 κ).Sane) (u : ‖ψ‖ = 1) (i) : (attack w 𝔯 q μ2 τ β op ψ i).Ok := by
  refine ⟨fun M => joined_ok u (fun z => Run.plan_ok (𝔯 := (𝔯 (z.1, M)).setq q)
    ⟨(s _).1, (s _).2, (s _).3, (s _).4, (s _).5, (s _).6⟩ i z.2) ?_, u⟩
  rw [Fintype.sum_prod_type]
  refine le_of_le_of_eq (sum_le_sum fun κ _ => ?_) l.w1
  simp only [Real.sq_sqrt (l.w0 κ), ← mul_sum]
  exact mul_le_of_le_one_right (l.w0 κ) (((𝔯 (κ, M)).setq q).plan_mass i)
theorem key_split (F : Matrix (Fin n ⊕ Fin t) (Fin m) 𝕊.Rg → ℝ) : (unif fun M => unif fun B => F (Cyc.key M B)) = unif F := by
  let e : Matrix (Fin n) (Fin m) 𝕊.Rg × (Fin t → Fin m → 𝕊.Rg) ≃ Matrix (Fin n ⊕ Fin t) (Fin m) 𝕊.Rg :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  simp only [unif, ← sum_div, div_div]
  rw [← Fintype.sum_prod_type', mul_comm, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e,
    Fintype.sum_equiv e (fun x => F (Cyc.key x.1 x.2)) F fun _ => rfl]
theorem attack_run (H : Lattice c 𝔯 μ2 τ β op) (l : Law w) (hq : ∀ κ, (𝔯 κ).𝒜.q = q) (u : ‖ψ‖ = 1) (i) {V : Type} [Fintype V]
    (g : (Idx m n t → 𝕊.Rg) × 𝕊.Rg → V) : (unif fun M => unif fun B =>
      c.run (attack w 𝔯 q μ2 τ β op ψ i) (fun _ => g) (Cyc.key M B)) = mean (keyw w) fun κ => (𝔯 κ).viewTest i g := by
  have e : ∀ M, c.run (attack w 𝔯 q μ2 τ β op ψ i) (fun _ => g) M = mean w fun κ => (𝔯 (κ, M)).viewTest i g := fun M => by
    refine (joined_val u _ _ _ _).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [Real.sq_sqrt (l.w0 κ), ← mul_sum]
    congr 1
    have v : c.valid (attack w 𝔯 q μ2 τ β op ψ i) M = (𝔯 (κ, M)).P.opens := funext₂ fun U o => propext (by
      have a := congrArg Prod.fst (H.lift o)
      have b := congrArg Prod.snd (H.lift o)
      simp only at a b
      simp only [Cyc.valid, Cyc.Opens, attack, Proto.opens, H.short, H.com, a, b, and_assoc]; rfl)
    rw [v]
    exact (((𝔯 (κ, M)).setq q).plan_val i g).trans (by rw [Run.setq_eq (hq _)])
  simp only [e]
  rw [key_split fun M => mean w fun κ => (𝔯 (κ, M)).viewTest i g, ← mean_flat, mean_comm]
  simp only [mean, keyw, Fintype.sum_prod_type, mul_sum, mul_assoc]
theorem attack_worlds (H : Lattice c 𝔯 μ2 τ β op) (l : Law w) (hq : ∀ κ, (𝔯 κ).𝒜.q = q) (u : ‖ψ‖ = 1) (i) :
    c.world0 (attack w 𝔯 q μ2 τ β op ψ i) = mean (keyw w) (fun κ => (𝔯 κ).viewTest i fun _ => ()) ∧
    c.world1 (attack w 𝔯 q μ2 τ β op ψ i) = mean (keyw w) fun κ => (𝔯 κ).viewTest i viewOf := by
  refine ⟨attack_run H l hq u i _, ?_⟩
  have e : (fun x => c.view (op x)) = viewOf (𝕊 := 𝕊.lattice m n t) := funext fun o => by
    conv_rhs => rw [← H.lift o]
    rfl
  have := attack_run H l hq u i (viewOf (𝕊 := 𝕊.lattice m n t))
  rw [← e] at this ⊢
  unfold Cyc.world1
  convert this using 6
  rfl
end lattice
end LatticeFold
