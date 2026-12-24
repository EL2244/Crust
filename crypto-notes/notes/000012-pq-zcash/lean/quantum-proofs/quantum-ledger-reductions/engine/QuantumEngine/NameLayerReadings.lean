import QuantumEngine.NameCellSetSwap
import QuantumEngine.ReadingLabels
/-! Two oracles with name layers: exactness, the reading bounds and the repeat bound. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y Pt Val Pl : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [LinearOrder X]

theorem call_mat (s : Finset X) : ∃ m, ctrl (fun _ : Pt → Val => m) = (Call s : S2 W X Y Pt Val →ₗ[ℂ] _) :=
  Finset.noncommProd_induction _ _ _ (fun T => ∃ m, ctrl (fun _ : Pt → Val => m) = T)
    (fun _ _ ⟨m, e⟩ ⟨m', e'⟩ => ⟨m * m', by rw [← e, ← e', ctrl_mul]⟩)
    ⟨1, by ext x b; simp [ctrl_ap, Matrix.one_apply]⟩ fun x _ => ⟨_, ctrl_swM _⟩
variable (W X Y Pt Val) in
/-- The matrix of ⊗C. -/
def allM : Matrix (W × DB X Y) (W × DB X Y) ℂ := (call_mat (Pt := Pt) (Val := Val) univ).choose
theorem ctrl_allM : ctrl (fun _ : Pt → Val => allM W X Y Pt Val) = Call univ := (call_mat univ).choose_spec
theorem Call_sq (s : Finset X) : (Call s * Call s : S2 W X Y Pt Val →ₗ[ℂ] _) = 1 := by
  have := (Call_uni (W := W) (Y := Y) (Pt := Pt) (Val := Val) s).left
  rwa [Call_sym] at this
theorem pjW_Call (p : W → (Pt → Val) → Prop) (s : Finset X) :
    Commute (pj fun b : B2 W X Y Pt Val => p b.1.1 b.2) (Call s) := Call_comm fun _ _ => pjW_Cs p _
/-- A program: v 0, then q times a coin layer, a name layer and a unitary v (t+1) on W.  The name layer keeps its set
of at most wd t addresses and reads the name cells there only. -/
structure Wide (W X Y Pt Val : Type) [Fintype W] [DecidableEq X] [DecidableEq Pt] where
  q : ℕ
  v : ℕ → Matrix W W ℂ
  asks : ℕ → W → Finset Pt
  o : ℕ → (Pt → Val) → Matrix W W ℂ
  loc : ∀ t g z y w w', z ∉ asks t w' → o t (Function.update g z y) w w' = o t g w w'
  nad : ℕ → W → Finset X
  wd : ℕ → ℕ
  wide : ∀ t w, (nad t w).card ≤ wd t
  n : ℕ → DB X Y → Matrix W W ℂ
  keep : ∀ t D w w', n t D w w' ≠ 0 → nad t w = nad t w'
  nloc : ∀ t D x y w w', x ∉ nad t w' → n t (Function.update D x y) w w' = n t D w w'
  uv : ∀ t, UniM (v t)
  uo : ∀ t g, UniM (o t g)
  un : ∀ t D, UniM (n t D)
  i : W → ℂ
  unit : ∑ w, ‖i w‖ ^ 2 = 1

namespace Wide
variable (𝒯 : Wide W X Y Pt Val)
def V (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun _ _ => 𝒯.v t
def O (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun _ g => 𝒯.o t g
def N (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun D _ => 𝒯.n t D
theorem V_uni (t : ℕ) : Uni (𝒯.V t) := onW_uni fun _ _ => 𝒯.uv t
theorem O_uni (t : ℕ) : Uni (𝒯.O t) := onW_uni fun _ => 𝒯.uo t
theorem N_uni (t : ℕ) : Uni (𝒯.N t) := onW_uni fun D _ => 𝒯.un t D
/-- The steps between coin queries, with the name query compressed (C N C) or plain. -/
def uc : ℕ → Matrix (W × DB X Y) (W × DB X Y) ℂ
  | 0 => kW fun _ => 𝒯.v 0
  | t + 1 => kW (fun _ => 𝒯.v (t + 1)) * (allM W X Y Pt Val * kW (𝒯.n t) * allM W X Y Pt Val)
def up : ℕ → Matrix (W × DB X Y) (W × DB X Y) ℂ
  | 0 => kW fun _ => 𝒯.v 0
  | t + 1 => kW (fun _ => 𝒯.v (t + 1)) * kW (𝒯.n t)
theorem uc_eq (t : ℕ) : ctrl (fun _ : Pt → Val => 𝒯.uc (t + 1)) = 𝒯.V (t + 1) * (Call univ * 𝒯.N t * Call univ) := by
  simp only [← ctrl_allM, V, N, onW, ctrl_mul, uc]
theorem up_eq (t : ℕ) : ctrl (fun _ : Pt → Val => 𝒯.up (t + 1)) = 𝒯.V (t + 1) * 𝒯.N t := by
  simp only [V, N, onW, ctrl_mul, up]
theorem N'_uni (t : ℕ) : Uni (Call univ * 𝒯.N t * Call univ) := ((Call_uni _).mul (𝒯.N_uni t)).mul (Call_uni _)
/-- The run with compressed name cells, which start in ⊥. -/
def comp : LayerBudget.Lay (W × DB X Y) Pt Val where
  q := 𝒯.q
  u := 𝒯.uc
  asks t a := 𝒯.asks t a.1
  o t g := kW fun _ => 𝒯.o t g
  loc t g z y a a' h := by simp only [kW, Matrix.of_apply, 𝒯.loc t g z y _ _ h]
  uniU t := by
    cases t
    · exact 𝒯.V_uni 0
    · rw [uc_eq]; exact (𝒯.V_uni _).mul (𝒯.N'_uni _)
  uniO t := 𝒯.O_uni t
  init := start 𝒯.i fun _ => bot
  unit := start_norm 𝒯.unit fun _ => bot_sum
  unif _ _ _ := rfl
/-- The run with purified name cells, which start uniform on Y. -/
def pure : LayerBudget.Lay (W × DB X Y) Pt Val where
  q := 𝒯.q
  u := 𝒯.up
  asks t a := 𝒯.asks t a.1
  o t g := kW fun _ => 𝒯.o t g
  loc t g z y a a' h := by simp only [kW, Matrix.of_apply, 𝒯.loc t g z y _ _ h]
  uniU t := by
    cases t
    · exact 𝒯.V_uni 0
    · rw [up_eq]; exact (𝒯.V_uni _).mul (𝒯.N_uni _)
  uniO t := 𝒯.O_uni t
  init := start 𝒯.i fun _ => plus
  unit := start_norm 𝒯.unit fun _ => plus_sum
  unif _ _ _ := rfl
theorem comp_U (t : ℕ) : 𝒯.comp.U (t + 1) = 𝒯.V (t + 1) * (Call univ * 𝒯.N t * Call univ) := 𝒯.uc_eq t
theorem pure_U (t : ℕ) : 𝒯.pure.U (t + 1) = 𝒯.V (t + 1) * 𝒯.N t := 𝒯.up_eq t
theorem comp_O (t : ℕ) : 𝒯.comp.O t = 𝒯.O t := rfl
theorem pure_O (t : ℕ) : 𝒯.pure.O t = 𝒯.O t := rfl
theorem Call_N (t : ℕ) : Call univ * (Call univ * 𝒯.N t * Call univ) = 𝒯.N t * Call univ := by
  rw [mul_assoc, ← mul_assoc, Call_sq, one_mul]
/-- Exactness: the two final states differ by ⊗C. -/
theorem exact : Call univ 𝒯.comp.φ = 𝒯.pure.φ := by
  have cV : ∀ t, Commute (𝒯.V t) (Call univ) := fun t => Call_comm fun x _ => (Cx_onW x fun _ _ => rfl).symm
  have cO : ∀ t, Commute (𝒯.O t) (Call univ) := fun t => Call_comm fun x _ => (Cx_onW x fun _ _ => rfl).symm
  have r := run_inter (U := 𝒯.comp.U) (O := 𝒯.comp.O) (U' := 𝒯.pure.U) (O' := 𝒯.pure.O) (D := Call univ)
    (fun t => by rw [comp_U, pure_U, ← mul_assoc, ← (cV _).eq, mul_assoc, Call_N, mul_assoc])
    (fun t => by rw [comp_O, pure_O, (cO t).eq]) 𝒯.q 0
  refine (LinearMap.congr_fun r _).trans (congrArg (run 𝒯.pure.U 𝒯.pure.O 0 𝒯.q) ?_)
  refine (LinearMap.congr_fun (cV 0).eq _).symm.trans (congrArg (𝒯.V 0) ?_)
  refine (Call_start 𝒯.i univ).trans ?_
  simp only [mem_univ, if_true]; rfl
theorem exact_pr (p : W → (Pt → Val) → Prop) :
    ‖pj (fun b => p b.1.1 b.2) 𝒯.comp.φ‖ ^ 2 = ‖pj (fun b => p b.1.1 b.2) 𝒯.pure.φ‖ ^ 2 := by
  rw [← exact, ← (Call_uni univ).norm]
  exact congrArg (‖·‖ ^ 2) (LinearMap.congr_fun (Call_comm fun x _ => pjW_Cs p _).eq _).symm
/-- If the log is true in the purified run, the compressed cells hold it except with chance 2k/N. -/
theorem logged (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k)
    (tr : ∀ b, 𝒯.pure.φ b ≠ 0 → ∀ x, log b.1.1 x ≠ none → b.1.2 x = log b.1.1 x) :
    ‖pj (fun b => ∃ x, log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) 𝒯.comp.φ‖ ^ 2 ≤ 2 * k / Fintype.card Y := by
  refine (pj_union (fun b h => h) _).trans ?_
  have c := pj_count (fun x (b : B2 W X Y Pt Val) => log b.1.1 x ≠ none) (fun b => by convert hk b.1.1) 𝒯.comp.φ
  rw [𝒯.comp.φ_norm, mul_one] at c
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
    ((mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 / Fintype.card Y by positivity)).trans_eq (by ring)))
  have cm : Commute (pj fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) (Call (univ.erase x)) :=
    Call_comm fun x' h => (at' fun _ => x').pj_op (fun b v => by
      simp only [at', Function.update_of_ne (mem_erase.1 h).1.symm]) _
  have z : pj (fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none ∧ b.1.2 x ≠ log b.1.1 x) (Cx x 𝒯.comp.φ) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← (Call_uni (univ.erase x)).norm, ← Module.End.mul_apply, ← cm.eq,
      Module.End.mul_apply, ← Module.End.mul_apply (Call _), Call_erase, 𝒯.exact,
      pj_supp (q := fun _ => False) fun b hb => ⟨fun h => h.2 (tr b hb x h.1), False.elim⟩, pj_false fun _ => not_false]
    simp
  have r := rec_cell (at' fun _ => x) (tg := fun b : B2 W X Y Pt Val => log b.1.1 x) (fun _ _ => rfl)
    (χ := Cx x 𝒯.comp.φ) fun b h1 h2 => by
      have := congrArg (· b) z
      simp only [pj_ap] at this
      rwa [if_pos ⟨h1, h2⟩] at this
  rw [show (at' fun _ => x).op sw (Cx x 𝒯.comp.φ) = 𝒯.comp.φ from LinearMap.congr_fun (sw_inv _) _,
    show pj (fun b : B2 W X Y Pt Val => log b.1.1 x ≠ none) (Cx x 𝒯.comp.φ) = Cx x (pj _ 𝒯.comp.φ) from
      LinearMap.congr_fun (pjW_Cs (fun w _ => log w x ≠ none) _).eq _, show ‖Cx x _‖ ^ 2 = _ from (sw_uni _).norm _] at r
  exact r

/-- The state on W after t rounds with fixed contents D of the name cells and g of the coin cells. -/
def vec (D : DB X Y) (g : Pt → Val) : ℕ → W → ℂ
  | 0 => (𝒯.v 0).mulVec 𝒯.i
  | t + 1 => (𝒯.v (t + 1)).mulVec ((𝒯.n t D).mulVec ((𝒯.o t g).mulVec (vec D g t)))
/-- The final state of the real run with the functions H and g. -/
def real (H : X → Y) (g : Pt → Val) : W → ℂ := 𝒯.vec (fun x => some (H x)) g 𝒯.q
/-- The chance of p(w, g) in the real run with uniform independent functions H, g. -/
def Pr (p : W → (Pt → Val) → Prop) : ℝ :=
  (∑ H : X → Y, ∑ g, ∑ w, if p w g then ‖𝒯.real H g w‖ ^ 2 else 0) / (Fintype.card (X → Y) * Fintype.card (Pt → Val))
theorem pure_vec (t : ℕ) : ∀ b : B2 W X Y Pt Val, run 𝒯.pure.U 𝒯.pure.O 0 t (𝒯.V 0 𝒯.pure.init) b
    = 𝒯.vec b.1.2 b.2 t b.1.1 * ((∏ x, plus (b.1.2 x)) * (√(Fintype.card (Pt → Val)))⁻¹ : ℝ) := by
  induction t with
  | zero => intro b; simp only [run, Module.End.one_apply, V, onW_ap, pure, start, vec, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  | succ t ih =>
    intro b
    rw [run_succ', Nat.zero_add, pure_U, pure_O]
    simp only [Module.End.mul_apply]
    generalize run 𝒯.pure.U 𝒯.pure.O 0 t (𝒯.V 0 𝒯.pure.init) = χ at ih
    simp only [V, N, O, onW_ap, ih, vec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
theorem pure_φ (b : B2 W X Y Pt Val) :
    𝒯.pure.φ b = 𝒯.vec b.1.2 b.2 𝒯.q b.1.1 * ((∏ x, plus (b.1.2 x)) * (√(Fintype.card (Pt → Val)))⁻¹ : ℝ) := 𝒯.pure_vec _ b
theorem pure_supp {b : B2 W X Y Pt Val} (h : 𝒯.pure.φ b ≠ 0) :
    ∃ H : X → Y, (b.1.2 = fun x => some (H x)) ∧ 𝒯.real H b.2 b.1.1 ≠ 0 := by
  rw [pure_φ, mul_ne_zero_iff] at h
  obtain ⟨H, e⟩ := Two.full (D := b.1.2) fun z => h.2 (by simp [z])
  exact ⟨H, e, by rw [real, ← e]; exact h.1⟩
theorem pure_pr (p : W → (Pt → Val) → Prop) : ‖pj (fun b => p b.1.1 b.2) 𝒯.pure.φ‖ ^ 2 = 𝒯.Pr p := by
  have c : (0 : ℝ) ≤ Fintype.card (Pt → Val) := Nat.cast_nonneg _
  rw [pj_norm, Fintype.sum_prod_type_right, Pr, Finset.sum_comm (s := (univ : Finset (X → Y))), Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type_right, Finset.sum_div]
  symm
  refine Fintype.sum_of_injective (fun (H : X → Y) x => some (H x))
    (fun H H' e => funext fun x => Option.some_injective _ (congrFun e x)) _ _ (fun D hD => ?_) fun H => ?_
  · refine Finset.sum_eq_zero fun w _ => ?_
    have : 𝒯.pure.φ ((w, D), g) = 0 := by
      by_contra k; obtain ⟨H, e, -⟩ := 𝒯.pure_supp k; exact hD ⟨H, e.symm⟩
    simp [this]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · simp only [pure_φ, real, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, plus, Option.elim,
        ← Finset.prod_pow, inv_pow, Real.sq_sqrt c, Real.sq_sqrt (cardY (Y := Y)).le]
      rw [Finset.prod_const, card_univ, Fintype.card_fun (β := Y)]
      push_cast
      rw [div_eq_mul_inv, mul_inv, inv_pow]
    · simp
/-- W and the coin cells of the compressed run have their real law. -/
theorem comp_pr (p : W → (Pt → Val) → Prop) : ‖pj (fun b => p b.1.1 b.2) 𝒯.comp.φ‖ ^ 2 = 𝒯.Pr p :=
  (𝒯.exact_pr p).trans (𝒯.pure_pr p)
theorem comp_supp {b : B2 W X Y Pt Val} (h : 𝒯.comp.φ b ≠ 0) : ∃ H : X → Y, 𝒯.real H b.2 b.1.1 ≠ 0 := by
  by_contra c
  have e := 𝒯.exact_pr fun w g => w = b.1.1 ∧ g = b.2
  rw [pj_supp (x := 𝒯.pure.φ) (q := fun _ => False) fun b' hb => ⟨fun k => by
      obtain ⟨H, -, n⟩ := 𝒯.pure_supp hb
      exact c ⟨H, k.1 ▸ k.2 ▸ n⟩, False.elim⟩, pj_false fun _ => not_false, LinearMap.zero_apply, norm_zero,
    zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at e
  have := congrArg (· b) e
  simp only [pj_ap, and_self, if_true] at this
  exact h this
/-- The log is true in the real run. -/
def True' (log : W → DB X Y) : Prop := ∀ H g w, 𝒯.real H g w ≠ 0 → ∀ x y, log w x = some y → H x = y
/-- Flags in W: cl t is the register of coin layer t+1; it and all later steps keep it.  In the real run at most
d flags are unset. -/
structure Fl (d : ℕ) where
  cl : ℕ → W → Option (Finset Pt)
  ko : ∀ i t, i ≤ t → t < 𝒯.q → ∀ g w w', 𝒯.o t g w w' ≠ 0 → cl i w = cl i w'
  kn : ∀ i t, i ≤ t → t < 𝒯.q → ∀ D w w', 𝒯.n t D w w' ≠ 0 → cl i w = cl i w'
  kv : ∀ i t, i ≤ t → t < 𝒯.q → ∀ w w', 𝒯.v (t + 1) w w' ≠ 0 → cl i w = cl i w'
  unset : ∀ H g w, 𝒯.real H g w ≠ 0 → ((range 𝒯.q).filter fun t => cl t w = none).card ≤ d
variable {𝒯} in
def Fl.flags {d : ℕ} (f : 𝒯.Fl d) : LayerBudget.Flags 𝒯.comp d where
  cl t a := f.cl t a.1
  diag i t h ht v := by
    rw [comp_O, comp_U]
    have c := pjW_Call (X := X) (Y := Y) (fun w (_ : Pt → Val) => f.cl i w = v) univ
    exact ⟨pj_onW fun D g w w' ne => by simp only [f.ko i t h ht g w w' ne],
      Commute.mul_right (pj_onW fun D g w w' ne => by simp only [f.kv i t h ht w w' ne])
        ((c.mul_right (pj_onW fun D g w w' ne => by simp only [f.kn i t h ht D w w' ne])).mul_right c)⟩
  unset b hb := by
    obtain ⟨H, n⟩ := 𝒯.comp_supp hb
    convert f.unset H _ _ n; rfl
variable {𝒯} in
/-- The budget for the points in 𝒵.  A set flag lists the points of 𝒵 that the layer asks (so a layer that asks
another oracle has the flag ∅).  Layer t+1 asks at most wd t points of 𝒵, Q in all.  In the real run the layers with
unset flag have widths of sum at most q, and those with set flag ask at most qc points of 𝒵. -/
structure Fl.Bud {d : ℕ} (f : 𝒯.Fl d) (𝒵 : Finset Pt) (q qc Q : ℕ) : Prop where
  use : ∀ z ∈ 𝒵, ∀ t w s, f.cl t w = some s → (z ∈ 𝒯.asks t w ↔ z ∈ s)
  wd : ∃ wd : ℕ → ℕ, (∀ t w, (𝒵 ∩ 𝒯.asks t w).card ≤ wd t) ∧ ∑ t ∈ range 𝒯.q, wd t ≤ Q ∧
    ∀ H g w, 𝒯.real H g w ≠ 0 → ∑ t ∈ (range 𝒯.q).filter fun t => f.cl t w = none, wd t ≤ q
  few : ∀ H g w, 𝒯.real H g w ≠ 0 → (𝒵.filter fun z => ∃ t < 𝒯.q, ∃ s, f.cl t w = some s ∧ z ∈ s).card ≤ qc
variable {𝒯} in
theorem Fl.Bud.bud {d q qc Q : ℕ} {f : 𝒯.Fl d} {𝒵 : Finset Pt} (h : f.Bud 𝒵 q qc Q) : f.flags.Bud 𝒵 q qc Q where
  use z hz t a := h.use z hz t a.1
  wd := h.wd.imp fun wd k => ⟨fun t a => k.1 t a.1, k.2.1, fun b hb => by
    obtain ⟨H, n⟩ := 𝒯.comp_supp hb
    convert k.2.2 H _ _ n <;> rfl⟩
  few b hb := by
    obtain ⟨H, n⟩ := 𝒯.comp_supp hb
    convert h.few H _ _ n <;> rfl
/-- No flag set: all layers are quantum. -/
def plainFl : 𝒯.Fl 𝒯.q where
  cl _ _ := none
  ko _ _ _ _ _ _ _ _ := rfl
  kn _ _ _ _ _ _ _ _ := rfl
  kv _ _ _ _ _ _ _ := rfl
  unset _ _ _ _ := (Finset.card_filter_le _ _).trans (card_range _).le
theorem plain_bud (𝒵 : Finset Pt) {k : ℕ} (h : ∀ t w, (𝒯.asks t w).card ≤ k) : 𝒯.plainFl.Bud 𝒵 (𝒯.q * k) 0 (𝒯.q * k) :=
  ⟨fun _ _ _ _ _ e => (nomatch e), ⟨fun _ => k, fun t w => (Finset.card_le_card inter_subset_right).trans (h t w),
    by simp, fun _ _ _ _ => by simp [plainFl]⟩, fun _ _ _ _ => by simp [plainFl]⟩
theorem pj_N (t : ℕ) (p : Finset X → DB X Y → (Pt → Val) → Prop) :
    Commute (pj fun b : B2 W X Y Pt Val => p (𝒯.nad t b.1.1) b.1.2 b.2) (𝒯.N t) :=
  pj_onW fun D g w w' ne => by simp only [𝒯.keep t D w w' ne]
/-- On the address set s the compressed layer swaps the cells of s only. -/
theorem block (t : ℕ) (s : Finset X) : Call univ * 𝒯.N t * Call univ * (pj fun b => 𝒯.nad t b.1.1 = s)
    = Call s * 𝒯.N t * Call s * pj fun b => 𝒯.nad t b.1.1 = s := by
  have u : (Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) = Call s * Call sᶜ := by
    rw [← union_compl s]; exact Finset.noncommProd_union_of_disjoint disjoint_compl_right _ _
  have c : Commute (Call sᶜ : S2 W X Y Pt Val →ₗ[ℂ] _) (Call s) := Call_comm fun x _ => (Call_comm fun x' _ => Cx_comm x x').symm
  have a : 𝒯.N t * (pj fun b => 𝒯.nad t b.1.1 = s)
      = onW fun D _ => Matrix.of fun w w' => if 𝒯.nad t w' = s then 𝒯.n t D w w' else 0 := by
    ext u b
    simp only [Module.End.mul_apply, N, onW_ap, pj_ap, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  have d : Commute (𝒯.N t * pj fun b => 𝒯.nad t b.1.1 = s) (Call sᶜ) := Call_comm fun x hx => by
    rw [a]
    refine (Cx_onW x fun D v => funext fun _ => Matrix.ext fun w w' => ?_).symm
    simp only [Matrix.of_apply]
    split_ifs with e
    exacts [𝒯.nloc t D x v w w' (e ▸ mem_compl.1 hx), rfl]
  rw [mul_assoc, mul_assoc _ (Call s), ← (pjW_Call (fun w _ => 𝒯.nad t w = s) univ).eq,
    ← (pjW_Call (fun w _ => 𝒯.nad t w = s) s).eq, ← mul_assoc, ← mul_assoc, mul_assoc (Call univ), mul_assoc (Call s), u,
    mul_assoc (Call s), ← d.eq, ← c.eq, mul_assoc, mul_assoc, ← mul_assoc (Call sᶜ), Call_sq, one_mul, mul_assoc (Call s)]
theorem blk_ap (t : ℕ) (j : Finset X × (Pt → Val)) (v : S2 W X Y Pt Val) :
    pj (fun b => (𝒯.nad t b.1.1, b.2) = j) ((Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) v)
      = Call j.1 (𝒯.N t (Call j.1 (pj (fun b => (𝒯.nad t b.1.1, b.2) = j) v))) := by
  have c := pjW_Call (X := X) (Y := Y) (fun w g => (𝒯.nad t w, g) = j) univ
  rw [← Module.End.mul_apply, ((c.mul_right (𝒯.pj_N t fun s _ g => (s, g) = j)).mul_right c).eq,
    ← pj_mul_of' (p := fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2) = j) (q := fun b => 𝒯.nad t b.1.1 = j.1)
      fun b e => congrArg Prod.fst e, ← mul_assoc, block]
  rfl
theorem near {Lab : Type} [Fintype Lab] (t : ℕ) (lab : (Pt → Val) → DB X Y → Lab) {c : ℝ}
    (h : ∀ g s, s.card ≤ 𝒯.wd t → Near (fun l => (PD fun D => lab g D = l : S2 W X Y Pt Val →ₗ[ℂ] _)) (Call s) c) :
    Near (fun l => pj fun b => lab b.2 b.1.2 = l) (Call univ * 𝒯.N t * Call univ) (2 * c) := by
  have c0 := (h (Classical.arbitrary _) ∅ (Nat.zero_le _)).1
  refine ⟨by positivity, fun v => ?_⟩
  rw [← pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) v, Finset.mul_sum,
    Finset.sum_congr rfl fun l _ => (pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) _).symm, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases k : j.1.card ≤ 𝒯.wd t
  · have n := (((h j.2 j.1 k).mul (Near.of_comm fun l => 𝒯.pj_N t fun _ D _ => lab j.2 D = l) (Call_uni _) (𝒯.N_uni t)).mul
      (h j.2 j.1 k) ((Call_uni _).mul (𝒯.N_uni t)) (Call_uni _)).2 (pj (fun b => (𝒯.nad t b.1.1, b.2) = j) v)
    rw [add_zero, ← two_mul] at n
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) n
    have e : ∀ u : S2 W X Y Pt Val, pj (fun b => (𝒯.nad t b.1.1, b.2) = j) (pj (fun b => lab b.2 b.1.2 = l) u)
        = PD (fun D => lab j.2 D = l) (pj (fun b => (𝒯.nad t b.1.1, b.2) = j) u) := fun u => by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, pj_mul, pj_mul]
      congr 1
      exact pj_congr fun b => and_comm.trans (and_congr_left fun e => by rw [← e])
    rw [map_sub, e, blk_ap, blk_ap, e]; rfl
  · rw [pj_false (p := fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2) = j) fun b e => k (e ▸ 𝒯.wide t b.1.1)]; simp
/-- The name queries before layer t+1, and σ = Σ √(wd j). -/
def tot (t : ℕ) : ℕ := ∑ j ∈ range t, 𝒯.wd j
def σ : ℝ := ∑ j ∈ range 𝒯.q, √(𝒯.wd j)
theorem rep_step (t : ℕ) {j : ℕ} {v : S2 W X Y Pt Val} (h : ∀ b, v b ≠ 0 → nfill b.1.2 ≤ j) :
    (∀ b, (Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val) v b ≠ 0 → nfill b.1.2 ≤ j + 𝒯.wd t) ∧
    ‖PD Rep ((Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) (PD (fun D => ¬ Rep D) v))‖
      ≤ 2 * √(2 * 𝒯.wd t * (j + 2 * 𝒯.wd t) / Fintype.card Y) * ‖v‖ := by
  have kC : ∀ (s : Finset X) (u : S2 W X Y Pt Val), (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ∀ b, Call s u b ≠ 0 → nfill (off s b.1.2) ≤ j := fun s u k => pj_fix_iff.1 ((LinearMap.congr_fun (Call_comm (s := s)
    fun x hx => PD_Cx (q := fun D => nfill (off s D) ≤ j) fun D v => by rw [off_upd hx]).eq u).trans
      (congrArg (Call s) (pj_fix_iff.2 k)))
  have kN : ∀ (s : Finset X) (u : S2 W X Y Pt Val), (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ∀ b, 𝒯.N t u b ≠ 0 → nfill (off s b.1.2) ≤ j := fun s u k => pj_fix_iff.1 ((LinearMap.congr_fun
    (𝒯.pj_N t fun _ D _ => nfill (off s D) ≤ j).eq u).trans (congrArg (𝒯.N t) (pj_fix_iff.2 k)))
  constructor
  · intro b hb
    refine (nfill_off (𝒯.nad t b.1.1) _).2.trans (add_le_add (kC _ _ (kN _ _ (kC _
      (pj (fun b' => (𝒯.nad t b'.1.1, b'.2) = (𝒯.nad t b.1.1, b.2)) v)
      fun b hb => (nfill_off _ _).1.trans (h b (pj_ne hb).2))) b ?_) (𝒯.wide t _))
    rwa [← 𝒯.blk_ap t (𝒯.nad t b.1.1, b.2), pj_ap, if_pos rfl]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = √(2 * 𝒯.wd t * (j + 2 * 𝒯.wd t) / Fintype.card Y) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ Real.sqrt_nonneg _
  have gr : ∀ s : Finset X, s.card ≤ 𝒯.wd t → ∀ u : S2 W X Y Pt Val, (∀ b, u b ≠ 0 → nfill (off s b.1.2) ≤ j) →
      ‖PD Rep (Call s u)‖ ≤ ‖PD Rep u‖ + ε * ‖u‖ := fun s hs u k => by
    have a := rep_call hs (j := j) (v := PD (fun D => ¬ Rep D) u) fun b hb => ⟨k b (pj_ne hb).2, (pj_ne hb).1⟩
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 * 𝒯.wd t * (j + 2 * 𝒯.wd t) / Fintype.card Y by positivity), ← hε, ← mul_pow,
      pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero] at a
    nth_rw 1 [show u = PD Rep u + PD (fun D => ¬ Rep D) u by rw [PD, PD, pj_not]; simp]
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (((pj_proj _).le' _).trans_eq (uni_eq (Call_uni s) _))
      (a.trans (mul_le_mul_of_nonneg_left ((pj_proj _).le' u) ε0)))
  rw [← hε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((pj_proj fun b : B2 W X Y Pt Val => ¬ Rep b.1.2).le' v) (by positivity))
  have h' : ∀ b, PD (fun D => ¬ Rep D) v b ≠ 0 → nfill b.1.2 ≤ j ∧ ¬ Rep b.1.2 := fun b hb => ⟨h b (pj_ne hb).2, (pj_ne hb).1⟩
  generalize PD (fun D => ¬ Rep D) v = x at h'
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    ← pj_parts (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)) x, Finset.mul_sum,
    ← pj_parts fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases k : i.1.card ≤ 𝒯.wd t
  · rw [← Module.End.mul_apply (pj _), pj_comm, Module.End.mul_apply, blk_ap, ← mul_pow]
    have s0 : ∀ b, pj (fun b => (𝒯.nad t b.1.1, b.2) = i) x b ≠ 0 → nfill b.1.2 ≤ j ∧ ¬ Rep b.1.2 :=
      fun b hb => h' b (pj_ne hb).2
    generalize pj (fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2) = i) x = y at s0
    have s1 := fun b hb => (nfill_off i.1 _).1.trans (s0 b hb).1
    have a := gr _ k y s1
    have b := gr _ k _ (kN _ _ (kC _ y s1))
    rw [pj_zero (v := y) fun b hb => (s0 b hb).2] at a
    rw [show PD Rep (𝒯.N t (Call i.1 y)) = 𝒯.N t (PD Rep (Call i.1 y)) from
      LinearMap.congr_fun (𝒯.pj_N t fun _ D _ => Rep D).eq _, uni_eq (𝒯.N_uni t), uni_eq (𝒯.N_uni t),
      uni_eq (Call_uni _)] at b
    exact pow_le_pow_left₀ (norm_nonneg _) (b.trans (by linarith)) 2
  · rw [pj_false (p := fun b : B2 W X Y Pt Val => (𝒯.nad t b.1.1, b.2) = i) fun b e => k (e ▸ 𝒯.wide t b.1.1)]; simp
def ψ (t : ℕ) : S2 W X Y Pt Val := run 𝒯.comp.U 𝒯.comp.O 0 t (𝒯.V 0 𝒯.comp.init)
theorem rep_ind (t : ℕ) : ‖𝒯.ψ t‖ = 1 ∧ PD (fun D => nfill D ≤ 𝒯.tot t) (𝒯.ψ t) = 𝒯.ψ t ∧
    ‖PD Rep (𝒯.ψ t)‖ ≤ ∑ j ∈ range t, 2 * √(2 * 𝒯.wd j * (𝒯.tot j + 2 * 𝒯.wd j) / Fintype.card Y) := by
  have cV : ∀ t q x, PD q (𝒯.V t x) = 𝒯.V t (PD q x) := fun t q => Two.pjD (fun D _ => q D) _
  have cO : ∀ t q x, PD q (𝒯.O t x) = 𝒯.O t (PD q x) := fun t q => Two.pjD (fun D _ => q D) _
  induction t with
  | zero =>
    have s : ∀ b, 𝒯.comp.init b ≠ 0 → ∀ x, b.1.2 x = none := fun b hb x => by
      by_contra c
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
      refine hb ?_
      simp only [comp, start]
      rw [Finset.prod_eq_zero (mem_univ x) (by simp [e, bot])]; simp
    simp only [ψ, run, Module.End.one_apply, cV, uni_eq (𝒯.V_uni 0)]
    exact ⟨𝒯.comp.unit, congrArg _ (pj_fix_iff.2 fun b hb => by simp [nfill, s b hb]),
      (pj_zero fun b hb => by simp [Rep, s b hb]).trans_le (by simp)⟩
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rw [show 𝒯.ψ (t + 1) = 𝒯.V (t + 1) ((Call univ * 𝒯.N t * Call univ : S2 W X Y Pt Val →ₗ[ℂ] _) (𝒯.O t (𝒯.ψ t))) by
      rw [ψ, run_succ', Nat.zero_add, comp_U, comp_O]; rfl]
    rw [← uni_eq (𝒯.O_uni t)] at i1 i3
    rw [← cO] at i3
    have j2 := (cO t _ _).trans (congrArg _ i2)
    generalize 𝒯.O t (𝒯.ψ t) = χ at *
    have st := 𝒯.rep_step t (pj_fix_iff.1 j2)
    rw [cV, cV, uni_eq (𝒯.V_uni _), uni_eq (𝒯.V_uni _), uni_eq (𝒯.N'_uni t), Finset.sum_range_succ, tot,
      Finset.sum_range_succ]
    refine ⟨i1, congrArg _ (pj_fix_iff.2 st.1), ?_⟩
    rw [show χ = PD Rep χ + PD (fun D => ¬ Rep D) χ by rw [PD, PD, pj_not]; simp, map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add ((((pj_proj _).le' _).trans_eq (uni_eq (𝒯.N'_uni t) _)).trans i3)
      (st.2.trans_eq (by rw [i1, mul_one])))
theorem rep : ‖pj (fun b => Rep b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q / Fintype.card Y := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((𝒯.rep_ind 𝒯.q).2.2.trans (Finset.sum_le_sum
    (g := fun j => √(𝒯.wd j) * (2 * √(4 * 𝒯.tot 𝒯.q / Fintype.card Y))) fun j hj => ?_)) 2).trans_eq ?_
  · have a : 𝒯.tot (j + 1) ≤ 𝒯.tot 𝒯.q := Finset.sum_le_sum_of_subset (range_subset_range.2 (mem_range.1 hj))
    rw [tot, Finset.sum_range_succ, ← tot] at a
    have b : (𝒯.tot j + 2 * 𝒯.wd j : ℝ) ≤ 2 * 𝒯.tot 𝒯.q := by
      exact_mod_cast (by omega : 𝒯.tot j + 2 * 𝒯.wd j ≤ 2 * 𝒯.tot 𝒯.q)
    rw [mul_left_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((show _ ≤ 2 * 𝒯.wd j * (2 * 𝒯.tot 𝒯.q) / (Fintype.card Y : ℝ) by
      gcongr).trans_eq (by ring))) two_pos.le
  · rw [← Finset.sum_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity), σ]; ring
theorem record (pl : X → Pl) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k)
    (tr : ∀ b, 𝒯.pure.φ b ≠ 0 → ∀ x, log b.1.1 x ≠ none → b.1.2 x = log b.1.1 x) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q) / Fintype.card Y := by
  rw [add_div]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add (𝒯.logged log hk tr) 𝒯.rep)
  by_contra c
  push Not at c
  refine h fun x y e => ?_
  have e' : b.1.2 x = some y := (c.1 x (by simp [e])).trans e
  rw [lk, ← Finset.min_singleton]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun a => ?_, fun a => by rw [a]; exact ⟨rfl, e'⟩⟩
  by_contra ne
  exact c.2 ⟨x', x, ne, by simp [a.2], a.2.trans e'.symm⟩

theorem record' (pl : X → Pl) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q) / Fintype.card Y :=
  𝒯.record pl log hk fun b hb x ne => by
    obtain ⟨H, e, n⟩ := 𝒯.pure_supp hb
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
    rw [e, hy, ← tr H _ _ n x y hy]

end Wide

variable {Lab : Type} [Fintype Lab] {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ) (𝒯 : Wide W X Y Pt Val)
/-- The first reading bound. -/
theorem Reading.near1 (z : Pt) (t : ℕ) : Near (fun l => pj fun b => R.val z b = l) (Call univ * 𝒯.N t * Call univ)
    (2 * (𝒯.wd t * (2 * √(Γ / Fintype.card Y)))) :=
  𝒯.near t (fun g D => (R.rd z g).eval (lk pl D)) fun g s hs => Near.mono (c := s.card * (2 * √(Γ / Fintype.card Y))) (by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact (Near.of_comm fun l => Commute.one_right _).mono (by simp)
    | insert x s hx ih =>
      rw [show (Call (insert x s) : S2 W X Y Pt Val →ₗ[ℂ] _) = Cx x * Call s from
        Finset.noncommProd_insert_of_notMem _ _ _ _ hx, card_insert_of_notMem hx]
      exact ((near_sw (ℓ := at' fun _ => x) (lab := fun b : B2 W X Y Pt Val => (R.rd z g).eval (lk pl b.1.2)) (Γ := Γ)
        (fun b => by
          have := (Tr.few pl b.1.2 x (R.rd z g)).trans (R.few _ _ _ _)
          exact_mod_cast this) (Nat.cast_nonneg _)).mul ih (sw_uni _) (Call_uni s)).mono (le_of_eq (by push_cast; ring)))
    (by gcongr)
/-- The value lists all answers; a place π is asked at most lam π times; the lam of the lookups sum to at most Λ. -/
structure Reading.Lists (lam : Pl → ℝ) (Λ : ℝ) : Prop where
  pos : ∀ π, 0 < lam π
  lists : ∀ z g, (R.rd z g).Lists
  wt : ∀ z g, (R.rd z g).Wt lam Λ
  few : ∀ z g D π, ((R.rd z g).count (lk pl D) π : ℝ) ≤ lam π
variable {R} in
/-- The reading bound for values that list their answers. -/
theorem Reading.Lists.near {lam : Pl → ℝ} {Λ : ℝ} (h : R.Lists lam Λ) (z : Pt) (t : ℕ) :
    Near (fun l => pj fun b => R.val z b = l) (Call univ * 𝒯.N t * Call univ) (2 * √(10 * Λ * 𝒯.wd t / Fintype.card Y)) :=
  𝒯.near t (fun g D => (R.rd z g).eval (lk pl D)) fun g _ hs => tree_near h.pos hs (h.lists z g) (h.wt z g) (h.few z g)
/-- ρ bounds N times the square of the summed jumps: by the first reading bound, or by the bound for listed answers. -/
def Reading.Res (ρ : ℝ) : Prop :=
  16 * Γ * (𝒯.tot 𝒯.q : ℝ) ^ 2 ≤ ρ ∨ ∃ lam Λ, 0 ≤ Λ ∧ R.Lists lam Λ ∧ 40 * Λ * 𝒯.σ ^ 2 ≤ ρ
variable {R 𝒯} in
theorem Reading.Res.labels {ρ : ℝ} (h : R.Res 𝒯 ρ) : ∃ (c : ℕ → ℝ) (Λ : LayerBudget.Labels 𝒯.comp Lab c), Λ.lab = R.val ∧
    (∑ t ∈ range 𝒯.comp.q, c (t + 1)) ^ 2 ≤ ρ / Fintype.card Y := by
  have mk : ∀ c : ℕ → ℝ, (∀ z t, Near (fun l => pj fun b => R.val z b = l) (Call univ * 𝒯.N t * Call univ) (c t)) →
      ∃ Λ : LayerBudget.Labels 𝒯.comp Lab fun t => c (t - 1), Λ.lab = R.val := fun c n =>
    ⟨{ lab := R.val
       own := fun z a g v => by simp only [Reading.val, R.own]
       query := fun t _ z l => by rw [𝒯.comp_O]; exact pj_onW fun _ _ _ _ _ => Iff.rfl
       step := fun t _ z => by
        rw [𝒯.comp_U]
        exact ((Near.of_comm fun l => pj_onW fun _ _ _ _ _ => Iff.rfl).mul (n z t) (𝒯.V_uni _) (𝒯.N'_uni t)).mono
          (zero_add _).le }, rfl⟩
  rcases h with h | ⟨lam, Λ, Λ0, l, h⟩
  · obtain ⟨L, e⟩ := mk _ (R.near1 𝒯)
    refine ⟨_, L, e, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h cardY.le)⟩
    simp only [Nat.add_sub_cancel, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Wide.tot, Nat.cast_sum, show 𝒯.comp.q = 𝒯.q from rfl]; ring
  · obtain ⟨L, e⟩ := mk _ (l.near 𝒯)
    refine ⟨_, L, e, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h cardY.le)⟩
    simp only [Nat.add_sub_cancel, mul_div_right_comm (10 * Λ),
      Real.sqrt_mul (show 0 ≤ 10 * Λ / (Fintype.card Y : ℝ) by positivity), ← Finset.mul_sum]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Wide.σ, show 𝒯.comp.q = 𝒯.q from rfl]; ring
variable {𝒯} {d q qc Q : ℕ} (f : 𝒯.Fl d)
theorem kappaW {rb ϵ k g p ρ : ℝ} (hρ : R.Res 𝒯 ρ) (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : f.Bud 𝒵 q qc Q)
    (hq : q ≤ d * g ^ 2) (shows : Pt → W → Prop) (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √(ρ * (min 1 (2 * √p + p) * Q) / Fintype.card Y)) ^ 2
        + (2 * k + 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q) / Fintype.card Y := by
  obtain ⟨c, Λ, e, hc⟩ := hρ.labels
  have a := Λ.bad f.flags hr hg hϵ B.bud hq (fun z a => shows z a.1) (fun a => by convert hshow a.1) ok0 ne p0 hp
    Bad sub hB
  rw [e] at a
  replace a := a.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Real.sqrt_le_sqrt
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (div_mul_eq_mul_div _ _ _)))) 2)
  rw [sub_le_iff_le_add', ← 𝒯.comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl ((pj_le_or (fun b h => h) _).trans
    (add_le_add a (𝒯.record' pl log hk tr))))
  by_contra c
  push Not at c
  exact c.1 h c.2.2 (RB b h c.2.2 c.2.1)

end QueryEngine
