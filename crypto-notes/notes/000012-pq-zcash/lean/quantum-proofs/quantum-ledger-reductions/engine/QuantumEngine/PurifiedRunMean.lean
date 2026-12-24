import QuantumEngine.CompressedRepeats
/-! The purified run is the mean over random functions; readings under Cons. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]

namespace Two
variable (𝒯 : Two W X Y Pt Val)
/-- The state on W after t rounds with fixed contents D of the name cells and g of the coin cells. -/
def vec (D : DB X Y) (g : Pt → Val) : ℕ → W → ℂ
  | 0 => (𝒯.v 0).mulVec 𝒯.i
  | t + 1 => (𝒯.v (t + 1)).mulVec ((qm (𝒯.nad t) (𝒯.n t) D).mulVec ((𝒯.o t g).mulVec (vec D g t)))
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
theorem full {D : DB X Y} (h : ∏ x, plus (D x) ≠ 0) : ∃ H : X → Y, D = fun x => some (H x) := by
  have : ∀ x, ∃ y, D x = some y := fun x => Option.ne_none_iff_exists'.1 fun e =>
    h (Finset.prod_eq_zero (mem_univ x) (by simp [e, plus]))
  choose H hH using this
  exact ⟨H, funext hH⟩
theorem pure_supp {b : B2 W X Y Pt Val} (h : 𝒯.pure.φ b ≠ 0) :
    ∃ H : X → Y, (b.1.2 = fun x => some (H x)) ∧ 𝒯.real H b.2 b.1.1 ≠ 0 := by
  rw [pure_φ, mul_ne_zero_iff] at h
  obtain ⟨H, e⟩ := full (D := b.1.2) fun z => h.2 (by simp [z])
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
theorem record' {Pl : Type} [LinearOrder X] (pl : X → Pl) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 32 / 9 * 𝒯.q ^ 3) / Fintype.card Y :=
  𝒯.record pl log hk fun b hb x ne => by
    obtain ⟨H, e, n⟩ := 𝒯.pure_supp hb
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ne
    rw [e, hy, ← tr H _ _ n x y hy]

/-- Flags in W: cl t is the register of coin layer t+1; it and all later steps keep it.  In the real run at most
d flags are unset. -/
structure Fl (d : ℕ) where
  cl : ℕ → W → Option (Finset Pt)
  ko : ∀ i t, i ≤ t → t < 𝒯.q → ∀ g w w', 𝒯.o t g w w' ≠ 0 → cl i w = cl i w'
  kn : ∀ i t, i ≤ t → t < 𝒯.q → ∀ D w w', qm (𝒯.nad t) (𝒯.n t) D w w' ≠ 0 → cl i w = cl i w'
  kv : ∀ i t, i ≤ t → t < 𝒯.q → ∀ w w', 𝒯.v (t + 1) w w' ≠ 0 → cl i w = cl i w'
  unset : ∀ H g w, 𝒯.real H g w ≠ 0 → ((range 𝒯.q).filter fun t => cl t w = none).card ≤ d
variable {𝒯} in
def Fl.flags {d : ℕ} (f : 𝒯.Fl d) : LayerBudget.Flags 𝒯.comp d where
  cl t a := f.cl t a.1
  diag i t h ht v := by
    rw [comp_O, comp_U]
    have c := pjW_Cs (Y := Y) (fun w (_ : Pt → Val) => f.cl i w = v) (𝒯.nad t)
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
end Two

variable {Pl L L' : Type}
/-- Run t, then the reading chosen by its value. -/
def Tr.bind : Tr Pl X Y L → (L → Tr Pl X Y L') → Tr Pl X Y L'
  | .ret l, f => f l
  | .ask π y k, f => .ask π y fun x => (k x).bind f
theorem Tr.eval_bind (lk : Pl → Y → WithTop X) (t : Tr Pl X Y L) (f : L → Tr Pl X Y L') :
    (t.bind f).eval lk = (f (t.eval lk)).eval lk := by
  induction t with
  | ret l => rfl
  | ask π y k ih => exact ih _
theorem Tr.count_bind (lk : Pl → Y → WithTop X) (π : Pl) (t : Tr Pl X Y L) (f : L → Tr Pl X Y L') :
    (t.bind f).count lk π = t.count lk π + (f (t.eval lk)).count lk π := by
  induction t with
  | ret l => simp [Tr.bind, Tr.count, Tr.eval]
  | ask π y k ih => simp only [Tr.bind, Tr.count, Tr.eval, ih, add_assoc]
/-- Every lookup finds a call. -/
def Tr.found (lk : Pl → Y → WithTop X) : Tr Pl X Y L → Prop
  | .ret _ => True
  | .ask π y k => lk π y ≠ ⊤ ∧ (k (lk π y)).found lk
theorem Tr.eval_log [LinearOrder X] {pl : X → Pl} {log D : DB X Y} (c : Cons pl log D) (t : Tr Pl X Y L)
    (f : t.found (lk pl log)) : t.eval (lk pl D) = t.eval (lk pl log) := by
  induction t with
  | ret l => rfl
  | ask π y k ih =>
    obtain ⟨x, e⟩ := WithTop.ne_top_iff_exists.1 f.1
    have m := (mem_filter.1 (Finset.mem_of_min e.symm)).2
    rw [Tr.eval, Tr.eval, ← ih _ f.2, ← e, ← m.1, c x y m.2]

end QueryEngine
