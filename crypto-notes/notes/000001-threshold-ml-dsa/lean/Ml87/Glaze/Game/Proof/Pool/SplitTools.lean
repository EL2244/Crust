import Ml87.Glaze.JointTest.Proof.Shares
import Ml87.Glaze.Common.Tools.CoupledDist
-- A copy of `Glaze.Game.Proof.Pool.SplitTools` at the constants of ML-DSA-87.
/-! # Exact couplings, cells with a common refinement, and vectors given their sum -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common Function Classical Finset JointTest
open scoped ENNReal

/-! ## Exact couplings -/
/-- A coupling with no factor and no error. -/
abbrev Exact {α β : Type} (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 0 p p'
namespace Exact
variable {α β α' β' γ σ τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β}
theorem weaken {Rel' : α → β → Prop} (c : Exact Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Exact Rel' p p' := c.mono h le_rfl le_rfl
theorem seq {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (c : Exact Rel p p')
    (c₂ : ∀ a b, Rel a b → Exact Rel₂ (f a) (f' b)) : Exact Rel₂ (p.bind f) (p'.bind f') := by simpa using c.bind c₂
theorem maps {f : α → α'} {g : β → β'} {Rel₂ : α' → β' → Prop} (c : Exact Rel p p') (h : ∀ a b, Rel a b → Rel₂ (f a) (g b)) :
    Exact Rel₂ (p.map f) (p'.map g) := (c.weaken h).map
theorem both (q : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ a, Rel (f a) (g a)) : Exact Rel (q.map f) (q.map g) :=
  maps (Coupled.refl q) fun a _ e => e ▸ h a
theorem eq {f : α → γ} {g : β → γ} (c : Exact (fun a b => f a = g b) p p') : p.map f = p'.map g :=
  Shares.pmf_eq_of_le fun b => by simpa using (Coupled.map (Rel := Eq) c).ratioLe b
/-- Hosts that answer alike on related states give one run. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Inv s t → Exact (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s : σ} {t : τ}
    (hs : Inv s t) : Exact (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact seq (Coupled.refl l) fun b _ e => e ▸ ih b hs
  | ask x k ih => exact seq (hh x s t hs) fun r r' e => by have := ih r.1 e.2; rw [← e.1]; exact this
/-- Two loops whose passes are coupled. -/
theorem loop {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {Inv : σ → τ → Prop} {m : ℕ}
    {E : Fin m → α → β → Prop} {f : Fin m → Prog Q R α} {f' : Fin m → Prog Q' R' β}
    (hh : ∀ k s t, Inv s t → Exact (fun r r' => E k r.1 r'.1 ∧ Inv r.2 r'.2) (lawWith h (f k) s) (lawWith h' (f' k) t))
    {s : σ} {t : τ} (hs : Inv s t) :
    Exact (fun r r' => (∀ k, E k (r.1 k) (r'.1 k)) ∧ Inv r.2 r'.2) (lawWith h (each m f) s) (lawWith h' (each m f') t) := by
  induction m generalizing s t with
  | zero => exact Coupled.pure ⟨fun k => k.elim0, hs⟩
  | succ m ih =>
    simp only [each_succ, lawWith_seq]
    refine seq (hh 0 s t hs) fun r r' e => seq (ih (fun k => hh k.succ) e.2) fun v v' e' => Coupled.pure ⟨fun k => ?_, e'.2⟩
    exact Fin.cases e.1 e'.1 k
end Exact

/-! ## Cells -/
section Cells
variable {L X Y Y' O Q α τ : Type} {A : O → Type} {R : Q → Type} {lab : O → L}
theorem under_cell (g : (x : Q) → τ → PMF (R x × τ)) (r : (o : O) → X → PMF (A o × X)) (o : O) (t : L → X) (u : τ) :
    under g (Cells.onCells lab r) (.inl o) (t, u) = (r o (t (lab o))).map fun a => (a.1, update t (lab o) a.2, u) := by
  simp only [under, Cells.onCells, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem under_pass (g : (x : Q) → τ → PMF (R x × τ)) (r : (o : O) → X → PMF (A o × X)) (x : Q) (t : L → X) (u : τ) :
    under g (Cells.onCells lab r) (.inr x) (t, u) = (g x u).map fun a => (a.1, t, a.2) := by
  simp only [under, Cells.onCells, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- One call of `r` commutes with the kernel `K` from the cells of `l`. -/
def Refines (K : Y → PMF X) (r : (o : O) → X → PMF (A o × X)) (l : (o : O) → Y → PMF (A o × Y)) : Prop :=
  ∀ o y, (K y).bind (r o) = (l o y).bind fun a => (K a.2).map (a.1, ·)
/-- A cell whose first content is drawn from `μ` at the first call. -/
def opened (μ : PMF X) (r : (o : O) → X → PMF (A o × X)) (o : O) (x : Option X) : PMF (A o × Option X) :=
  ((x.elim μ .pure).bind (r o)).map fun a => (a.1, some a.2)
theorem Refines.same {K : Y → PMF X} {r : (o : O) → X → PMF (A o × X)} {l : (o : O) → Y → PMF (A o × Y)} (h : Refines K r l) (y₀ : Y)
    (p : Prog (O ⊕ Q) (Two A R) α) : (Prod.fst <$> p.serve (Cells.onCells lab l) fun _ => y₀).Same
      (Prod.fst <$> p.serve (Cells.onCells lab (opened (K y₀) r)) fun _ => none) := by
  refine (Cells.same (l := opened (.pure y₀) l) (K := fun _ y => .pure (y.getD y₀)) (y₀ := none) (Inv := fun _ _ => True) (fun _ => rfl)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun o y _ => ?_) p).trans
    (Cells.same (K := fun _ y => y.elim (.pure none) fun y => (K y).map some) (Inv := fun _ _ => True) (fun _ => rfl)
      (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun o y _ => ?_) p).symm
  · cases y <;> simp only [opened, Option.elim, PMF.pure_bind, PMF.bind_map, comp_def, PMF.pure_map, Option.getD] <;>
      exact (PMF.bind_pure _).symm
  · cases y <;> simp only [opened, Option.elim, PMF.pure_bind, PMF.bind_map, comp_def, ← PMF.map_bind, h o, PMF.map_comp] <;>
      simp only [PMF.map_bind, PMF.map_comp, comp_def]
/-- **Two kinds of cells with a common refinement give one distribution.** -/
theorem Refines.meet {K : Y → PMF X} {K' : Y' → PMF X} {r : (o : O) → X → PMF (A o × X)} {l : (o : O) → Y → PMF (A o × Y)}
    {l' : (o : O) → Y' → PMF (A o × Y')} (h : Refines K r l) (h' : Refines K' r l') {y₀ : Y} {y₀' : Y'} (e : K y₀ = K' y₀')
    (p : Prog (O ⊕ Q) (Two A R) α) : (Prod.fst <$> p.serve (Cells.onCells lab l) fun _ => y₀).Same
      (Prod.fst <$> p.serve (Cells.onCells lab l') fun _ => y₀') := (h.same y₀ p).trans (e ▸ (h'.same y₀' p).symm)
/-- Calls on distinct cells are independent draws. -/
theorem loop_cells (g : (x : Q) → τ → PMF (R x × τ)) {B V : Type} (r : O → X → PMF (B × X)) {m : ℕ} (o : Fin m → O)
    (inj : Injective fun k => lab (o k)) (ν : PMF V) (φ : Fin m → V → B × X) (t : L → X) (u : τ)
    (h : ∀ k, r (o k) (t (lab (o k))) = ν.map (φ k)) :
    Exact (fun x a => (∀ k, a.2.1 (lab (o k)) = (φ k (x k)).2) ∧ (∀ ℓ, (∀ k, lab (o k) ≠ ℓ) → a.2.1 ℓ = t ℓ) ∧ a.2.2 = u)
      (each m fun _ => ν) (lawWith (under g (Cells.onCells (A := fun _ => B) lab r))
        (each m fun k => call (R := Two (fun _ => B) R) (.inl (o k))) (t, u)) := by
  induction m generalizing t with
  | zero => exact Coupled.pure ⟨fun k => k.elim0, fun _ _ => rfl, rfl⟩
  | succ m ih =>
    have ne (k : Fin m) : lab (o k.succ) ≠ lab (o 0) := fun e => Fin.succ_ne_zero k (inj e)
    simp only [each_succ, lawWith_seq, lawWith_call, under_cell, h 0, PMF.map_comp, PMF.bind_map]
    refine Exact.seq (Coupled.refl ν) fun v _ e => e ▸ Exact.seq (ih (fun k => o k.succ) (fun a b e => Fin.succ_injective _ (inj e))
      (fun k => φ k.succ) _ fun k => by rw [update_of_ne (ne k)]; exact h k.succ) fun x a e' =>
        Coupled.pure ⟨fun k => ?_, fun ℓ c => ?_, e'.2.2⟩
    · refine Fin.cases ?_ e'.1 k
      exact (e'.2.1 _ ne).trans (update_self ..)
    · exact (e'.2.1 _ fun k => c k.succ).trans (update_of_ne (c 0).symm ..)
end Cells

/-! ## Vectors given their sum -/
section Sums
variable {M G : Type} [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G]
/-- The vector `f` on `H`, with the place `j` set so that the sum is `v`. -/
def mend (H : Finset M) (j : M) (v : G) (f : M → G) (i : M) : G := if i ∈ H then if i = j then v - ∑ l ∈ H.erase j, f l else f i else 0
omit [Fintype M] [Fintype G] in
theorem sum_mend {H : Finset M} {j : M} (hj : j ∈ H) (v : G) (f : M → G) : ∑ i ∈ H, mend H j v f i = v := by
  rw [← add_sum_erase _ _ hj, sum_congr rfl fun i hi => show mend H j v f i = f i by
    simp [mend, mem_of_mem_erase hi, ne_of_mem_erase hi]]
  simp [mend, hj]
omit [Fintype M] [Fintype G] in
theorem mend_add {H : Finset M} {j : M} (hj : j ∈ H) (v : G) (f : M → G) {a : M → G} (ha : ∀ i ∉ H, a i = 0) :
    mend H j (v + ∑ i ∈ H, a i) (f + a) = mend H j v f + a := by
  funext i
  simp only [mend, Pi.add_apply]
  split_ifs with c e
  · subst e; rw [← add_sum_erase _ _ hj, sum_add_distrib]; abel
  · rfl
  · rw [ha i c, add_zero]
/-- The distribution lies on vectors that vanish outside `H`, and no shift inside `H` with the sum zero changes it. -/
structure Level (H : Finset M) (μ : PMF (M → G)) : Prop where
  zero : ∀ a ∈ μ.support, ∀ i ∉ H, a i = 0
  shift : ∀ δ : M → G, (∀ i ∉ H, δ i = 0) → ∑ i ∈ H, δ i = 0 → μ.map (· + δ) = μ
theorem Level.eq_bind {H : Finset M} {j : M} (hj : j ∈ H) {μ : PMF (M → G)} (h : Level H μ) :
    μ = (μ.map fun a => ∑ i ∈ H, a i).bind fun v => (Common.unif (M → G)).map (mend H j v) := by
  refine ext_mean fun φ => ?_
  have e (f : M → G) : mean μ φ = mean μ fun a => φ (a + mend H j 0 f) := by
    rw [← mean_map μ (· + mend H j 0 f), h.shift (mend H j 0 f) (fun i hi => if_neg hi) (sum_mend hj ..)]
  rw [← mean_const (Common.unif (M → G)) (mean μ φ), mean_congr _ fun f _ => e f, mean_comm, mean_bind, mean_map]
  refine mean_congr _ fun a ha => ?_
  rw [mean_map, ← mean_unif_equiv (Equiv.addRight a) fun f => φ (mend H j (∑ i ∈ H, a i) f)]
  refine mean_congr _ fun f _ => congrArg φ ?_
  have := mend_add hj 0 f (h.zero a ha)
  rw [zero_add] at this
  rw [Equiv.coe_addRight, this, add_comm]
/-- Level distributions with one distribution of the sum are equal. -/
theorem Level.eq {H : Finset M} {j : M} (hj : j ∈ H) {μ μ' : PMF (M → G)} (h : Level H μ) (h' : Level H μ')
    (e : (μ.map fun a => ∑ i ∈ H, a i) = μ'.map fun a => ∑ i ∈ H, a i) : μ = μ' := by
  rw [h.eq_bind hj, e, ← h'.eq_bind hj]
theorem unif_sum {H : Finset M} {j : M} (hj : j ∈ H) (c : G) :
    ((Common.unif (M → G)).map fun a => ∑ i ∈ H, a i + c) = Common.unif G := by
  refine ext_mean fun φ => ?_
  have e (x : G) : mean (Common.unif (M → G)) (fun a => φ (∑ i ∈ H, a i + c)) =
      mean (Common.unif (M → G)) fun a => φ (∑ i ∈ H, a i + c + x) := by
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single j x : M → G))]
    refine mean_congr _ fun a _ => congrArg φ ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, sum_add_distrib, sum_pi_single', if_pos hj]; abel
  rw [mean_map, ← mean_const (Common.unif G) (mean _ _), mean_congr _ fun x _ => e x, mean_comm,
    mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (∑ i ∈ H, a i + c)) φ, mean_const]
omit [Fintype M] [DecidableEq M] in
/-- A shift that keeps the test keeps the uniform distribution given the test. -/
theorem given_shift {test : G → Prop} (δ : G) (h : ∀ a, test (a + δ) ↔ test a) :
    (given (Common.unif G) test).map (· + δ) = given (Common.unif G) test := by
  by_cases z : (Common.unif G).toOuterMeasure {x | test x} = 0
  · rw [given_of_null z]; exact unif_map_equiv (Equiv.addRight δ)
  · refine PMF.ext fun b => ?_
    rw [PMF.map_apply, tsum_eq_single (b - δ) fun a ha => if_neg fun e => ha (by rw [e]; abel), if_pos (by abel), given_apply z,
      given_apply z, ← h (b - δ), sub_add_cancel, unif_apply, unif_apply]
end Sums
end Glaze.Game.Hybrid.Apart
