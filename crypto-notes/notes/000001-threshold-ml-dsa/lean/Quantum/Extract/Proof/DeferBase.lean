import Quantum.Extract.Statement.Moves
import Quantum.Extract.Proof.InductionGentle
import Quantum.Extract.Proof.CellsPass
/-! # Plans of extractions as labels of databases

A plan that runs on one database has a path of answers. The path changes with a new entry only if the entry has one of the
marks that the path asked for. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Defer
open Classical Common Matrix Function Textbook Reset Induct
open scoped ENNReal
variable {C T Q Y B α σ G G' ι : Type} {R : Q → Type} {S : Regs}

/-- w answers. -/
def Path (C : Type) : ℕ → Type | 0 => Unit | w + 1 => Option C × Path C w
instance pathFintype [Fintype C] : ∀ w, Fintype (Path C w)
  | 0 => inferInstanceAs (Fintype Unit)
  | w + 1 => have := pathFintype w; inferInstanceAs (Fintype (Option C × Path C w))
theorem sum_path [Fintype C] {M : Type} [AddCommMonoid M] {w} (f : Path C (w + 1) → M) :
    ∑ π, f π = ∑ v : Option C, ∑ π : Path C w, f (v, π) := Fintype.sum_prod_type (α₁ := Option C) (α₂ := Path C w) f
def follow [Inhabited B] : (w : ℕ) → Plan C T B → Path C w → B
  | w + 1, .ask _ k, π => follow w (k π.1) π.2
  | _, .ret b, _ => b
  | _, _, _ => default
def marks : (w : ℕ) → Plan C T B → Path C w → List T
  | w + 1, .ask τ k, π => τ :: marks w (k π.1) π.2
  | _, _, _ => []
theorem marks_length : ∀ (w : ℕ) (p : Plan C T B) (π : Path C w), (marks w p π).length ≤ w
  | 0, p, _ => by cases p <;> exact le_rfl
  | w + 1, .ask τ k, π => Nat.succ_le_succ (marks_length w _ _)
  | _ + 1, .ret _, _ => Nat.zero_le _
  | _ + 1, .draw .., _ => Nat.zero_le _
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
def trace : (w : ℕ) → Plan C T B → DB C Y → Path C w
  | 0, _, _ => ()
  | w + 1, .ask τ k, D => (first mark τ D, trace w (k (first mark τ D)) D)
  | w + 1, .ret b, D => (none, trace w (.ret b) D)
  | w + 1, .draw p k, D => (none, trace w (.draw p k) D)
theorem first_update {τ : T} {c : C} {D : DB C Y} {y : Y} (hD : D c = none) (n : mark c y ≠ τ) :
    first mark τ (update D c (some y)) = first mark τ D := by
  refine congrArg Finset.min (Finset.filter_congr fun c' _ => ?_)
  by_cases e : c' = c
  · subst e; simp [hD, n]
  · simp only [update_of_ne e]
theorem trace_update {c : C} {D : DB C Y} {y : Y} (hD : D c = none) : ∀ (w : ℕ) (p : Plan C T B),
    (¬ ∃ τ ∈ marks w p (trace mark w p D), mark c y = τ) → trace mark w p (update D c (some y)) = trace mark w p D
  | 0, _, _ => rfl
  | w + 1, .ask τ k, n => by
    have e := first_update mark hD fun e : mark c y = τ => n ⟨τ, List.mem_cons_self, e⟩
    show (first mark τ _, trace mark w (k (first mark τ _)) _) = (first mark τ D, trace mark w (k (first mark τ D)) D)
    rw [e]
    exact congrArg _ (trace_update hD w _ fun ⟨τ', a, b⟩ => n ⟨τ', List.mem_cons_of_mem _ a, b⟩)
  | w + 1, .ret b, _ => congrArg (Prod.mk none) (trace_update hD w _ (by cases w <;> simp [marks]))
  | w + 1, .draw p k, _ => congrArg (Prod.mk none) (trace_update hD w _ (by cases w <;> simp [marks]))
theorem pj_pj (P P' : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : pj P (pj P' φ) = pj (fun D => P' D ∧ P D) φ :=
  funext fun z => by simp only [pj_apply]; by_cases a : P (db z) <;> by_cases b : P' (db z) <;> simp [a, b]
theorem pj_congr {P P' : DB C Y → Prop} (h : ∀ D, P D ↔ P' D) (φ : (regs S C Y).Basis → ℂ) : pj P φ = pj P' φ := by
  rw [show P = P' from funext fun D => propext (h D)]
theorem pj_const (p : Prop) (φ : (regs S C Y).Basis → ℂ) : pj (fun _ => p) φ = if p then φ else 0 :=
  funext fun z => by rw [pj_apply]; split_ifs <;> rfl
/-- A plan's run is a measurement of its path. -/
theorem form_plan [Inhabited B] (host : (x : Q) → σ → PMF (R x × σ)) (val φ) (K : B → Player S C T Y R α) (L s) :
    ∀ (w : ℕ) (p : Plan C T B), Law.Plain (fun _ => true) p w → ∀ χ, (compress mark (after p.code K) L).form host val φ χ s =
      ∑ π, (compress mark (K (follow w p π)) L).form host val φ (pj (trace mark w p · = π) χ) s
  | 0, .ret b, _, χ => by
    refine ((Fintype.sum_unique (ι := Unit) _).trans (congrArg (fun χ => Tree.form host val φ (compress mark (K b) L) χ s) ?_)).symm
    exact (pj_congr (P' := fun _ => True) (fun D => iff_true_intro rfl) χ).trans ((pj_const _ χ).trans (if_pos trivial))
  | w + 1, .ret b, _, χ => by
    rw [form_plan host val φ K L s w (.ret b) trivial χ, sum_path, Finset.sum_eq_single none]
    · refine Finset.sum_congr rfl fun π _ => ?_
      refine congrArg₂ (fun t χ => Tree.form host val φ (compress mark (K t) L) χ s) (by cases w <;> rfl)
        (pj_congr (fun D => ⟨fun e => congrArg (Prod.mk none) e, fun e => (Prod.mk.inj e).2⟩) χ)
    · intro v _ hv
      refine Finset.sum_eq_zero fun π _ => ?_
      refine (congrArg (fun χ => Tree.form host val φ _ χ s) ((pj_congr (P' := fun _ => False)
        (fun D => iff_false_intro fun e => hv (Prod.mk.inj e).1.symm) χ).trans ((pj_const _ χ).trans (if_neg id)))).trans (form_zero ..)
    · simp
  | _, .draw .., h, _ => h.elim
  | 0, .ask .., h, _ => absurd h.2.1 (lt_irrefl 0)
  | w + 1, .ask τ k, h, χ => by
    show (compress mark (.ask (.extract τ) fun v => after (Plan.code (k v)) K) L).form host val φ χ s = _
    rw [compress, Induct.form_measuring, sum_path]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [form_plan host val φ K L s w (k v) (h.2.2 v)]
    refine Finset.sum_congr rfl fun π _ => congrArg₂ (fun t χ => Tree.form host val φ t χ s) rfl ?_
    refine (pj_pj _ _ χ).trans (pj_congr (fun D => ?_) χ)
    exact ⟨fun ⟨a, b⟩ => by subst a; exact congrArg (Prod.mk _) b, fun e => by
      obtain ⟨a, b⟩ := Prod.mk.inj e; subst a; exact ⟨rfl, b⟩⟩

/-- The label changes with a new entry only at the marks that it lists. -/
def Asks (E : G → List T) (lab : DB C Y → G) : Prop :=
  ∀ c (D : DB C Y) y, D c = none → (¬ ∃ τ ∈ E (lab D), mark c y = τ) → lab (update D c (some y)) = lab D
theorem Asks.inside [Fintype G] {E : G → List T} {lab : DB C Y → G} (h : Asks mark E lab) {γ : ℝ} (rare : Rare mark γ) {l : ℕ}
    (hl : ∀ g, (E g).length ≤ l) (c : C) : ∃ P, Inside lab c P (l * γ) := by
  refine ⟨fun D => ∃ y, D c = some y ∧ ∃ τ ∈ E (lab (update D c none)), mark c y = τ, fun D hD => ⟨by simp [hD], ?_⟩, fun D k => ?_⟩
  · refine (Induct.share_mono (P' := fun y => ∃ τ ∈ E (lab D), mark c y = τ) fun y ⟨y', a, b⟩ => ?_).trans
      ((share_le_sum _ _ fun τ _ => rare.2 c τ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl _) rare.1))
    obtain rfl : y = y' := by simpa using a
    rwa [update_idem, ← hD, update_eq_self] at b
  · cases e : D c with
    | none => rw [← e, update_eq_self]
    | some y =>
      have := h c (update D c none) y (update_self ..) fun p => k ⟨y, e, p⟩
      rwa [update_idem, ← e, update_eq_self] at this
theorem Asks.more {E : G → List T} {lab : DB C Y → G} (h : Asks mark E lab) (w : ℕ) (p : Plan C T B) :
    Asks mark (fun g : G × Path C w => marks w p g.2 ++ E g.1) fun D => (lab D, trace mark w p D) := fun c D y hD n =>
  Prod.ext (h c D y hD fun ⟨τ, a, b⟩ => n ⟨τ, List.mem_append_right _ a, b⟩)
    (trace_update mark hD w p fun ⟨τ, a, b⟩ => n ⟨τ, List.mem_append_left _ a, b⟩)

variable [Fintype G] [Fintype ι] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ : (regs S C Y).Basis → ℂ) (u : DB C Y → ι)
/-- The early run measures u, and the label is refined. -/
theorem dist_refine : dist (fun D => (lab D, u D)) (fun g : G × ι => pj (u · = g.2) (a g.1)) ψ = dist lab a ψ := by
  unfold Induct.dist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_mass_pj u (a g - _)]
  refine Finset.sum_congr rfl fun v _ => congrArg _ (funext fun z => ?_)
  simp only [Pi.sub_apply, pj_apply, Prod.mk.injEq]
  by_cases e1 : lab (db z) = g <;> by_cases e2 : u (db z) = v <;> simp [e1, e2]
/-- Both runs measure u. -/
theorem dist_both : ∑ v, dist lab (fun g => pj (u · = v) (a g)) (pj (u · = v) ψ) = dist lab a ψ := by
  unfold Induct.dist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_mass_pj u (a g - _)]
  refine Finset.sum_congr rfl fun v _ => congrArg _ (funext fun z => ?_)
  simp only [Pi.sub_apply, pj_apply]
  by_cases e1 : lab (db z) = g <;> by_cases e2 : u (db z) = v <;> simp [e1, e2]
/-- The late run measures u, which the label fixes. -/
theorem dist_kept (tr : G → ι) (h : ∀ D, u D = tr (lab D)) :
    ∑ v, dist lab (fun g => if tr g = v then a g else 0) (pj (u · = v) ψ) = dist lab a ψ := by
  unfold Induct.dist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (tr g)]
  · refine congrArg _ (funext fun z => ?_)
    simp only [Pi.sub_apply, pj_apply, if_true, h]
    by_cases e1 : lab (db z) = g <;> simp [e1]
  · intro v _ hv
    refine mass_eq_zero.2 (funext fun z => ?_)
    simp only [Pi.sub_apply, pj_apply, if_neg hv.symm, h]
    by_cases e1 : lab (db z) = g <;> simp [e1, hv.symm]
  · simp
/-- Branches join by Minkowski's inequality. -/
theorem join {K L₀ a₁ b₁ a₂ b₂ : ℝ≥0∞} {x y : ι → ℝ≥0∞} {m n e : ι → ℝ} {r M₁ M₂ X Z : ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (he : ∀ i, 0 ≤ e i) (hr : 0 ≤ r) (e1 : ∑ i, m i = M₁) (e2 : ∑ i, n i = M₂) (hX : √(∑ i, e i) ≤ X) (hZ : X + r * √M₂ ≤ Z)
    (h : ∀ i, Both K L₀ a₁ b₁ a₂ b₂ (x i) (y i) (.ofReal (m i)) (.ofReal (n i)) (.ofReal ((√(e i) + r * √(n i)) ^ 2))) :
    Both K L₀ a₁ b₁ a₂ b₂ (∑ i, x i) (∑ i, y i) (.ofReal M₁) (.ofReal M₂) (.ofReal (Z ^ 2)) := by
  have := Both.sum h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hm i, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hn i,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, e1, e2] at this
  exact this.more (ENNReal.ofReal_le_ofReal ((Induct.sum_sq_le _ _ he hn hr hX e2).trans
    (pow_le_pow_left₀ (add_nonneg ((Real.sqrt_nonneg _).trans hX) (by positivity)) hZ 2)))
end Quantum.Extract.Defer
