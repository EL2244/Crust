import Common.Tools.Coupled
/-! # Hidden values on a tape

A tape holds one uniform value for each label of a finite set. The first world knows the values, and the second draws them late. -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal

section Tape
variable {L B : Type} [Fintype B] [Nonempty B] {F : Set L} (fin : F.Finite)
/-- Uniform values on the labels of `F`. -/
def tape (B : Type) [Fintype B] [Nonempty B] {F : Set L} (fin : F.Finite) : PMF (L → B) :=
  have := fin.fintype
  (Common.unif (F → B)).map fun t c => if h : c ∈ F then t ⟨c, h⟩ else Classical.arbitrary B
/-- The values on any set of labels may be drawn anew. -/
theorem tape_again (A : Set L) (g : (L → B) → ℝ≥0∞) :
    mean (tape B fin) g = mean (tape B fin) fun τ => mean (tape B fin) fun σ => g (A.piecewise τ σ) := by
  have := fin.fintype
  let A' : Set F := {c | c.1 ∈ A}
  let e : (F → B) × (F → B) → (F → B) × (F → B) := fun x => (A'.piecewise x.1 x.2, A'.piecewise x.2 x.1)
  have inv : Involutive e := fun x => by
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;> by_cases h : c ∈ A' <;> simp [e, h]
  simp only [tape, mean_map]
  let ext (t : F → B) (c : L) : B := if h : c ∈ F then t ⟨c, h⟩ else Classical.arbitrary B
  have := mean_unif_equiv inv.toPerm fun x => g (ext x.1)
  simp only [mean_unif_prod, mean_const] at this
  convert this.symm using 6 with τ σ
  funext c
  by_cases h : c ∈ F <;> by_cases a : c ∈ A <;> simp [ext, e, A', h, a]
/-- The values at distinct labels are uniform. -/
theorem tape_part {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → L) (inj : Injective e) (mem : ∀ i, e i ∈ F) :
    (tape B fin).map (· ∘ e) = Common.unif (ι → B) := by
  have := fin.fintype
  let e' : ι → F := fun i => ⟨e i, mem i⟩
  have inj' : Injective e' := fun i j h => inj (congrArg Subtype.val h)
  let u : ι ⊕ ↥(Set.range e')ᶜ ≃ F := ((Equiv.ofInjective e' inj').sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  let v : (ι → B) × (↥(Set.range e')ᶜ → B) ≃ (F → B) := (Equiv.sumArrowEquivProdArrow ..).symm.trans (u.arrowCongr (.refl _))
  refine ext_mean fun g => ?_
  simp only [tape, mean_map]
  have := mean_unif_congr v fun t => g (t ∘ e')
  have hv (x) : v x ∘ e' = x.1 := funext fun i => by
    have : u.symm (e' i) = .inl i := u.symm_apply_eq.2 rfl
    simp [v, this]; rfl
  simp only [hv, mean_unif_prod, mean_const] at this
  convert this.symm using 4 with t
  funext i; simp [e', mem]
theorem tape_two {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι → L) (e' : κ → L)
    (inj : Injective (Sum.elim e e')) (mem : ∀ i, e i ∈ F) (mem' : ∀ i, e' i ∈ F) (g : (ι → B) → (κ → B) → ℝ≥0∞) :
    mean (tape B fin) (fun τ => g (τ ∘ e) (τ ∘ e')) = mean (Common.unif _) fun a => mean (Common.unif _) (g a) := by
  have := congrArg (mean · fun t => g (t ∘ .inl) (t ∘ .inr)) (tape_part (B := B) fin _ inj (Sum.rec mem mem'))
  rw [mean_map, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow ι κ B).symm, mean_unif_prod] at this
  exact this
theorem tape_point {c : L} (mem : c ∈ F) (b : B) : mean (tape B fin) (fun σ => ind (σ c = b)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have := congrArg (mean · fun t => ind (t = fun _ => b)) (tape_part (B := B) fin (fun _ : Unit => c) (fun _ _ _ => rfl) fun _ => mem)
  rw [mean_map, mean_ind_eq, unif_apply] at this
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one] at this
  rw [← this]; congr 1; funext σ; exact ind_congr ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
end Tape

section Keeps
variable {S₀ S₁ Q α : Type} {R : Q → Type}
/-- A bound `best` on tests of the first world's state, given the state of the second, and a sum `paid` that is already counted. -/
structure Gauge (S₀ S₁ : Type) where
  best : S₁ → (S₀ → ℝ≥0∞) → ℝ≥0∞
  paid : S₁ → ℝ≥0∞
  mixes : ∀ {β : Type} (l : PMF β) s (g : β → S₀ → ℝ≥0∞), best s (fun t => mean l fun b => g b t) ≤ mean l fun b => best s (g b)
variable (X : Gauge S₀ S₁)
/-- A step of both worlds that costs `c`, and whose results meet `ok`. -/
def Gauge.Keeps (ok : α → Prop) (c : ℝ≥0∞) (p₀ : S₀ → PMF (α × S₀)) (p₁ : S₁ → PMF (α × S₁)) : Prop :=
  ∀ s (G₀ : α × S₀ → ℝ≥0∞) (G₁ : α × S₁ → ℝ≥0∞), (∀ r, G₀ r ≤ 1) →
    (∀ r : α × S₁, ok r.1 → X.best r.2 (fun t => G₀ (r.1, t)) ≤ G₁ r + X.paid r.2) →
    X.best s (fun t => mean (p₀ t) G₀) ≤ mean (p₁ s) G₁ + X.paid s + c
/-- The calls cost at most the given sum on each path whose answers meet `ok`. -/
def Costs {α : Type} (ok : (x : Q) → R x → Prop) (c : Q → ℝ≥0∞) : Prog Q R α → ℝ≥0∞ → Prop
  | .ret _, _ => True
  | .draw l k, e => ∀ b ∈ l.support, Costs ok c (k b) e
  | .ask x k, e => ∃ e', c x + e' ≤ e ∧ ∀ r, ok x r → Costs ok c (k r) e'
variable {ok : (x : Q) → R x → Prop} {c : Q → ℝ≥0∞}
theorem Costs.mono {p : Prog Q R α} {e e'} (h : Costs ok c p e) (le : e ≤ e') : Costs ok c p e' := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k => exact h.imp fun _ a => ⟨a.1.trans le, a.2⟩
theorem Costs.bind {β : Type} {p : Prog Q R α} {f : α → Prog Q R β} {e e'} (h : Costs ok c p e) (hf : ∀ a, Costs ok c (f a) e') :
    Costs ok c (p >>= f) (e + e') := by
  induction p generalizing e with
  | ret a => exact (hf a).mono le_add_self
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    obtain ⟨d, le, h⟩ := h
    exact ⟨d + e', by rw [← add_assoc]; gcongr, fun r hr => ih r (h r hr)⟩
theorem Costs.of_calls {o o' : Q → Bool} {a b : ℝ≥0∞} (hc : ∀ x, c x ≤ (o x).toNat * a + (o' x).toNat * b) {p : Prog Q R α} {q m : ℕ}
    (hq : Law.Calls o p q) (hm : Law.Calls o' p m) : Costs ok c p (q * a + m * b) := by
  induction p generalizing q m with
  | ret => trivial
  | draw l k ih => exact fun y hy => ih y (hq y hy) (hm y hy)
  | ask x k ih =>
    refine ⟨_, (add_le_add_left (hc x) _).trans (le_of_eq ?_), fun r _ => ih r (hq.2 r) (hm.2 r)⟩
    conv_rhs => rw [← Nat.sub_add_cancel hq.1, ← Nat.sub_add_cancel hm.1]
    push_cast; ring
theorem Gauge.run {h₀ : (x : Q) → S₀ → PMF (R x × S₀)} {h₁ : (x : Q) → S₁ → PMF (R x × S₁)}
    (step : ∀ x, X.Keeps (ok x) (c x) (h₀ x) (h₁ x)) {p : Prog Q R α} {e} (hp : Costs ok c p e) :
    X.Keeps (fun _ => True) e (lawWith h₀ p) (lawWith h₁ p) := by
  intro s G₀ G₁ one le
  induction p generalizing s e with
  | ret y => simp only [lawWith, mean_pure]; exact (le (y, s) trivial).trans le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    refine (X.mixes ..).trans ((mean_mono _ fun y hy => ih y (hp y hy) s).trans ?_)
    rw [mean_add_const, mean_add_const]
  | ask x k ih =>
    obtain ⟨d, sum, hp⟩ := hp
    simp only [lawWith, mean_bind]
    refine (step x s (fun r => mean (lawWith h₀ (k r.1) r.2) G₀) (fun r => mean (lawWith h₁ (k r.1) r.2) G₁ + d)
      (fun _ => mean_le_one _ one) fun r hr => (ih r.1 (hp _ hr) r.2).trans (le_of_eq (by ring))).trans ?_
    rw [mean_add_const]
    refine le_trans (le_of_eq (by ring)) (add_le_add_right sum _)
end Keeps

end Glaze.Game.Argument.Salted
