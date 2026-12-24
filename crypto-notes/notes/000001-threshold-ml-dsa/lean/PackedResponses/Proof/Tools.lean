import Common.Tools.Given
import Common.Tools.Law
import Common.Tools.GaussReject
/-! # General lemmas: hosts that read a hidden value, affine maps of uniform values and hidden entries -/
set_option linter.unusedSectionVars false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal
variable {Q α β S Ω Ω' : Type} {R : Q → Type}

/-! ## Hosts whose state follows the calls alone -/
/-- The host that answers by f and moves its state by nx. -/
def host (nx : S → Q → S) (f : S → (x : Q) → R x) (x : Q) (s : S) : PMF (R x × S) := pure (f s x, nx s x)
/-- The calls of a fixed list with their answers. -/
def trace (nx : S → Q → S) (f : S → (x : Q) → R x) : S → List Q → List (Σ x, R x)
  | _, [] => []
  | s, x :: xs => ⟨x, f s x⟩ :: trace nx f (nx s x) xs
theorem mean_host_ask (nx : S → Q → S) (f : S → (x : Q) → R x) (x : Q) (k : R x → Prog Q R α) (s : S) (φ : α × S → ℝ≥0∞) :
    mean (lawWith (host nx f) (.ask x k) s) φ = mean (lawWith (host nx f) (k (f s x)) (nx s x)) φ := by
  simp [lawWith, host]

theorem weights_eq (nx : S → Q → S) (f : Ω → S → (x : Q) → R x) (f' : Ω' → S → (x : Q) → R x) (φ : α × S → ℝ≥0∞)
    (A : Prog Q R α) (s : S) (μ : Ω → ℝ≥0∞) (μ' : Ω' → ℝ≥0∞)
    (h : ∀ xs τ, ∑' ω, μ ω * ind (trace nx (f ω) s xs = τ) = ∑' ω, μ' ω * ind (trace nx (f' ω) s xs = τ)) :
    ∑' ω, μ ω * mean (lawWith (host nx (f ω)) A s) φ = ∑' ω, μ' ω * mean (lawWith (host nx (f' ω)) A s) φ := by
  induction A generalizing s μ μ' with
  | ret a =>
    have := h [] []
    simp only [trace, ind, if_true, mul_one] at this
    simp only [lawWith, mean_pure, ENNReal.tsum_mul_right, this]
  | draw p k ih =>
    have e {Ω : Type} (μ : Ω → ℝ≥0∞) (g : Ω → _ → ℝ≥0∞) : ∑' ω, μ ω * mean p (g ω) = mean p fun b => ∑' ω, μ ω * g ω b := by
      simp only [mean, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun b => tsum_congr fun ω => mul_left_comm ..
    simp only [lawWith, mean_bind, e]
    exact congrArg _ (funext fun b => ih b s μ μ' h)
  | ask x k ih =>
    have e {Ω : Type} (μ : Ω → ℝ≥0∞) (a : Ω → R x) (g : Ω → R x → ℝ≥0∞) :
        ∑' ω, μ ω * g ω (a ω) = ∑' r, ∑' ω, (μ ω * ind (a ω = r)) * g ω r := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun ω => ?_
      rw [tsum_eq_single (a ω) fun r hr => by rw [ind_neg (Ne.symm hr)]; simp, ind_pos rfl, mul_one]
    simp only [mean_host_ask]
    rw [e μ (fun ω => f ω s x) fun ω r => mean (lawWith (host nx (f ω)) (k r) (nx s x)) φ,
      e μ' (fun ω => f' ω s x) fun ω r => mean (lawWith (host nx (f' ω)) (k r) (nx s x)) φ]
    refine tsum_congr fun r => ih r _ _ _ fun xs τ => ?_
    have := h (x :: xs) (⟨x, r⟩ :: τ)
    simpa only [trace, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, ind_and, mul_assoc] using this

/-- If all fixed lists of calls get answers of one law, then so do all adversaries. -/
theorem adaptive (nx : S → Q → S) (f : Ω → S → (x : Q) → R x) (f' : Ω' → S → (x : Q) → R x) (p : PMF Ω) (p' : PMF Ω') (s : S)
    (h : ∀ xs, p.map (fun ω => trace nx (f ω) s xs) = p'.map fun ω => trace nx (f' ω) s xs) (A : Prog Q R α) :
    (p.bind fun ω => lawWith (host nx (f ω)) A s) = p'.bind fun ω => lawWith (host nx (f' ω)) A s := ext_mean fun φ => by
  rw [mean_bind, mean_bind]
  refine weights_eq nx f f' φ A s p p' fun xs τ => ?_
  have := congrArg (fun l => mean l fun t => ind (t = τ)) (h xs)
  simp only [mean_map] at this
  exact this

/-! ## Affine maps -/
theorem eq_of_flat {p p' : PMF β} (h : ∀ x ∈ p.support, ∀ y ∈ p.support, p x = p y)
    (h' : ∀ x ∈ p'.support, ∀ y ∈ p'.support, p' x = p' y) (e : p.support = p'.support) : p = p' := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have key (p : PMF β) (hx : x₀ ∈ p.support) (h : ∀ x ∈ p.support, ∀ y ∈ p.support, p x = p y) :
      (∀ x, p x = p x₀ * ind (x ∈ p.support)) ∧ p x₀ = (∑' x, ind (x ∈ p.support))⁻¹ := by
    have a x : p x = p x₀ * ind (x ∈ p.support) := by
      by_cases c : x ∈ p.support
      · rw [ind_pos c, mul_one, h x c x₀ hx]
      · rw [ind_neg c, mul_zero, (PMF.apply_eq_zero_iff p x).2 c]
    refine ⟨a, ENNReal.eq_inv_of_mul_eq_one_left ?_⟩
    rw [← ENNReal.tsum_mul_left, ← tsum_congr a, p.tsum_coe]
  obtain ⟨a, b⟩ := key p hx₀ h
  obtain ⟨a', b'⟩ := key p' (e ▸ hx₀) h'
  ext x
  rw [a, a', b, b', e]

theorem given_true (p : PMF β) : given p (fun _ => True) = p := by
  have : p.toOuterMeasure {_x | True} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  ext x
  rw [given_apply (by rw [this]; exact one_ne_zero), this]; simp

section
variable {G G' : Type} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
/-- The set E is affine, and T keeps its fibres under shifts inside E. -/
def Affine (E : G → Prop) (T : G → β) : Prop := ∀ a b c, E a → E b → E c → E (a + c - b) ∧ (T a = T b → T (a + c - b) = T c)
theorem event_ne_zero {E : G → Prop} (h : ∃ a, E a) : (unif G).toOuterMeasure {a | E a} ≠ 0 :=
  event_ne_zero_iff.2 (h.imp fun a ha => ⟨ha, PMF.mem_support_uniformOfFintype a⟩)
theorem mem_image {E : G → Prop} (h : ∃ a, E a) (T : G → β) (y : β) :
    y ∈ ((given (unif G) E).map T).support ↔ ∃ a, E a ∧ T a = y := by
  rw [PMF.mem_support_map_iff]
  refine exists_congr fun a => and_congr_left fun _ => ⟨given_passes (event_ne_zero h), fun ha => ?_⟩
  rw [PMF.mem_support_iff, given_apply (event_ne_zero h), if_pos ha]
  exact mul_ne_zero (PMF.mem_support_uniformOfFintype a) (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
theorem Affine.flat {E : G → Prop} {T : G → β} (hT : Affine E T) (h : ∃ a, E a) :
    ∀ x ∈ ((given (unif G) E).map T).support, ∀ y ∈ ((given (unif G) E).map T).support,
      (given (unif G) E).map T x = (given (unif G) E).map T y := by
  intro x hx y hy
  obtain ⟨b, hb, rfl⟩ := (mem_image h T x).1 hx
  obtain ⟨c, hc, rfl⟩ := (mem_image h T y).1 hy
  rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
  refine (ENNReal.mul_right_inj (event_ne_zero h) (event_ne_top _ _)).1 ?_
  rw [mul_mean_given, mul_mean_given, ← mean_unif_equiv (Equiv.addRight (c - b)) fun a => if E a then ind (T a = T c) else 0]
  refine congrArg _ (funext fun a => ?_)
  have e : a + (c - b) + b - c = a := by abel
  have e' : a + (c - b) = a + c - b := by abel
  show (if E a then ind (T a = T b) else 0) = if E (a + (c - b)) then ind (T (a + (c - b)) = T c) else 0
  by_cases ha : E a
  · have := hT a b c ha hb hc
    rw [← e'] at this
    rw [if_pos ha, if_pos this.1]
    exact ind_congr ⟨this.2, fun t => by simpa only [e] using (hT _ c b this.1 hc hb).2 t⟩
  · rw [if_neg ha, if_neg fun t : E (a + (c - b)) => ha (by simpa only [e] using (hT _ c b t hc hb).1)]
/-- Two affine maps with one image have one law. -/
theorem Affine.law_eq {E : G → Prop} {E' : G' → Prop} {T : G → β} {T' : G' → β} (hT : Affine E T) (hT' : Affine E' T')
    (h : ∃ a, E a) (into : ∀ a, E a → ∃ a', E' a' ∧ T' a' = T a) (back : ∀ a', E' a' → ∃ a, E a ∧ T a = T' a') :
    (given (unif G) E).map T = (given (unif G') E').map T' := by
  have h' : ∃ a, E' a := h.elim fun a ha => (into a ha).imp fun _ => And.left
  refine eq_of_flat (hT.flat h) (hT'.flat h') (Set.ext fun y => ?_)
  rw [mem_image h, mem_image h']
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ into a ha, fun ⟨a, ha, e⟩ => e ▸ back a ha⟩
/-- A map that respects a + c - b. -/
def Aff {H : Type} [AddCommGroup H] (T : G → H) : Prop := ∀ a b c, T (a + c - b) = T a + T c - T b
theorem Aff.onto {H : Type} [AddCommGroup H] [Fintype H] {T : G → H} (hT : Aff T) (h : Surjective T) : (unif G).map T = unif H := by
  have := Affine.law_eq (E := fun _ : G => True) (E' := fun _ : H => True) (T := T) (T' := id)
    (fun a b c _ _ _ => ⟨trivial, fun e => by rw [hT, e]; abel⟩) (fun a b c _ _ _ => ⟨trivial, fun e => by
      simp only [id] at e ⊢; rw [e]; abel⟩) ⟨0, trivial⟩ (fun a _ => ⟨T a, trivial, rfl⟩) fun a _ => (h a).imp fun _ e => ⟨trivial, e⟩
  rwa [given_true, given_true, PMF.map_id] at this
end

/-! ## Equal until a bad call, and hidden entries -/
/-- The chance that some call is bad. -/
def hits (nx : S → Q → S) (f : S → (x : Q) → R x) (bad : S → Q → Prop) : Prog Q R α → S → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, s => mean p fun b => hits nx f bad (k b) s
  | .ask x k, s => if bad s x then 1 else hits nx f bad (k (f s x)) (nx s x)
theorem until_bad (nx : S → Q → S) {f g : S → (x : Q) → R x} {bad : S → Q → Prop} (h : ∀ s x, ¬ bad s x → g s x = f s x)
    {φ : α × S → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1) (A : Prog Q R α) (s : S) :
    mean (lawWith (host nx g) A s) φ ≤ mean (lawWith (host nx f) A s) φ + hits nx f bad A s := by
  induction A generalizing s with
  | ret a => exact le_self_add
  | draw p k ih => simp only [lawWith, mean_bind, hits, ← mean_add]; exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    rw [mean_host_ask, mean_host_ask, hits]
    split_ifs with b
    · exact (mean_le_one _ h1).trans le_add_self
    · rw [h s x b]; exact ih _ _

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
/-- The values τ at the known places, and v at the others. -/
def merge (K : I → Prop) (τ v : I → V) (i : I) : V := if K i then τ i else v i
theorem mean_merge {K K' : I → Prop} (h : ∀ i, K i → K' i) (τ : I → V) (g : (I → V) → ℝ≥0∞) :
    mean (unif (I → V)) (fun v => g (merge K τ v)) =
      mean (unif (I → V)) fun v => mean (unif (I → V)) fun w => g (merge K' (merge K τ v) w) := by
  let e : ((I → V) × (I → V)) ≃ ((I → V) × (I → V)) := Involutive.toPerm (fun x => (merge K' x.1 x.2, merge K' x.2 x.1))
    fun x => by ext i <;> by_cases c : K' i <;> simp [merge, c]
  rw [← mean_unif_prod (g := fun x : (I → V) × (I → V) => g (merge K' (merge K τ x.1) x.2))]
  have := mean_unif_equiv e fun x => g (merge K τ x.1)
  rw [mean_unif_prod (g := fun x : (I → V) × (I → V) => g (merge K τ x.1))] at this
  simp only [mean_const] at this
  rw [← this]
  refine congrArg _ (funext fun x => congrArg g (funext fun i => ?_))
  have hi := h i
  show merge K τ (merge K' x.1 x.2) i = merge K' (merge K τ x.1) x.2 i
  by_cases c : K i <;> by_cases c' : K' i <;> simp [merge, c, c']
  exact absurd (hi c) c'
/-- A host shows entries of a uniform vector as calls open them. If a marked call is bad with a chance of at most ε given
the open entries, and no other call is bad, then q marked calls hit with a chance of at most q ε. -/
theorem hidden (nx : S → Q → S) (f : (I → V) → S → (x : Q) → R x) (bad : (I → V) → S → Q → Prop) (shown : S → I → Prop)
    (mono : ∀ s x i, shown s i → shown (nx s x) i)
    (reads : ∀ v v' s x, (∀ i, shown (nx s x) i → v i = v' i) → f v s x = f v' s x) (c : Q → Bool) (ε : ℝ≥0∞)
    (rare : ∀ s x τ, mean (unif (I → V)) (fun v => ind (bad (merge (shown s) τ v) s x)) ≤ (c x).toNat * ε)
    (A : Prog Q R α) (q : ℕ) (hA : A.Calls c q) (s : S) (τ : I → V) :
    mean (unif (I → V)) (fun v => hits nx (f (merge (shown s) τ v)) (bad (merge (shown s) τ v)) A s) ≤ q * ε := by
  induction A generalizing s τ q with
  | ret a => simp [hits]
  | draw p k ih => simp only [hits]; rw [mean_comm]; exact mean_le _ fun b _ => ih b q (hA b) s τ
  | ask x k ih =>
    calc _ ≤ mean (unif (I → V)) fun v => ind (bad (merge (shown s) τ v) s x) +
          hits nx (f (merge (shown s) τ v)) (bad (merge (shown s) τ v)) (k (f (merge (shown s) τ v) s x)) (nx s x) := by
          refine mean_mono _ fun v _ => ?_
          rw [hits]
          split_ifs with b
          · rw [ind_pos b]; exact le_self_add
          · exact le_add_self
      _ ≤ (c x).toNat * ε + (q - (c x).toNat : ℕ) * ε := by
          rw [mean_add]
          refine add_le_add (rare s x τ) ?_
          rw [mean_merge (mono s x) τ fun u => hits nx (f u) (bad u) (k (f u s x)) (nx s x)]
          refine mean_le _ fun v _ => ?_
          have e w : f (merge (shown (nx s x)) (merge (shown s) τ v) w) s x = f (merge (shown s) τ v) s x :=
            reads _ _ s x fun i hi => if_pos hi
          simp only [e]
          exact ih _ _ (hA.2 _) _ _
      _ = q * ε := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hA.1]
end PackedResponses.Proof
