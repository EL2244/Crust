import Common.Tools.Law
import Common.Tools.StatDist
import Pingo.Engine.Proof.MiddleTools
/-! Runs behind gates, one-sided comparison of two hosts along links, and tables that are read cell by cell. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Function Classical
open scoped ENNReal
variable {Q α σ τ Z : Type} {R : Q → Type}

/-- The mean of `g`, where each step passes the value of the rest through the gate `γ`. -/
def val (h : (x : Q) → σ → PMF (R x × σ)) (γ : σ → σ → ℝ≥0∞ → ℝ≥0∞) (g : α → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret a, _ => g a
  | .draw p k, s => mean p fun b => val h γ g (k b) s
  | .ask x k, s => mean (h x s) fun r => γ s r.2 (val h γ g (k r.1) r.2)

/-- The open gate. -/
def free : σ → σ → ℝ≥0∞ → ℝ≥0∞ := fun _ _ y => y
/-- The gate that drops runs which leave `Good`. -/
def drop (Good : σ → Prop) : σ → σ → ℝ≥0∞ → ℝ≥0∞ := fun _ s' y => ind (Good s') * y
/-- The gate that also counts a run in full once it leaves `S`. -/
def gate (Good S : σ → Prop) : σ → σ → ℝ≥0∞ → ℝ≥0∞ := fun s s' y => ind (Good s') * if S s ∧ ¬ S s' then 1 else y

theorem val_free (h : (x : Q) → σ → PMF (R x × σ)) (g : α → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h free g p s = mean (lawWith h p s) fun r => g r.1 := by
  induction p generalizing s with
  | ret a => simp [val, lawWith]
  | draw p k ih => simp only [val, lawWith, mean_bind, ih]
  | ask x k ih => simp only [val, lawWith, mean_bind, ih, free]

/-- A gate keeps values at most one. -/
def Small (γ : σ → σ → ℝ≥0∞ → ℝ≥0∞) : Prop := ∀ s s' y, y ≤ 1 → γ s s' y ≤ 1
theorem small_free : Small (free : σ → _) := fun _ _ _ h => h
theorem small_drop (Good : σ → Prop) : Small (drop Good) := fun _ _ _ h => (mul_le_mul' (ind_le_one _) h).trans (by simp)
theorem small_gate (Good S : σ → Prop) : Small (gate Good S) := fun _ _ _ h =>
  (mul_le_mul' (ind_le_one _) (by split_ifs; rfl; exact h)).trans (one_mul _).le

theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {γ} (hγ : Small γ) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (p : Prog Q R α) (s : σ) : val h γ g p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact hg a
  | draw p k ih => exact mean_le_one _ fun b => ih b s
  | ask x k ih => exact mean_le_one _ fun r => hγ _ _ _ (ih _ _)

theorem val_drop_zero (h : (x : Q) → σ → PMF (R x × σ)) (Good : σ → Prop) (p : Prog Q R α) (s : σ) :
    val h (drop Good) (fun _ => 0) p s = 0 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [val, ih, mean_const]
  | ask x k ih => simp only [val, drop, ih, mul_zero, mean_const]

/-- A run behind the gate counts as a run that is dropped off `Good`, plus the chance of leaving `S`. -/
theorem val_gate_le (h : (x : Q) → σ → PMF (R x × σ)) (Good S : σ → Prop) (g : α → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (gate Good S) g p s ≤ val h (drop Good) g p s + val h (gate Good S) (fun _ => 0) p s := by
  induction p generalizing s with
  | ret a => exact le_self_add
  | draw p k ih => simp only [val]; rw [← mean_add]; exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    simp only [val]
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    simp only [gate, drop]
    rw [← mul_add]
    gcongr
    split_ifs
    · exact le_add_self
    · exact ih _ _

/-- A step of two hosts along links. A link `z` names a distribution on the states of each host, and a potential. -/
def Step (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (γ : σ → σ → ℝ≥0∞ → ℝ≥0∞)
    (γ' : τ → τ → ℝ≥0∞ → ℝ≥0∞) (left : Z → PMF σ) (right : Z → PMF τ) (x : Q) (z : Z) (c : ℝ≥0∞) (c' : Z → ℝ≥0∞) : Prop :=
  ∀ (u : R x → σ → ℝ≥0∞) (u' : R x → τ → ℝ≥0∞), (∀ a s, u a s ≤ 1) →
    (∀ a z', mean (left z') (u a) ≤ mean (right z') (u' a) + c' z') →
    mean (left z) (fun s => mean (h x s) fun r => γ s r.2 (u r.1 r.2)) ≤
      mean (right z) (fun t => mean (h' x t) fun r => γ' t r.2 (u' r.1 r.2)) + c

/-- If each step keeps the links within the potential, so does a whole run, with two counts of calls. -/
theorem link {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {γ γ'} (hγ : Small γ)
    {left : Z → PMF σ} {right : Z → PMF τ} {o o' : Q → Bool} {Φ : Z → ℕ → ℕ → ℝ≥0∞}
    (step : ∀ x z m n, (o x).toNat ≤ m → (o' x).toNat ≤ n →
      Step h h' γ γ' left right x z (Φ z m n) fun z' => Φ z' (m - (o x).toNat) (n - (o' x).toNat))
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) {m n : ℕ} (hm : p.Calls o m) (hn : p.Calls o' n) (z : Z) :
    mean (left z) (val h γ g p) ≤ mean (right z) (val h' γ' g p) + Φ z m n := by
  induction p generalizing z m n with
  | ret a => simp only [val, mean_const]; exact le_self_add
  | draw p k ih =>
    show mean (left z) (fun s => mean p fun b => val h γ g (k b) s) ≤
      mean (right z) (fun s => mean p fun b => val h' γ' g (k b) s) + _
    rw [mean_comm (left z), mean_comm (right z), ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hm b) (hn b) z
  | ask x k ih =>
    exact step x z m n hm.1 hn.1 (fun a => val h γ g (k a)) (fun a => val h' γ' g (k a))
      (fun a s => val_le_one hγ hg _ _) fun a z' => ih a (hm.2 a) (hn.2 a) z'

theorem calls_none (p : Prog Q R α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩

/-- The same with no counts and no loss. -/
theorem link_exact {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {γ γ'} (hγ : Small γ)
    {left : Z → PMF σ} {right : Z → PMF τ} (step : ∀ x z, Step h h' γ γ' left right x z 0 fun _ => 0)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) (z : Z) :
    mean (left z) (val h γ g p) ≤ mean (right z) (val h' γ' g p) := by
  simpa using link hγ (Φ := fun _ _ _ => 0) (o := fun _ => false) (o' := fun _ => false)
    (fun x z _ _ _ _ => step x z) hg p (calls_none p) (calls_none p) z

/-- A family of hosts as one host that keeps the index. -/
def family {Ω : Type} (h : Ω → (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ × Ω) : PMF (R x × σ × Ω) :=
  (h s.2 x s.1).map fun r => (r.1, r.2, s.2)

theorem val_family {Ω : Type} (h : Ω → (x : Q) → σ → PMF (R x × σ)) (γ : Ω → σ → σ → ℝ≥0∞ → ℝ≥0∞) (g : α → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (ω : Ω) :
    val (family h) (fun s s' => γ s.2 s.1 s'.1) g p (s, ω) = val (h ω) (γ ω) g p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [val, ih]
  | ask x k ih => simp only [val, family, mean_map, ih]

section Cells
open Engine.Proof (mean_swap)
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]

/-- The cells in `P` from the first table, and the others from the second. -/
def graft (P : ι → Prop) (ω₀ ω : ι → V) : ι → V := fun i => if P i then ω₀ i else ω i

theorem mean_graft (P : ι → Prop) (φ : (ι → V) → ℝ≥0∞) :
    mean (unif (ι → V)) φ = mean (unif (ι → V)) fun ω₁ => mean (unif (ι → V)) fun ω => φ (graft P ω₁ ω) :=
  mean_swap (graft P) (fun w x => graft P x w) (fun w x => funext fun i => by simp only [graft]; split_ifs <;> rfl)
    (fun w x => funext fun i => by simp only [graft]; split_ifs <;> rfl) φ

/-- A family of hosts that reads the table at touched cells alone. Then the cells that are not touched stay uniform, and the
chance of leaving `S` is paid step by step. -/
theorem cells {h : (ι → V) → (x : Q) → σ → PMF (R x × σ)} {Good : σ → Prop} {S : (ι → V) → σ → Prop} (touch : σ → ι → Prop)
    (mono : ∀ ω x s r, Good s → r ∈ (h ω x s).support → ∀ i, touch s i → touch r.2 i)
    (loc : ∀ ω ω' x s r, Good s → (∀ i, touch r.2 i → ω i = ω' i) → h ω x s r = h ω' x s r)
    {o : Q → Bool} {Φ : σ → ℕ → ℝ≥0∞}
    (cost : ∀ x s ω₀ n, (o x).toNat ≤ n → Good s → mean (unif (ι → V)) (fun ω => mean (h (graft (touch s) ω₀ ω) x s) fun r =>
      ind (Good r.2) * (ind (S (graft (touch s) ω₀ ω) s ∧ ¬ S (graft (touch s) ω₀ ω) r.2) + Φ r.2 (n - (o x).toNat))) ≤ Φ s n)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) {n : ℕ} (hn : p.Calls o n) {s : σ} (hs : Good s)
    (none : ∀ i, ¬ touch s i) :
    mean (unif (ι → V)) (fun ω => val (h ω) (gate Good (S ω)) g p s) ≤
      mean (unif (ι → V)) (fun ω => val (h ω) (drop Good) g p s) + Φ s n := by
  have split : ∀ x s ω₀, Good s → ∀ (F : R x × σ → (ι → V) → ℝ≥0∞),
      mean (unif (ι → V)) (fun ω => mean (h (graft (touch s) ω₀ ω) x s) fun r => F r (graft (touch s) ω₀ ω)) =
      mean (unif (ι → V)) fun ω₁ => mean (h (graft (touch s) ω₀ ω₁) x s) fun r =>
        mean (unif (ι → V)) fun ω => F r (graft (touch r.2) (graft (touch s) ω₀ ω₁) ω) := fun x s ω₀ hs F => by
    have sum : ∀ (f : R x × σ → (ι → V) → ℝ≥0∞),
        mean (unif (ι → V)) (fun ω => ∑' r, f r ω) = ∑' r, mean (unif (ι → V)) (f r) := fun f => by
      simp only [mean, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm
    refine (sum fun r ω => h (graft (touch s) ω₀ ω) x s r * F r (graft (touch s) ω₀ ω)).trans (Eq.trans ?_
      (sum fun r ω₁ => h (graft (touch s) ω₀ ω₁) x s r *
        mean (unif (ι → V)) fun ω => F r (graft (touch r.2) (graft (touch s) ω₀ ω₁) ω)).symm)
    refine tsum_congr fun r => ?_
    by_cases k : ∀ i, touch s i → touch r.2 i
    · rw [mean_graft (touch r.2)]
      refine mean_congr _ fun ω₁ _ => ?_
      rw [← mean_mul]
      refine mean_congr _ fun ω _ => ?_
      have e : graft (touch s) ω₀ (graft (touch r.2) ω₁ ω) = graft (touch r.2) (graft (touch s) ω₀ ω₁) ω :=
        funext fun i => by
          simp only [graft]
          by_cases a : touch s i
          · simp [a, k i a]
          · simp [a]
      rw [e, loc (graft (touch r.2) (graft (touch s) ω₀ ω₁) ω) (graft (touch s) ω₀ ω₁) x s r hs fun i hi => if_pos hi]
    · have z : ∀ ω, h ω x s r = 0 := fun ω => by
        by_contra n
        exact k (mono ω x s r hs n)
      simp only [z, zero_mul]
  let Z := {z : σ × (ι → V) // Good z.1}
  let L : Z → PMF (σ × (ι → V)) := fun z => (unif (ι → V)).map fun ω => (z.1.1, graft (touch z.1.1) z.1.2 ω)
  have step : ∀ x (z : Z) m n, (o x).toNat ≤ m → (o x).toNat ≤ n →
      Step (family h) (family h) (fun s s' => gate Good (S s.2) s.1 s'.1) (fun s s' => drop Good s.1 s'.1) L L x z
        (Φ z.1.1 n) fun z' => Φ z'.1.1 (n - (o x).toNat) := by
    rintro x ⟨⟨s, ω₀⟩, hs⟩ m n - hn u u' hu hz
    simp only [L, family, mean_map] at hz ⊢
    refine le_trans ?_ (add_le_add_right (cost x s ω₀ n hn hs) _)
    rw [← mean_add]
    simp only [← mean_add]
    rw [split x s ω₀ hs fun r ω => gate Good (S ω) s r.2 (u r.1 (r.2, ω)),
      split x s ω₀ hs fun r ω => drop Good s r.2 (u' r.1 (r.2, ω)) +
        ind (Good r.2) * (ind (S ω s ∧ ¬ S ω r.2) + Φ r.2 (n - (o x).toNat))]
    refine mean_mono _ fun ω₁ _ => mean_mono _ fun r _ => ?_
    by_cases a : Good r.2
    · have := hz r.1 ⟨(r.2, graft (touch s) ω₀ ω₁), a⟩
      simp only [gate, drop, ind_pos a, one_mul, mean_add, mean_const] at this ⊢
      refine le_trans (mean_mono _ (g' := fun ω => u r.1 (r.2, graft (touch r.2) (graft (touch s) ω₀ ω₁) ω) +
        ind (S (graft (touch r.2) (graft (touch s) ω₀ ω₁) ω) s ∧ ¬ S (graft (touch r.2) (graft (touch s) ω₀ ω₁) ω) r.2))
        fun ω _ => ?_) ?_
      · split_ifs with b
        · rw [ind_pos b]; exact le_add_self
        · exact le_self_add
      · rw [mean_add, add_comm (mean _ fun ω => ind _), ← add_assoc]
        exact add_le_add_left this _
    · simp only [gate, drop, ind_neg a, zero_mul, mean_const, zero_le]
  have := link (o := o) (o' := o) (Φ := fun (z : Z) _ n => Φ z.1.1 n) (fun s s' y hy => small_gate Good (S s.2) _ _ y hy)
    step hg p hn hn ⟨(s, Classical.arbitrary _), hs⟩
  have e : ∀ ω₀ ω : ι → V, graft (touch s) ω₀ ω = ω := fun _ _ => funext fun i => if_neg (none i)
  simp only [L, mean_map, e] at this
  rwa [funext fun ω => val_family h (fun ω => gate Good (S ω)) g p s ω,
    funext fun ω => val_family h (fun _ => drop Good) g p s ω] at this
end Cells

/-- If shifts keep a test, the shown value has the law of a shifted value. -/
theorem on_shift {W M D : Type} [Fintype W] [AddGroup W] [Fintype D] [Nonempty D] {K : W → Prop} (h : ∃ w, K w) (φ : W → M)
    (e : D → W) (keeps : ∀ δ w, K w → K (w + e δ)) (μ : PMF M) (law : ∀ w, K w → (unif D).map (fun δ => φ (w + e δ)) = μ) :
    (given (unif W) K).map φ = μ := ext_mean fun g => by
  have back : ∀ δ w, K (w + e δ) → K w := fun δ w k => by
    obtain ⟨w', a, b⟩ := ((Set.toFinite {w | K w}).injOn_iff_bijOn_of_mapsTo (f := (· + e δ)) (keeps δ)).1
      (add_left_injective _).injOn |>.surjOn k
    exact add_left_injective _ b ▸ a
  have one : ∀ δ, mean (given (unif W) K) (fun w => g (φ (w + e δ))) = mean (given (unif W) K) fun w => g (φ w) := fun δ =>
    Engine.Proof.mean_on_equiv (Equiv.addRight (e δ)) (fun w => ⟨back δ w, keeps δ w⟩) fun w => g (φ w)
  rw [mean_map, ← mean_const (unif D) (mean (given (unif W) K) fun w => g (φ w))]
  rw [mean_congr (unif D) fun δ _ => (one δ).symm, mean_comm, ← mean_const (given (unif W) K) (mean μ g)]
  exact mean_congr _ fun w hw => by rw [← law w (Engine.Proof.on_passes h hw), mean_map]

theorem on_all {W : Type} [Fintype W] [Nonempty W] {t : W → Prop} (h : ∀ w, t w) : given (unif W) t = unif W :=
  ext_mean fun φ => by
    have k := mul_mean_given (unif W) t φ
    rwa [← mean_ind, mean_congr _ fun w _ => ind_pos (h w), mean_const, one_mul,
      mean_congr (unif W) fun w _ => if_pos (h w)] at k

end Pingo.Powers.Proof
