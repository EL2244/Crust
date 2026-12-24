import LowDegreePcd.AlgorithmRuns
/-! Tools for the zero-knowledge theorem: causal fixed points, programming a set of points, resampling, the tower rule. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.SimDistance
section fix
variable {m : ℕ} {Y : Type*}
def Causal (T : (Fin m → Y) → Fin m → Y) : Prop := ∀ y y' k, (∀ j < k, y j = y' j) → T y k = T y' k
lemma fin_ind {Pr : Fin m → Prop} (h : ∀ k, (∀ j < k, Pr j) → Pr k) (k) : Pr k :=
  WellFoundedLT.induction k h
lemma Causal.uniq {T : (Fin m → Y) → Fin m → Y} (c : Causal T) {y y'} (a : T y = y) (b : T y' = y') : y = y' :=
  funext (fin_ind fun k ih => by rw [← congrFun a k, ← congrFun b k]; exact c _ _ k ih)
/-- the values computed position by position -/
def fix [Zero Y] (T : (Fin m → Y) → Fin m → Y) : Fin m → Y := T^[m] 0
lemma Causal.fix [Zero Y] {T : (Fin m → Y) → Fin m → Y} (c : Causal T) : T (fix T) = fix T := by
  have : ∀ n (k : Fin m), k.1 < n → T^[n+1] 0 k = T^[n] 0 k := by
    intro n
    induction n with
    | zero => intro k h; omega
    | succ n ih =>
      intro k h
      rw [Function.iterate_succ_apply' T (n+1), Function.iterate_succ_apply' T n]
      refine c _ _ k fun j hj => ?_
      rw [← Function.iterate_succ_apply' T n]
      exact ih j (by have : j.1 < k.1 := hj; omega)
  funext k
  have := this m k k.2
  rwa [Function.iterate_succ_apply'] at this
end fix

section avg
variable {α β : Type*} [Fintype α] [Fintype β]
lemma mean_le {a b : α → ℝ} (h : ∀ x, a x ≤ b x) : mean a ≤ mean b :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
lemma mean_comm (a : α → β → ℝ) : (mean fun x => mean fun y => a x y) = mean fun y => mean fun x => a x y := by
  unfold mean; simp only [← sum_div]; rw [sum_comm, div_right_comm]
lemma mean_add (a b : α → ℝ) : (mean fun x => a x + b x) = mean a + mean b := by
  unfold mean; rw [sum_add_distrib, add_div]
lemma mean_sub (a b : α → ℝ) : (mean fun x => a x - b x) = mean a - mean b := by
  unfold mean; rw [sum_sub_distrib, sub_div]
lemma mean_const [Nonempty α] (c : ℝ) : (mean fun _ : α => c) = c := by
  unfold mean
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this]
lemma mean_cmul (c : ℝ) (ψ : α → ℝ) : (mean fun y => c * ψ y) = c * mean ψ := by
  unfold mean; rw [← mul_sum, mul_div_assoc]
lemma mean_sum {ι} (s : Finset ι) (a : ι → α → ℝ) : (mean fun x => ∑ i ∈ s, a i x) = ∑ i ∈ s, mean (a i) := by
  unfold mean; rw [sum_comm, sum_div]
lemma mean_nonneg {a : α → ℝ} (h : ∀ x, 0 ≤ a x) : 0 ≤ mean a :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)
/-- B has conditional probability ≤ η given k; γ ≥ 0 is a function of k -/
lemma cond_le {C : Type*} (k : α → C) (γ : α → ℝ) (g0 : ∀ y, 0 ≤ γ y) (hγ : ∀ y y', k y = k y' → γ y = γ y')
    (B : α → Prop) (η : ℝ) (h : ∀ r, P (fun y => k y = r ∧ B y) ≤ η * P (fun y => k y = r)) :
    (mean fun y => if B y then γ y else 0) ≤ η * mean γ := by
  have key : ∀ B : α → Prop, (mean fun y => if B y then γ y else 0) =
      ∑ r ∈ univ.image k, (if h : ∃ y, k y = r then γ h.choose else 0) * P (fun y => k y = r ∧ B y) := by
    intro B
    simp only [P_eq_sum, ← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]; unfold mean; congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (k y)]
    · have ex : ∃ y', k y' = k y := ⟨y, rfl⟩
      rw [dif_pos ex, hγ _ _ ex.choose_spec]; by_cases c : B y <;> simp [c]
    · intro r _ h; simp [h.symm]
    · intro h; exact absurd (mem_image_of_mem k (mem_univ y)) h
  have k2 := key fun _ => True
  simp only [if_true, and_true] at k2
  rw [key, show mean γ = _ from k2, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (h r) ?_
  split_ifs
  · exact g0 _
  · exact le_rfl
lemma mean_update {m} [Nonempty α] (j : Fin m) (ψ : (Fin m → α) → ℝ) :
    mean ψ = mean fun v => mean fun y => ψ (Function.update v j y) := by
  let σ : (Fin m → α) × α → (Fin m → α) × α := fun q => (Function.update q.1 j q.2, q.1 j)
  have iv : Function.Involutive σ := fun q => by simp [σ]
  have := Equiv.sum_comp iv.toPerm (fun q => ψ q.1)
  simp only [Function.Involutive.coe_toPerm, σ, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at this
  have ne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mean
  rw [← sum_div, this, ← mul_sum, mul_div_cancel_left₀ _ ne]
lemma resample {m} {C : Type*} [Nonempty α] (j : Fin m) (k : α → C) (c : (Fin m → α) → ℝ) (c0 : ∀ v, 0 ≤ c v)
    (inv : ∀ v y, k y = k (v j) → c (Function.update v j y) = c v) (B : α → Prop) (η : ℝ)
    (h : ∀ r, P (fun y => k y = r ∧ B y) ≤ η * P (fun y => k y = r)) :
    (mean fun v => if B (v j) then c v else 0) ≤ η * mean c := by
  rw [mean_update j, mean_update j c, ← mean_cmul]
  refine mean_le fun v => ?_
  simp only [Function.update_self]
  refine cond_le k _ (fun _ => c0 _) (fun y y' e => ?_) B η h
  rw [← inv (Function.update v j y') y (by simpa using e), Function.update_idem]
lemma resample' {m} {C : Type*} [Nonempty α] (j : Fin m) (k : α → C) (c : (Fin m → α) → ℝ) (c0 : ∀ v, 0 ≤ c v)
    (inv : ∀ v y, c (Function.update v j y) = c v) (B : (Fin m → α) → α → Prop)
    (hB : ∀ v y, B (Function.update v j y) = B v) (η : ℝ)
    (h : ∀ v r, P (fun y => k y = r ∧ B v y) ≤ η * P (fun y => k y = r)) :
    (mean fun v => if B v (v j) then c v else 0) ≤ η * mean c := by
  rw [mean_update j, mean_update j c, ← mean_cmul]
  refine mean_le fun v => ?_
  simp only [Function.update_self, hB, inv]
  exact cond_le k _ (fun _ => c0 _) (fun _ _ _ => rfl) (B v) η (h v)
end avg

variable {F Φ Y : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [Fintype (Φ →ₗ[F] Y)]
/-- rank-rule weight of programming x k := v k for k in s, over the span S, in any order -/
def pw {ι} (s : Finset ι) (S : Submodule F Φ) (x : ι → Φ) (v : ι → Y) (f : Φ →ₗ[F] Y) : ℝ :=
  if IndepMod S (fun k : s => x k) ∧ ∀ k ∈ s, f (x k) = v k then (Fintype.card Y : ℝ) ^ s.card else 0
lemma pw_nonneg {ι} (s : Finset ι) (S : Submodule F Φ) (x v) (f : Φ →ₗ[F] Y) : 0 ≤ pw s S x v f := by
  unfold pw; split_ifs <;> positivity
lemma pw_anti {ι} (s : Finset ι) {S S' : Submodule F Φ} (h : S ≤ S') (x v) (f : Φ →ₗ[F] Y) :
    pw s S' x v f ≤ pw s S x v f := by
  unfold pw
  by_cases c : IndepMod S' (fun k : s => x k) ∧ ∀ k ∈ s, f (x k) = v k
  · rw [if_pos c, if_pos ⟨fun a m => c.1 a (h m), c.2⟩]
  · rw [if_neg c]; split_ifs <;> positivity
lemma pw_congr {ι} (s : Finset ι) (S : Submodule F Φ) {x x' : ι → Φ} {v v' : ι → Y} {f f' : Φ →ₗ[F] Y}
    (h : ∀ k ∈ s, x' k = x k ∧ v' k = v k ∧ f' (x k) = f (x k)) : pw s S x' v' f' = pw s S x v f := by
  unfold pw
  have e : (fun k : s => x' k) = fun k : s => x k := funext fun k => (h k k.2).1
  rw [e]
  refine if_congr (and_congr_right fun _ => forall₂_congr fun k hk => ?_) rfl rfl
  rw [(h k hk).1, (h k hk).2.1, (h k hk).2.2]

/-- programming keeps the mass of what is fixed before it, up to refusal -/
lemma pw_mean {ι} (s : Finset ι) (U : (Φ →ₗ[F] Y) → Submodule F Φ) (x : (Φ →ₗ[F] Y) → ι → Φ)
    (v : (Φ →ₗ[F] Y) → ι → Y) (ψ : (Φ →ₗ[F] Y) → ℝ)
    (meas : ∀ f g, Agree (U f) f g → U g = U f ∧ ψ g = ψ f ∧ ∀ k ∈ s, x g k = x f k ∧ v g k = v f k) :
    (mean fun f => ψ f * pw s (U f) (x f) (v f) f) =
      mean fun f => if IndepMod (U f) (fun k : s => x f k) then ψ f else 0 := by
  let κ : (Φ →ₗ[F] Y) → ℝ × (s → Y) := fun f => (ψ f, fun k => v f k)
  have key : ∀ (B : (Φ →ₗ[F] Y) → Prop), (mean fun f => if B f then ψ f else 0) =
      ∑ r ∈ univ.image κ, r.1 * P (fun f => κ f = r ∧ B f) := by
    intro B
    simp only [P_eq_sum, ← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]; unfold mean; congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (κ y)]
    · by_cases c : B y <;> simp [c, κ]
    · intro r _ h; simp [h.symm]
    · intro h; exact absurd (mem_image_of_mem κ (mem_univ y)) h
  have e : (fun f => ψ f * pw s (U f) (x f) (v f) f) = fun f => (Fintype.card Y : ℝ) ^ s.card *
      if IndepMod (U f) (fun k : s => x f k) ∧ ∀ k ∈ s, f (x f k) = v f k then ψ f else 0 := by
    funext f; unfold pw; split_ifs <;> simp [mul_comm]
  have k1 := key fun f => IndepMod (U f) (fun k : s => x f k) ∧ ∀ k ∈ s, f (x f k) = v f k
  rw [e, mean_cmul, key fun f => IndepMod (U f) (fun k : s => x f k)]
  refine Eq.trans (congrArg _ (Eq.trans (by congr!) k1)) ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have := joint_uniform (fun f => κ f = r ∧ IndepMod (U f) (fun k : s => x f k)) U (fun f (k : s) => x f k) (fun f g a b => by
    obtain ⟨m1, m2, m3⟩ := meas f g b
    have e1 : (fun k : s => x g k) = fun k : s => x f k := funext fun k => (m3 k k.2).1
    refine ⟨⟨?_, by rw [m1, e1]; exact a.2⟩, m1, e1⟩
    rw [← a.1]; simp only [κ, m2]; congr 1; exact funext fun k => (m3 k k.2).2) (fun f a => a.2) r.2
  have pos : (0:ℝ) < (Fintype.card Y : ℝ) ^ s.card := pow_pos cardY_pos _
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, eq_div_iff pos.ne'] at this
  rw [← this, mul_comm, mul_assoc]
  congr 3; funext f
  refine propext ⟨fun a => ⟨⟨a.1, a.2.1⟩, ?_⟩, fun a => ⟨a.1.1, a.1.2, fun k hk => ?_⟩⟩
  · rw [← a.1]; exact funext fun k => a.2.2 k k.2
  · have := congrFun a.2 ⟨k, hk⟩
    rw [← a.1.1] at this; exact this

/-- density of the uniform law on the coset of g mod S -/
def den (S : Submodule F Φ) (g f : Φ →ₗ[F] Y) : ℝ :=
  if Agree S g f then (Fintype.card (Φ →ₗ[F] Y) : ℝ) / (RankRule.cos S g).card else 0
lemma den_nonneg (S : Submodule F Φ) (g f : Φ →ₗ[F] Y) : 0 ≤ den S g f := by
  unfold den; split_ifs <;> positivity
lemma den_mean (S : Submodule F Φ) (g : Φ →ₗ[F] Y) : mean (den S g) = 1 := by
  unfold mean den
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have a := (RankRule.cos_pos S g).ne'
  have b : (Fintype.card (Φ →ₗ[F] Y) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change ((RankRule.cos S g).card : ℝ) * _ / _ = 1
  field_simp
lemma den_symm (S : Submodule F Φ) (g f : Φ →ₗ[F] Y) : den S g f = den S f g := by
  unfold den; rw [RankRule.cos_card S g f]; exact if_congr ⟨Agree.symm, Agree.symm⟩ rfl rfl
lemma den_meas {S : Submodule F Φ} (g) {f f' : Φ →ₗ[F] Y} (b : Agree S f f') : den S g f' = den S g f := by
  unfold den
  exact if_congr (forall₂_congr fun u hu => by rw [b u hu]) rfl rfl
lemma tower (S : Submodule F Φ) (ψ : (Φ →ₗ[F] Y) → (Φ →ₗ[F] Y) → ℝ) (h : ∀ f g, Agree S f g → ψ g = ψ f) :
    (mean fun f => ψ f f) = mean fun f => mean fun f' => den S f f' * ψ f f' := by
  rw [mean_comm]
  congr 1; funext f'
  have : (fun f => den S f f' * ψ f f') = fun f => ψ f' f' * den S f' f := by
    funext f
    rw [den_symm, mul_comm]; unfold den
    split_ifs with c
    · rw [h f' f c]
    · simp
  rw [this, mean_cmul, den_mean, mul_one]
end LowDegreeOracle.SimDistance
