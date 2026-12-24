import DepthBound.Game
/-! Norms, leaks between predicates, blocks, and products of one matrix for each register. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

section norms
variable {B : Type} [Fintype B]
/-- The Euclidean norm. -/
def nm (v : B → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ B)‖
/-- The projector of a predicate. -/
def cut (P : B → Prop) (v : B → ℂ) : B → ℂ := fun b => if P b then v b else 0
/-- v vanishes outside Q. -/
def On (Q : B → Prop) (v : B → ℂ) : Prop := ∀ b, v b ≠ 0 → Q b
/-- ‖P T Q‖ ≤ c. -/
def Lk (P : B → Prop) (T : Matrix B B ℂ) (Q : B → Prop) (c : ℝ) : Prop :=
  ∀ v, On Q v → nm (cut P (T *ᵥ v)) ≤ c * nm v
/-- A contraction. -/
def Con (T : Matrix B B ℂ) : Prop := ∀ v, nm (T *ᵥ v) ≤ nm v

theorem nm_sq (v : B → ℂ) : nm v ^ 2 = ∑ b, ‖v b‖ ^ 2 := EuclideanSpace.norm_sq_eq _
theorem nm_nonneg (v : B → ℂ) : 0 ≤ nm v := norm_nonneg _
theorem nm_zero : nm (0 : B → ℂ) = 0 := by simp [nm]
theorem nm_add (u v : B → ℂ) : nm (u + v) ≤ nm u + nm v := by
  unfold nm; rw [WithLp.toLp_add]; exact norm_add_le _ _
theorem nm_sum {ι : Type} (s : Finset ι) (v : ι → B → ℂ) : nm (∑ i ∈ s, v i) ≤ ∑ i ∈ s, nm (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [nm_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nm_add _ _).trans (by linarith)
theorem nm_le {u v : B → ℂ} {c : ℝ} (c0 : 0 ≤ c) (h : nm u ^ 2 ≤ c ^ 2 * nm v ^ 2) : nm u ≤ c * nm v :=
  (pow_le_pow_iff_left₀ (nm_nonneg _) (mul_nonneg c0 (nm_nonneg _)) two_ne_zero).1 (by rwa [mul_pow])
theorem nm_le' {u v : B → ℂ} {a : ℝ} (a0 : 0 ≤ a) (h : nm u ^ 2 ≤ a * nm v ^ 2) : nm u ≤ √a * nm v :=
  nm_le (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt a0])
theorem nm_sq_le {u v : B → ℂ} {a : ℝ} (a0 : 0 ≤ a) (h : nm u ≤ √a * nm v) : nm u ^ 2 ≤ a * nm v ^ 2 := by
  have := pow_le_pow_left₀ (nm_nonneg _) h 2
  rwa [mul_pow, Real.sq_sqrt a0] at this
theorem nm_mono {u v : B → ℂ} (h : ∀ b, ‖u b‖ ≤ ‖v b‖) : nm u ≤ nm v :=
  (pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero).1 (by
    rw [nm_sq, nm_sq]; exact sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h b) 2)
theorem cut_sq (P : B → Prop) (v : B → ℂ) : nm (cut P v) ^ 2 = ∑ b, if P b then ‖v b‖ ^ 2 else 0 := by
  rw [nm_sq]; exact sum_congr rfl fun b _ => by unfold cut; split_ifs <;> simp
theorem cut_le (P : B → Prop) (v : B → ℂ) : nm (cut P v) ≤ nm v := nm_mono fun b => by unfold cut; split_ifs <;> simp
theorem cut_mono {P P' : B → Prop} {v : B → ℂ} (h : ∀ b, v b ≠ 0 → P b → P' b) : nm (cut P v) ≤ nm (cut P' v) := 
  nm_mono fun b => by
    unfold cut
    by_cases z : v b = 0
    · simp [z]
    · by_cases k : P b
      · simp [k, h b z k]
      · simp [k]
theorem cut_on (P : B → Prop) (v : B → ℂ) : On P (cut P v) := fun b k => by_contra fun n => k (if_neg n)
theorem cut_add (P : B → Prop) (u v : B → ℂ) : cut P (u + v) = cut P u + cut P v := by
  funext b; simp only [cut, Pi.add_apply]; split_ifs <;> simp
theorem cut_split (P : B → Prop) (v : B → ℂ) : cut P v + cut (fun b => ¬ P b) v = v := by
  funext b; simp only [cut, Pi.add_apply]; by_cases k : P b <;> simp [k]
theorem cut_pyth (P : B → Prop) (v : B → ℂ) : nm (cut P v) ^ 2 + nm (cut (fun b => ¬ P b) v) ^ 2 = nm v ^ 2 := by
  rw [cut_sq, cut_sq, nm_sq, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by by_cases k : P b <;> simp [k]
/-- The union bound. -/
theorem cut_union {ι : Type} (s : Finset ι) {P : B → Prop} {Pi : ι → B → Prop} {v : B → ℂ}
    (h : ∀ b, v b ≠ 0 → P b → ∃ i ∈ s, Pi i b) : nm (cut P v) ^ 2 ≤ ∑ i ∈ s, nm (cut (Pi i) v) ^ 2 := by
  simp only [cut_sq]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have n : ∀ i ∈ s, 0 ≤ if Pi i b then ‖v b‖ ^ 2 else 0 := fun i _ => by split_ifs <;> positivity
  by_cases z : v b = 0
  · simp [z]
  split_ifs with k
  · obtain ⟨i, hi, e⟩ := h b z k
    exact le_trans (by simp [e]) (single_le_sum n hi)
  · exact sum_nonneg n
theorem con_iff {T : Matrix B B ℂ} : Con T ↔ ∀ v, ∑ w, ‖(T *ᵥ v) w‖ ^ 2 ≤ ∑ w, ‖v w‖ ^ 2 := forall_congr' fun v => by
  rw [← nm_sq, ← nm_sq, pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero]
theorem Con.mul {T U : Matrix B B ℂ} (a : Con T) (b : Con U) : Con (T * U) := fun v => by
  rw [← mulVec_mulVec]; exact (a _).trans (b _)
theorem con_one : Con (1 : Matrix B B ℂ) := fun v => by simp
theorem On.mulVec {Q Q' : B → Prop} {T : Matrix B B ℂ} {v : B → ℂ} (a : On Q v)
    (h : ∀ b b', T b b' ≠ 0 → Q b' → Q' b) : On Q' (T *ᵥ v) := fun b k => by
  obtain ⟨b', -, n⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun b' => T b b' * v b') k
  exact h b b' (left_ne_zero_of_mul n) (a b' (right_ne_zero_of_mul n))
theorem On.cut {Q P : B → Prop} {v : B → ℂ} (a : On Q v) : On (fun b => Q b ∧ P b) (cut P v) := fun b k =>
  have p := cut_on P v b k
  ⟨a b (by simpa [DepthBound.cut, p] using k), p⟩
theorem cut_of_on {Q : B → Prop} {v : B → ℂ} (a : On Q v) : cut Q v = v := funext fun b => by
  unfold cut; split_ifs with k
  exacts [rfl, by_contra fun n => k (a b (Ne.symm n))]
theorem dot_le (u v : B → ℂ) : ‖star u ⬝ᵥ v‖ ≤ nm u * nm v := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ B) (WithLp.toLp 2 v)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at this
theorem dot_self (u : B → ℂ) : star u ⬝ᵥ u = ((nm u ^ 2 : ℝ) : ℂ) := by
  rw [nm_sq, dotProduct]; push_cast
  exact sum_congr rfl fun b _ => by simp [Complex.conj_mul']
theorem dot_cut {Q : B → Prop} {u : B → ℂ} (a : On Q u) (v : B → ℂ) : star u ⬝ᵥ cut Q v = star u ⬝ᵥ v :=
  sum_congr rfl fun b _ => by
    unfold cut; split_ifs with k
    exacts [rfl, by simp [show u b = 0 from by_contra fun n => k (a b n)]]

variable {P P' Q Q' : B → Prop} {T U : Matrix B B ℂ} {c d : ℝ}
theorem Con.lk (a : Con T) : Lk P T Q 1 := fun v _ => by rw [one_mul]; exact (cut_le _ _).trans (a v)
theorem Lk.adj (a : Lk P T Q c) (c0 : 0 ≤ c) : Lk Q Tᴴ P c := fun v hv => by
  set w := cut Q (Tᴴ *ᵥ v) with hw
  have e : star w ⬝ᵥ w = star (star v ⬝ᵥ cut P (T *ᵥ w)) := by
    rw [dot_cut hv, hw, dot_cut (cut_on _ _), ← hw, ← star_dotProduct, star_mulVec, ← dotProduct_mulVec]
  have k : nm w ^ 2 ≤ nm v * (c * nm w) := by
    have := dot_le v (cut P (T *ᵥ w))
    rw [← norm_star, ← e, dot_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (a w (cut_on _ _)) (nm_nonneg _))
  rcases (nm_nonneg w).eq_or_lt with z | z
  · rw [← z]; exact mul_nonneg c0 (nm_nonneg _)
  · nlinarith
theorem con_lk : Con T ↔ Lk (fun _ => True) T (fun _ => True) 1 :=
  ⟨Con.lk, fun a v => by
    have := a v fun _ _ => trivial
    rwa [one_mul, cut_of_on fun _ _ => trivial] at this⟩
theorem Con.adj (a : Con T) : Con Tᴴ := con_lk.2 (a.lk.adj zero_le_one)
theorem Lk.le (a : Lk P T Q c) (h : c ≤ d) : Lk P T Q d := fun v hv => (a v hv).trans (mul_le_mul_of_nonneg_right h (nm_nonneg _))
/-- P may be replaced where T can reach it from Q. -/
theorem Lk.mono (a : Lk P' T Q' c) (hP : ∀ b b', T b b' ≠ 0 → Q b' → P b → P' b) (hQ : ∀ b, Q b → Q' b) :
    Lk P T Q c := fun v hv =>
  (cut_mono fun b z k => (hv.mulVec (Q' := fun b => P b → P' b) hP) b z k).trans (a v fun b z => hQ b (hv b z))
theorem lk_zero (h : ∀ b b', T b b' ≠ 0 → Q b' → ¬ P b) : Lk P T Q 0 := fun v hv => by
  have : cut P (T *ᵥ v) = 0 := funext fun b => by
    unfold cut; split_ifs with k
    exacts [by_contra fun n => hv.mulVec (Q' := fun b => ¬ P b) h b n k, rfl]
  rw [this, nm_zero, zero_mul]
theorem Lk.union {ι : Type} (s : Finset ι) {Pi : ι → B → Prop} {a : ι → ℝ} (a0 : ∀ i ∈ s, 0 ≤ a i)
    (h : ∀ b b', T b b' ≠ 0 → Q b' → P b → ∃ i ∈ s, Pi i b) (k : ∀ i ∈ s, Lk (Pi i) T Q √(a i)) :
    Lk P T Q √(∑ i ∈ s, a i) := fun v hv => nm_le' (sum_nonneg a0) <| by
  refine (cut_union s (Pi := Pi) fun b z => hv.mulVec (Q' := fun b => P b → ∃ i ∈ s, Pi i b) h b z).trans ?_
  rw [sum_mul]; exact sum_le_sum fun i hi => nm_sq_le (a0 i hi) (k i hi v hv)
/-- Splitting the input along Q': the squared bounds add. -/
theorem Lk.split {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (k : Lk P T (fun x => Q x ∧ Q' x) √a)
    (l : Lk P T (fun x => Q x ∧ ¬ Q' x) √b) : Lk P T Q √(a + b) := fun v hv => nm_le' (add_nonneg a0 b0) <| by
  have e : cut P (T *ᵥ v) = cut P (T *ᵥ cut Q' v) + cut P (T *ᵥ cut (fun x => ¬ Q' x) v) := by
    rw [← cut_add, ← mulVec_add, cut_split]
  have t := (nm_add _ _).trans (add_le_add (k _ hv.cut) (l _ hv.cut))
  rw [← e] at t
  rw [← cut_pyth Q' v]
  refine (pow_le_pow_left₀ (nm_nonneg _) t 2).trans ?_
  have := Real.sq_sqrt a0; have := Real.sq_sqrt b0
  nlinarith [sq_nonneg (√a * nm (cut (fun x => ¬ Q' x) v) - √b * nm (cut Q' v))]
/-- Inserting 1 = M + (1 − M) between two contractions. -/
theorem Lk.mul {M K : B → Prop} (cT : Con T) (cU : Con U) (c0 : 0 ≤ c) (hK : ∀ b b', U b b' ≠ 0 → Q b' → K b)
    (k : Lk P T (fun b => ¬ M b ∧ K b) c) (l : Lk M U Q d) : Lk P (T * U) Q (c + d) := fun v hv => by
  have e : cut P ((T * U) *ᵥ v) = cut P (T *ᵥ cut (fun x => ¬ M x) (U *ᵥ v)) + cut P (T *ᵥ cut M (U *ᵥ v)) := by
    rw [← cut_add, ← mulVec_add, add_comm, cut_split, mulVec_mulVec]
  rw [e, add_mul]
  refine (nm_add _ _).trans (add_le_add ?_ (((cut_le _ _).trans (cT _)).trans (l v hv)))
  exact (k _ fun b z => ((hv.mulVec hK).cut b z).symm).trans
    (mul_le_mul_of_nonneg_left ((cut_le _ _).trans (cU v)) c0)
/-- (F1): a matrix that keeps key is bounded block by block, with a bound that depends on the block. -/
theorem blocks {K : Type} (key : B → K) (hT : ∀ b b', T b b' ≠ 0 → key b = key b') (a : K → ℝ) (a0 : ∀ k, 0 ≤ a k)
    (h : ∀ k, Lk P T (fun b => Q b ∧ key b = k) √(a k)) {v : B → ℂ} (hv : On Q v) :
    nm (cut P (T *ᵥ v)) ^ 2 ≤ ∑ b, a (key b) * ‖v b‖ ^ 2 := by
  have e : ∀ k b, key b = k → (T *ᵥ v) b = (T *ᵥ cut (fun b => key b = k) v) b := fun k b hb =>
    sum_congr rfl fun b' _ => by
      unfold cut; split_ifs with n
      exacts [rfl, by simp [show T b b' = 0 from by_contra fun z => n (hb ▸ (hT b b' z).symm)]]
  have f : ∀ g : B → ℝ, ∑ b, g b = ∑ k ∈ univ.image key, ∑ b, if key b = k then g b else 0 := fun g => by
    rw [sum_comm]; exact sum_congr rfl fun b _ => by simp
  rw [cut_sq, f, f fun b => a (key b) * ‖v b‖ ^ 2]
  refine sum_le_sum fun k _ => ?_
  have t := nm_sq_le (a0 k) (h k _ hv.cut)
  rw [cut_sq, cut_sq, mul_sum] at t
  refine le_trans (sum_le_sum fun b _ => ?_) (t.trans_eq (sum_congr rfl fun b _ => ?_))
  · split_ifs with n m m
    exacts [by rw [e k b n], le_rfl, by positivity, le_rfl]
  · split_ifs with n
    exacts [by rw [n], mul_zero _]
theorem Lk.blocks {K : Type} (key : B → K) (hT : ∀ b b', T b b' ≠ 0 → key b = key b') (c0 : 0 ≤ c)
    (h : ∀ k, Lk P T (fun b => Q b ∧ key b = k) c) : Lk P T Q c := fun v hv => nm_le c0 <| by
  have := DepthBound.blocks key hT (fun _ => c ^ 2) (fun _ => sq_nonneg _) (fun k => by rw [Real.sqrt_sq c0]; exact h k) hv
  rwa [← mul_sum, ← nm_sq] at this
/-- The matrix P T Q. -/
def mask (P : B → Prop) (T : Matrix B B ℂ) (Q : B → Prop) : Matrix B B ℂ := fun b b' => if P b ∧ Q b' then T b b' else 0
theorem mask_ap (v : B → ℂ) : mask P T Q *ᵥ v = cut P (T *ᵥ cut Q v) := funext fun b => by
  simp only [mask, cut, mulVec, dotProduct]
  by_cases k : P b
  · rw [if_pos k]; exact sum_congr rfl fun b' _ => by by_cases n : Q b' <;> simp [k, n]
  · simp [k]
theorem lk_mask (c0 : 0 ≤ c) : Lk P T Q c ↔ ∀ v, nm (mask P T Q *ᵥ v) ≤ c * nm v :=
  ⟨fun a v => by
    rw [mask_ap]; exact (a _ (cut_on _ _)).trans (mul_le_mul_of_nonneg_left (cut_le _ _) c0),
   fun a v hv => by have := a v; rwa [mask_ap, cut_of_on hv] at this⟩
end norms

section tens
variable {X V : Type} [Fintype X] [Fintype V]
/-- The tensor product of one matrix for each register. -/
def tens (u : X → Matrix V V ℂ) : Matrix (X → V) (X → V) ℂ := fun Γ Γ' => ∏ x, u x (Γ x) (Γ' x)
/-- The product over the registers in A. -/
def bat (A : Finset X) (u : X → Matrix V V ℂ) : Matrix (X → V) (X → V) ℂ := tens fun x => if x ∈ A then u x else 1
/-- Γ equals Γ0 outside A. -/
def Off (A : Finset X) (Γ0 Γ : X → V) : Prop := ∀ x ∉ A, Γ x = Γ0 x

variable {u v : X → Matrix V V ℂ} {A A' : Finset X}
theorem tens_mul (u v : X → Matrix V V ℂ) : tens u * tens v = tens fun x => u x * v x := by
  ext Γ Γ'
  simp only [tens, mul_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem tens_one : tens (fun _ : X => (1 : Matrix V V ℂ)) = 1 := by
  ext Γ Γ'
  simp only [tens, one_apply, prod_boole, funext_iff]
  simp
theorem tens_adj (u : X → Matrix V V ℂ) : (tens u)ᴴ = tens fun x => (u x)ᴴ := by
  ext Γ Γ'; simp [tens, conjTranspose_apply]
theorem bat_empty : bat ∅ u = 1 := by simp [bat, tens_one]
theorem bat_adj : (bat A u)ᴴ = bat A fun x => (u x)ᴴ := by
  rw [bat, tens_adj, bat]; congr 1; funext x; split_ifs <;> simp
theorem bat_union (h : Disjoint A A') : bat (A ∪ A') u = bat A u * bat A' u := by
  rw [bat, bat, bat, tens_mul]; congr 1; funext x
  by_cases a : x ∈ A
  · simp [a, disjoint_left.1 h a]
  · simp [a]
theorem bat_off {Γ Γ' : X → V} (h : bat A u Γ Γ' ≠ 0) : Off A Γ' Γ := fun x hx => by_contra fun n =>
  h (prod_eq_zero (mem_univ x) (by simp [hx, one_apply_ne n]))
theorem bat_single (x : X) (w : (X → V) → ℂ) (Γ : X → V) :
    (bat {x} u *ᵥ w) Γ = ∑ y, u x (Γ x) y * w (Function.update Γ x y) := by
  have inj : Function.Injective (Function.update Γ x) := fun y y' e => by simpa using congrFun e x
  rw [mulVec, dotProduct, ← sum_subset (subset_univ (univ.image (Function.update Γ x))), sum_image inj.injOn]
  · refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [bat, tens, Fintype.prod_eq_single x fun x' ne => by
      rw [Function.update_of_ne ne, if_neg (by simpa using ne), one_apply_eq]]
    simp
  · intro Γ' _ n
    rw [show bat {x} u Γ Γ' = 0 from by_contra fun z => n (mem_image.2 ⟨Γ' x, mem_univ _, funext fun x' => ?_⟩), zero_mul]
    by_cases e : x' = x
    · simp [e]
    · rw [Function.update_of_ne e]; exact bat_off z x' (by simpa using e)
theorem bat_single_le {x : X} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ w, nm (u x *ᵥ w) ≤ c * nm w) (w : (X → V) → ℂ) :
    nm (bat {x} u *ᵥ w) ≤ c * nm w := nm_le c0 <| by
  set e := Equiv.funSplitAt x V
  have up : ∀ y r y', Function.update (e.symm (y, r)) x y' = e.symm (y', r) := fun y r y' => funext fun x' => by
    by_cases k : x' = x
    · subst k; simp [e]
    · simp [e, k]
  have at' : ∀ y r, e.symm (y, r) x = y := fun y r => by simp [e]
  rw [nm_sq, nm_sq, ← e.symm.sum_comp, ← e.symm.sum_comp fun Γ => ‖w Γ‖ ^ 2, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun r _ => ?_
  have := pow_le_pow_left₀ (nm_nonneg _) (h fun y => w (e.symm (y, r))) 2
  rw [mul_pow, nm_sq, nm_sq] at this
  simp only [bat_single, up, at']
  exact this
theorem bat_le {c : X → ℝ} (c0 : ∀ x, 0 ≤ c x) (h : ∀ x w, nm (u x *ᵥ w) ≤ c x * nm w) (A : Finset X) :
    ∀ w, nm (bat A u *ᵥ w) ≤ (∏ x ∈ A, c x) * nm w := by
  induction A using Finset.induction_on with
  | empty => simp [bat_empty]
  | insert x A hx ih =>
    intro w
    rw [insert_eq, bat_union (disjoint_singleton_left.2 hx), ← mulVec_mulVec, ← insert_eq, prod_insert hx, mul_assoc]
    exact (bat_single_le (c0 x) (h x) _).trans (mul_le_mul_of_nonneg_left (ih w) (c0 x))
/-- The norm of a tensor product. -/
theorem lk_tens {P Q : X → V → Prop} {c : X → ℝ} (c0 : ∀ x, 0 ≤ c x) (h : ∀ x, Lk (P x) (u x) (Q x) (c x)) :
    Lk (fun Γ => ∀ x, P x (Γ x)) (tens u) (fun Γ => ∀ x, Q x (Γ x)) (∏ x, c x) := by
  refine (lk_mask (prod_nonneg fun x _ => c0 x)).2 fun w => ?_
  have e : mask (fun Γ => ∀ x, P x (Γ x)) (tens u) (fun Γ => ∀ x, Q x (Γ x))
      = bat univ fun x => mask (P x) (u x) (Q x) := by
    ext Γ Γ'
    simp only [mask, bat, tens, mem_univ, if_true]
    split_ifs with k
    · exact prod_congr rfl fun x _ => (if_pos ⟨k.1 x, k.2 x⟩).symm
    · rw [← forall_and, not_forall] at k
      obtain ⟨x, k⟩ := k
      exact (prod_eq_zero (mem_univ x) (if_neg k)).symm
  rw [e]
  exact bat_le c0 (fun x => (lk_mask (c0 x)).1 (h x)) univ w
theorem con_tens (h : ∀ x, Con (u x)) : Con (tens u) := con_lk.2 <| by
  simpa using lk_tens (c := fun _ => 1) (fun _ => zero_le_one) fun x => con_lk.1 (h x)
theorem con_bat (h : ∀ x ∈ A, Con (u x)) : Con (bat A u) := con_tens fun x => by
  split_ifs with k
  exacts [h x k, con_one]
theorem lk_bat_one (h : ∀ x ∈ A, Con (u x)) {x : X} (hx : x ∈ A) {P Q : V → Prop} {c : ℝ} (c0 : 0 ≤ c)
    (k : Lk P (u x) Q c) : Lk (fun Γ => P (Γ x)) (bat A u) (fun Γ => Q (Γ x)) c := by
  have := lk_tens (u := fun z => if z ∈ A then u z else 1) (P := fun z => if z = x then P else fun _ => True)
    (Q := fun z => if z = x then Q else fun _ => True) (c := fun z => if z = x then c else 1)
    (fun z => by split_ifs <;> positivity) fun z => by
      by_cases e : z = x
      · simpa [e, hx] using k
      · simp only [if_neg e]; split_ifs with a
        exacts [(h z a).lk, con_one.lk]
  rw [prod_ite_eq', if_pos (mem_univ _)] at this
  exact this.mono (fun Γ _ _ _ a z => by by_cases e : z = x <;> simp [e, a]) fun Γ a z => by
    by_cases e : z = x <;> simp [e, a]
theorem lk_bat_two (h : ∀ x ∈ A, Con (u x)) {x x' : X} (hx : x ∈ A) (hx' : x' ∈ A) (ne : x ≠ x')
    {P Q P' Q' : V → Prop} {c c' : ℝ} (c0 : 0 ≤ c) (c0' : 0 ≤ c') (k : Lk P (u x) Q c) (k' : Lk P' (u x') Q' c') :
    Lk (fun Γ => P (Γ x) ∧ P' (Γ x')) (bat A u) (fun Γ => Q (Γ x) ∧ Q' (Γ x')) (c * c') := by
  have := lk_tens (u := fun z => if z ∈ A then u z else 1)
    (P := fun z => if z = x then P else if z = x' then P' else fun _ => True)
    (Q := fun z => if z = x then Q else if z = x' then Q' else fun _ => True)
    (c := fun z => (if z = x then c else 1) * if z = x' then c' else 1)
    (fun z => by split_ifs <;> positivity) fun z => by
      by_cases e : z = x
      · simpa [e, hx, ne] using k
      by_cases e' : z = x'
      · simpa [e', hx', ne.symm] using k'
      · simp only [if_neg e, if_neg e', one_mul]; split_ifs with a
        exacts [(h z a).lk, con_one.lk]
  rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)] at this
  have t : ∀ {p p' : V → Prop} {Γ : X → V}, p (Γ x) ∧ p' (Γ x') →
      ∀ z, (if z = x then p else if z = x' then p' else fun _ => True) (Γ z) := fun a z => by
    split_ifs with e e'
    exacts [e ▸ a.1, e' ▸ a.2, trivial]
  exact this.mono (fun Γ _ _ _ a => t a) fun Γ a => t a
/-- It is enough to bound bat A u with the registers outside A fixed. -/
theorem lk_off {P Q : (X → V) → Prop} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ Γ0, Lk P (bat A u) (fun Γ => Q Γ ∧ Off A Γ0 Γ) c) :
    Lk P (bat A u) Q c := 
  Lk.blocks (fun Γ => fun x : {x // x ∉ A} => Γ x) (fun _ _ z => funext fun x => bat_off z x x.2) c0 fun k v hv => by
    by_cases z : v = 0
    · rw [z, mulVec_zero, show cut P 0 = 0 from funext fun _ => ite_self _, nm_zero, mul_zero]
    · obtain ⟨Γ0, n⟩ := Function.ne_iff.1 z
      exact h Γ0 v fun Γ a => ⟨(hv Γ a).1, fun x hx => congrFun ((hv Γ a).2.trans (hv Γ0 n).2.symm) ⟨x, hx⟩⟩
end tens

end DepthBound
