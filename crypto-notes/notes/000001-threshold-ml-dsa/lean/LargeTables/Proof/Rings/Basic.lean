import LargeTables.Statement.Engine.Rings
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.Spare
import SeedEngine.Proof.Slots

/-! # Points on polynomials, in the ring of points and in rings above it -/
noncomputable section
namespace LargeTables
open Finset Function Classical SeedEngine Polynomial
namespace Ring
variable {H σ : Type} (k : Ring H σ) {R R' : Type} [CommRing R] [CommRing R']

/-- The points y of S lie on a polynomial over R of degree at most d with the values m at all slots. Holders and slots stand at their images under φ. -/
def Has (φ : k.P →+* R) (S : Finset H) (d : ℕ) (y : H → R) (m : σ → R) : Prop :=
  ∃ g : R[X], g.natDegree ≤ d ∧ (∀ j ∈ S, g.eval (φ (k.pts.x j)) = y j) ∧ ∀ s, g.eval (φ (k.slots.a s)) = m s

variable {k}
theorem map_weight (φ : k.P →+* R) (z : k.P) (S : Finset H) (j : H) : φ (k.pts.weight z S j) =
    ∏ l ∈ S.erase j, (φ z - φ (k.pts.x l)) * _root_.Ring.inverse (φ (k.pts.x j) - φ (k.pts.x l)) := by
  rw [Points.weight, map_prod]
  refine prod_congr rfl fun l hl => ?_
  rw [map_mul, map_sub, Proof.map_ringInverse φ (k.pts.apart j l (ne_of_mem_erase hl).symm), map_sub]
/-- Interpolation through the points of S, in a ring above the points. -/
theorem eval_weights (φ : k.P →+* R) {S : Finset H} {g : R[X]} (hg : g.natDegree < #S) (z : k.P) :
    ∑ j ∈ S, φ (k.pts.weight z S j) * g.eval (φ (k.pts.x j)) = g.eval (φ z) := by
  rw [Interp.eval_eq (fun j => φ (k.pts.x j)) S (fun i _ j _ h => by simpa using (k.pts.apart i j h).map φ) g hg (φ z)]
  exact sum_congr rfl fun j _ => by rw [map_weight]

namespace Has
variable {φ : k.P →+* R} {S S' : Finset H} {d d' : ℕ} {y y' : H → R} {m m' : σ → R}
theorem congr (h : k.Has φ S d y m) (hy : ∀ j ∈ S, y j = y' j) (hm : ∀ s, m s = m' s) : k.Has φ S d y' m' :=
  let ⟨g, a, b, c⟩ := h; ⟨g, a, fun j hj => (b j hj).trans (hy j hj), fun s => (c s).trans (hm s)⟩
theorem mono (h : k.Has φ S d y m) (hd : d ≤ d') : k.Has φ S d' y m := let ⟨g, a, b⟩ := h; ⟨g, a.trans hd, b⟩
theorem subset (h : k.Has φ S d y m) (hS : S' ⊆ S) : k.Has φ S' d y m := let ⟨g, a, b, c⟩ := h; ⟨g, a, fun j hj => b j (hS hj), c⟩
theorem const (φ : k.P →+* R) (S : Finset H) (d : ℕ) (c : R) : k.Has φ S d (fun _ => c) fun _ => c := ⟨C c, by simp, by simp, by simp⟩
theorem zero (φ : k.P →+* R) (S : Finset H) (d : ℕ) : k.Has φ S d (fun _ => 0) fun _ => 0 := const φ S d 0
theorem add (h : k.Has φ S d y m) (h' : k.Has φ S d y' m') : k.Has φ S d (fun j => y j + y' j) fun s => m s + m' s :=
  let ⟨g, a, b, c⟩ := h; let ⟨g', a', b', c'⟩ := h'
  ⟨g + g', (natDegree_add_le _ _).trans (max_le a a'), fun j hj => by rw [eval_add, b j hj, b' j hj], fun s => by rw [eval_add, c, c']⟩
theorem neg (h : k.Has φ S d y m) : k.Has φ S d (fun j => -y j) fun s => -m s :=
  let ⟨g, a, b, c⟩ := h; ⟨-g, by simpa using a, fun j hj => by rw [eval_neg, b j hj], fun s => by rw [eval_neg, c]⟩
theorem sub (h : k.Has φ S d y m) (h' : k.Has φ S d y' m') : k.Has φ S d (fun j => y j - y' j) fun s => m s - m' s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem mul (h : k.Has φ S d y m) (h' : k.Has φ S d' y' m') : k.Has φ S (d + d') (fun j => y j * y' j) fun s => m s * m' s :=
  let ⟨g, a, b, c⟩ := h; let ⟨g', a', b', c'⟩ := h'
  ⟨g * g', natDegree_mul_le.trans (add_le_add a a'), fun j hj => by rw [eval_mul, b j hj, b' j hj], fun s => by rw [eval_mul, c, c']⟩
theorem const_mul (c : R) (h : k.Has φ S d y m) : k.Has φ S d (fun j => c * y j) fun s => c * m s := by simpa using (const φ S 0 c).mul h
theorem mul_const (h : k.Has φ S d y m) (c : R) : k.Has φ S d (fun j => y j * c) fun s => m s * c := h.mul (const φ S 0 c)
theorem smul {A : Type} [CommRing A] [Algebra A R] (c : A) (h : k.Has φ S d y m) : k.Has φ S d (fun j => c • y j) fun s => c • m s := by
  simpa only [Algebra.smul_def] using h.const_mul (algebraMap A R c)
theorem sum {ι : Type} (t : Finset ι) {y : ι → H → R} {m : ι → σ → R} (h : ∀ i ∈ t, k.Has φ S d (y i) (m i)) :
    k.Has φ S d (fun j => ∑ i ∈ t, y i j) fun s => ∑ i ∈ t, m i s := by
  induction t using Finset.induction_on with
  | empty => simpa using zero φ S d
  | insert i t hi ih => simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add (ih fun l hl => h l (mem_insert_of_mem hl))
theorem list_sum {ι : Type} (t : List ι) {y : ι → H → R} {m : ι → σ → R} (h : ∀ i ∈ t, k.Has φ S d (y i) (m i)) :
    k.Has φ S d (fun j => (t.map (y · j)).sum) fun s => (t.map (m · s)).sum := by
  induction t with
  | nil => simpa using zero φ S d
  | cons i t ih => simpa using (h i (by simp)).add (ih fun l hl => h l (by simp [hl]))
theorem ite (p : Prop) [Decidable p] (h : k.Has φ S d y m) (h' : k.Has φ S d y' m') :
    k.Has φ S d (fun j => if p then y j else y' j) fun s => if p then m s else m' s := by split_ifs <;> assumption
theorem pointPow (φ : k.P →+* R) (S : Finset H) (n : ℕ) : k.Has φ S n (fun j => φ (k.pts.x j) ^ n) fun s => φ (k.slots.a s) ^ n :=
  ⟨X ^ n, natDegree_X_pow_le n, by simp, by simp⟩
/-- An additive map that commutes with points and slots keeps the polynomial. -/
theorem map {k' : Ring H σ} {φ' : k'.P →+* R'} (e : R →+ R') (hp : ∀ j z, e (φ (k.pts.x j) * z) = φ' (k'.pts.x j) * e z)
    (hs : ∀ s z, e (φ (k.slots.a s) * z) = φ' (k'.slots.a s) * e z) (h : k.Has φ S d y m) : k'.Has φ' S d (fun j => e (y j)) fun s => e (m s) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have key (b : R) (b' : R') (hb : ∀ z, e (b * z) = b' * e z) : (∑ i ∈ range (d + 1), monomial i (e (g.coeff i))).eval b' = e (g.eval b) := by
    have hpow (i : ℕ) : ∀ z : R, e (z * b ^ i) = e z * b' ^ i := by
      induction i with
      | zero => simp
      | succ i ih => intro z; rw [show z * b ^ (i + 1) = b * (z * b ^ i) by ring, hb, ih]; ring
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h1), map_sum, eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [eval_monomial, hpow]
  exact ⟨_, natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.1 hi)),
    fun j hj => by rw [key _ _ (hp j), h2 j hj], fun s => by rw [key _ _ (hs s), h3 s]⟩
/-- The weights at a slot over more points than the degree give the value. -/
theorem slot (h : k.Has φ S d y m) (hS : S' ⊆ S) (hd : d < #S') (s : σ) : ∑ j ∈ S', φ (k.pts.weight (k.slots.a s) S' j) * y j = m s := by
  obtain ⟨g, a, b, c⟩ := h
  rw [← c, ← eval_weights φ (a.trans_lt hd)]
  exact sum_congr rfl fun j hj => by rw [b j (hS hj)]
/-- They also give the point of each holder. -/
theorem point (h : k.Has φ S d y m) (hS : S' ⊆ S) (hd : d < #S') {l : H} (hl : l ∈ S) :
    ∑ j ∈ S', φ (k.pts.weight (k.pts.x l) S' j) * y j = y l := by
  obtain ⟨g, a, b, -⟩ := h
  rw [← b l hl, ← eval_weights φ (a.trans_lt hd)]
  exact sum_congr rfl fun j hj => by rw [b j (hS hj)]
theorem unique (h : k.Has φ S d y m) (h' : k.Has φ S d y m') (hd : d < #S) : m = m' :=
  funext fun s => (h.slot subset_rfl hd s).symm.trans (h'.slot subset_rfl hd s)
/-- The polynomial through S reaches all holders. -/
theorem extended (h : k.Has φ S d y m) (hd : d < #S) (T : Finset H) :
    k.Has φ T d (fun l => ∑ j ∈ S, φ (k.pts.weight (k.pts.x l) S j) * y j) m := by
  obtain ⟨g, a, b, c⟩ := h
  refine ⟨g, a, fun l _ => ?_, c⟩
  rw [← eval_weights φ (a.trans_lt hd)]
  exact sum_congr rfl fun j hj => by rw [b j hj]
/-- Values at the slots in U and points on B fix a polynomial of degree under #U + #B. -/
theorem ext {U : Finset σ} {B : Finset H} (h : k.Has φ S d y m) (h' : k.Has φ S d y' m') (hB : B ⊆ S) (hd : d < #U + #B)
    (hm : ∀ s ∈ U, m s = m' s) (hy : ∀ j ∈ B, y j = y' j) : (∀ j ∈ S, y j = y' j) ∧ m = m' := by
  obtain ⟨g, a, b, c⟩ := h
  obtain ⟨g', a', b', c'⟩ := h'
  have : g = g' := by
    refine Interp.ext (fun u => φ (Sum.elim k.slots.a k.pts.x u)) (U.disjSum B) ?_ g g' (by rw [card_disjSum]; omega) (by rw [card_disjSum]; omega) ?_
    · rintro (s | j) - (t | l) - ne <;> rw [← map_sub] <;> refine IsUnit.map φ ?_
      exacts [k.slots.apart s t fun e => ne (e ▸ rfl), k.slots.slot s l, (k.slots.slot t).symm j, k.pts.apart j l fun e => ne (e ▸ rfl)]
    · rintro (s | j) hu
      · simp only [Sum.elim_inl, c, c']; exact hm s (by simpa using hu)
      · have hj : j ∈ B := by simpa using hu
        simp only [Sum.elim_inr, b j (hB hj), b' j (hB hj)]; exact hy j hj
  subst this
  exact ⟨fun j hj => (b j hj).symm.trans (b' j hj), funext fun s => (c s).symm.trans (c' s)⟩
end Has
/-- Any points have a polynomial of degree under their number. -/
theorem has_through (φ : k.P →+* R) (S : Finset H) (y : H → R) :
    k.Has φ S (#S - 1) y fun s => ∑ j ∈ S, φ (k.pts.weight (k.slots.a s) S j) * y j :=
  ⟨Interp.through (fun j => φ (k.pts.x j)) S y, Interp.natDegree_through .., fun _ hj => Interp.eval_through_node _ S
    (fun i _ j _ h => by simpa using (k.pts.apart i j h).map φ) y hj, fun s => by rw [Interp.eval_through]; simp only [map_weight]⟩

/-! ## In the ring of points -/
variable {S S' B : Finset H} {d : ℕ} {y y' : H → k.P} {m m' : σ → k.P} {U : Finset σ}
theorem fits_iff : k.Fits S d y ↔ ∃ m, k.Has (.id _) S d y m :=
  ⟨fun ⟨g, a, b⟩ => ⟨_, g, a, b, fun _ => rfl⟩, fun ⟨_, g, a, b, _⟩ => ⟨g, a, b⟩⟩
theorem Has.fits (h : k.Has (.id _) S d y m) : k.Fits S d y := fits_iff.2 ⟨m, h⟩
theorem Has.extend (h : k.Has (.id _) S d y m) (hS : S' ⊆ S) (hd : d < #S') (s : σ) : k.extend S' y (k.slots.a s) = m s := h.slot hS hd s
theorem Has.extend_point (h : k.Has (.id _) S d y m) (hS : S' ⊆ S) (hd : d < #S') {l : H} (hl : l ∈ S) : k.extend S' y (k.pts.x l) = y l :=
  h.point hS hd hl
theorem Fits.has (h : k.Fits S d y) (hd : d < #S) : k.Has (.id _) S d y fun s => k.extend S y (k.slots.a s) :=
  let ⟨_, h⟩ := fits_iff.1 h; h.congr (fun _ _ => rfl) fun s => (h.extend subset_rfl hd s).symm
theorem extend_mem (y : H → k.P) {l : H} (hl : l ∈ S) : k.extend S y (k.pts.x l) = y l := by
  have := card_pos.2 ⟨l, hl⟩
  exact (has_through (.id _) S y).point subset_rfl (by omega) hl
theorem extend_congr (h : ∀ j ∈ S, y j = y' j) (z : k.P) : k.extend S y z = k.extend S y' z := sum_congr rfl fun j hj => by rw [h j hj]
theorem extend_add (S : Finset H) (y y' : H → k.P) (z : k.P) : k.extend S (fun j => y j + y' j) z = k.extend S y z + k.extend S y' z := by
  simp [Ring.extend, mul_add, sum_add_distrib]
theorem extend_sub (S : Finset H) (y y' : H → k.P) (z : k.P) : k.extend S (fun j => y j - y' j) z = k.extend S y z - k.extend S y' z := by
  simp [Ring.extend, mul_sub, sum_sub_distrib]
theorem extend_neg (S : Finset H) (y : H → k.P) (z : k.P) : k.extend S (fun j => -y j) z = -k.extend S y z := by simp [Ring.extend]
theorem extend_zero (S : Finset H) (z : k.P) : k.extend S (fun _ => 0) z = 0 := by simp [Ring.extend]
theorem extend_mul (S : Finset H) (c : k.P) (y : H → k.P) (z : k.P) : k.extend S (fun j => c * y j) z = c * k.extend S y z := by
  simp [Ring.extend, mul_sum, mul_left_comm]
theorem extend_smul (S : Finset H) (c : k.A) (y : H → k.P) (z : k.P) : k.extend S (fun j => c • y j) z = c • k.extend S y z := by
  simp [Ring.extend, smul_sum]
theorem extend_sum {ι : Type} (t : Finset ι) (S : Finset H) (y : ι → H → k.P) (z : k.P) :
    k.extend S (fun j => ∑ i ∈ t, y i j) z = ∑ i ∈ t, k.extend S (y i) z := by simp only [Ring.extend, mul_sum]; exact sum_comm
end Ring
end LargeTables
