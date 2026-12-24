import Ml87.Glaze.SetCounts.Proof.Normal
import Ml87.Glaze.SetCounts.Proof.Counts
-- A copy of `Glaze.SetCounts.Proof.Account` at the constants of ML-DSA-87.
/-! # The account never runs out -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Common.Gauss Flurry.Bridged Finset Function Classical Real Matrix
open JointTest (Chal)
open Glaze.Game.Joined.Counted (power)
variable {n : ℕ} {W Y : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}

theorem times_mulVec (c : Chal) (y : Vec n ℝ) : times c *ᵥ y = scale c y := Flurry.Bridged.times_mulVec c y
theorem power_eq (c : Chal) (j) : power c j = Challenge.spec c (Challenge.zeta j) := by
  rw [power, Challenge.spec, Challenge.evalAt, Challenge.zeta, Challenge.om, ← Complex.exp_nat_mul]
  congr 5; funext k; congr 3; push_cast; ring
/-- The squared norm with a weight at each root. -/
def en (S : Fin 256 → ℝ) (y : Vec n ℝ) : ℝ := ∑ p : Fin n, ∑ j, S j * ‖Challenge.ev (fun r => y (finProdFinEquiv (p, r))) j‖ ^ 2 / 256
theorem en_power (c : Chal) (y : Vec n ℝ) : ∑ i, scale c y i ^ 2 = en (power c) y := by
  simp only [energy_spec, energy, en, power_eq]
theorem en_add (S S' : Fin 256 → ℝ) (y : Vec n ℝ) : en (S + S') y = en S y + en S' y := by
  simp only [en, Pi.add_apply, add_mul, add_div, sum_add_distrib]
theorem en_le {S : Fin 256 → ℝ} {B : ℝ} (h : ∀ j, S j ≤ B) (y : Vec n ℝ) : en S y ≤ B * ∑ i, y i ^ 2 := by
  have := energy_le (S := fun _ => B) (fun _ => le_rfl) y
  refine le_trans (sum_le_sum fun p _ => sum_le_sum fun j _ => ?_) this
  gcongr; exact h j
theorem quad_diag (Γ : Square n) (v y : Vec n ℝ) : y ⬝ᵥ (Γᵀ * diagonal v * Γ) *ᵥ y = ∑ i, v i * (Γ *ᵥ y) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun _ _ => by ring
theorem psd_of {M : Square n} (s : Mᵀ = M) (h : ∀ y, 0 ≤ y ⬝ᵥ M *ᵥ y) : M.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.2 ⟨by simpa [IsHermitian] using s, fun y => by rw [star_trivial]; exact h y⟩
theorem conj_symm (Γ : Square n) (v : Vec n ℝ) : (Γᵀ * diagonal v * Γ)ᵀ = Γᵀ * diagonal v * Γ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

variable (F) in
/-- A vector over the deviations of its parts, and its squared norm. -/
def even (y : Vec n ℝ) : Vec n ℝ := fun i => y i / √(F.least i.divNat)
variable (F) in
def sq (y : Vec n ℝ) : ℝ := ∑ i, even F y i ^ 2
theorem sq_nonneg' (y : Vec n ℝ) : 0 ≤ sq F y := sum_nonneg fun _ _ => sq_nonneg _
theorem scale_even (c : Chal) (y : Vec n ℝ) (i) : scale c (even F y) i = scale c y i / √(F.least i.divNat) := by
  simp only [scale, ringMul, even, fpe_div, sum_div, mul_div_assoc]
theorem quad_over (fit : F.Fits) (a : ℝ) (y : Vec n ℝ) : y ⬝ᵥ diagonal (fun i => a / F.least i.divNat) *ᵥ y = a * sq F y := by
  simp only [dotProduct, mulVec_diagonal, sq, even, mul_sum, div_pow, sq_sqrt (fit.2.2.2.2.1 _).le]
  exact sum_congr rfl fun _ _ => by ring
/-- The precision of a look through `e C` at variances of `k σ²` or more. -/
theorem gain_le (fit : F.Fits) (e : ℝ) (c : Chal) {k : ℝ} (hk : 0 < k) {v : Vec n ℝ} (hv : ∀ i, k * F.least i.divNat ≤ v i) (y : Vec n ℝ) :
    y ⬝ᵥ ((e • times c)ᵀ * diagonal v⁻¹ * (e • times c)) *ᵥ y ≤ e ^ 2 / k * en (power c) (even F y) := by
  rw [quad_diag, ← en_power, mul_sum, smul_mulVec, times_mulVec]
  refine sum_le_sum fun i _ => ?_
  have l := fit.2.2.2.2.1 i.divNat
  rw [scale_even, div_pow, sq_sqrt l.le, Pi.smul_apply, smul_eq_mul, mul_pow, div_mul_div_comm, Pi.inv_apply, ← div_eq_inv_mul]
  gcongr; exact hv i

variable (F) in
/-- What the steps read of a block. -/
structure Fine (B : Block n W Y) : Prop where
  one : 1 ≤ B.t
  floor : F.floor ≤ (1 - F.η) • B.narrow
  least : B.e = 0 ∨ ∀ i, F.least i.divNat ≤ B.narrow i
  peaks : ∀ x ∈ B.armed, ∀ j, power x.1.c j ≤ F.peak
theorem slot_eq (B : Block n W Y) : B.slot F = fun i => B.e ^ 2 / B.t * (F.peak / F.η) / F.least i.divNat := funext fun i => by rw [Block.slot, mul_div_assoc, div_div]
theorem eta_pos (fit : F.Fits) : 0 < F.η := by linarith [fit.2.2.2.2.2.2.2.2.2.1]
namespace Fine
variable (fit : F.Fits) {B : Block n W Y} (h : Fine F B)
include fit h
theorem t_pos : (0 : ℝ) < B.t := by exact_mod_cast h.one
theorem slot_pos (e : B.e ≠ 0) (i) : 0 < B.slot F i :=
  mul_pos (div_pos (by positivity) (h.t_pos fit)) (div_pos fit.2.2.2.2.2.2.2.2.1 (mul_pos (eta_pos fit) (fit.2.2.2.2.1 _)))
omit fit h in
theorem slot_zero (e : B.e = 0) : B.slot F = 0 := funext fun i => by simp [Block.slot, e]
theorem slot_cases : B.slot F = 0 ∨ ∀ i, 0 < B.slot F i := (Classical.em (B.e = 0)).imp slot_zero (h.slot_pos fit)
theorem slot_psd : (diagonal (B.slot F)).PosSemidef := .diagonal fun i => (h.slot_cases fit).elim (fun e => by rw [e]) fun e => (e i).le
theorem narrow_pos (i) : 0 < B.narrow i := by
  have a := h.floor i; have b := fit.2.2.2.1 i; have c := fit.2.2.2.2.2.2.2.2.2.2.1
  simp only [Pi.smul_apply, smul_eq_mul] at a
  by_contra h; nlinarith
theorem part_le (i) : B.part F i ≤ F.η * B.narrow i := by
  rw [Block.part]
  split_ifs with e
  exacts [(mul_pos (eta_pos fit) (h.narrow_pos fit i)).le, mul_le_mul_of_nonneg_left (h.least.resolve_left e i) (eta_pos fit).le]
theorem fine_le : F.floor ≤ B.t • (B.cov - B.part F) := fun i => by
  have a := h.floor i; have b := fit.2.2.2.1 i; have c := h.part_le fit i
  have : (1 : ℝ) ≤ B.t := by exact_mod_cast h.one
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.sub_apply, Block.cov] at a ⊢
  nlinarith
/-- A slot covers one look at variances of `t η σ²` or more. -/
theorem covers {c : Chal} (hc : ∀ j, power c j ≤ F.peak) {v : Vec n ℝ} (hv : B.e = 0 ∨ ∀ i, B.t * F.η * F.least i.divNat ≤ v i) :
    (diagonal (B.slot F) - (B.e • times c)ᵀ * diagonal v⁻¹ * (B.e • times c)).PosSemidef := by
  rcases hv with e | hv
  · simpa [e] using h.slot_psd fit
  refine psd_of (by rw [transpose_sub, diagonal_transpose, conj_symm]) fun y => ?_
  have p := mul_pos (h.t_pos fit) (eta_pos fit)
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, slot_eq, quad_over fit]
  refine (gain_le fit _ c p hv y).trans ((mul_le_mul_of_nonneg_left (en_le hc _) (by positivity)).trans_eq ?_)
  rw [sq, ← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div]
theorem cov_ge : B.e = 0 ∨ ∀ i, B.t * F.least i.divNat ≤ (B.t • B.cov) i := h.least.imp_right fun l i => by
  simp only [Pi.smul_apply, nsmul_eq_mul, Block.cov]
  exact mul_le_mul_of_nonneg_left (by linarith [l i]) (h.t_pos fit).le
theorem rest_psd {x : Attempt n W Y} (hc : ∀ j, power x.c j ≤ F.peak) : (diagonal (B.slot F) - B.back x * (B.e • times x.c)).PosSemidef :=
  h.covers fit hc ((h.cov_ge fit).imp_right fun l i => le_trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (fit.2.2.2.2.1 _).le fit.2.2.2.2.2.2.2.2.2.2.1.le) (h.t_pos fit).le) (l i))
end Fine

/-- The weight of a place, and of all places that are taken. -/
def Frame.price (F : Frame n W) : F.Lane → ℝ := Sum.elim (fun k => F.weight (F.honest k.1.1)) 0
def taken (h : F.Lane → Option (Block n W Y)) : ℝ := ∑ k, (h (.inl k)).elim 0 fun _ => F.price (.inl k)
theorem taken_update {h : F.Lane → Option (Block n W Y)} {l : F.Lane} (B) : taken (update h l (some B)) = taken (update h l none) + F.price l := by
  rcases l with k | k
  · rw [taken, taken, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k), update_self, update_self, Option.elim_some, Option.elim_none, zero_add, add_comm]
    exact congrArg (· + _) (sum_congr rfl fun j m => by simp [ne_of_mem_erase m])
  · simp [taken, Frame.price]
/-- The state of the books and the precision of the account. -/
structure Within (b : Book F Y) (P : Square n) : Prop where
  fine : ∀ l, ∀ B ∈ b.held l, Fine F B ∧ B.e ^ 2 / B.t = F.price l
  symm : Pᵀ = P
  spent : ∀ k j, b.spent k j ≤ F.bound
  left : ∀ y, y ⬝ᵥ diagonal F.first *ᵥ y ≤ y ⬝ᵥ P *ᵥ y + taken b.held * (F.peak / F.η) * sq F y + ∑ k, F.weight (F.honest k.1) * en (b.spent k) (even F y)
theorem sized (fit : F.Fits) : F.Sized := ⟨fit.1, fit.2.1, fit.2.2.1⟩
theorem within_empty (fit : F.Fits) : Within (Book.empty : Book F Y) (diagonal F.first) :=
  ⟨fun _ _ h => (by cases h), diagonal_transpose _, fun _ _ => fit.2.2.2.2.2.2.2.1, fun y => by simp [taken, Book.empty, en]⟩
theorem held_eq {b : Book F Y} {l B} (e : b.held l = B) : b.held = update (update b.held l none) l B := by rw [update_idem, ← e, update_eq_self]
namespace Within
variable (fit : F.Fits) {b : Book F Y} {P : Square n} (h : Within b P) {l : F.Lane}
include fit h
theorem psd : P.PosSemidef := psd_of h.symm fun y => by
  have a := h.left y
  have q : 0 ≤ F.peak / F.η := (div_pos fit.2.2.2.2.2.2.2.2.1 (eta_pos fit)).le
  have s := sq_nonneg' (F := F) y
  have all : ∑ k : F.Pool, F.weight (F.honest k.1) = F.pools * ∑ t ∈ Icc 1 (F.N - F.T + 1), F.sets t * F.weight t := by
    rw [Fintype.sum_prod_type, ← show _ = ∑ t ∈ Icc 1 (F.N - F.T + 1), _ from sum_sets (sized fit) F.weight, mul_sum]; simp
  have t : taken b.held ≤ F.lanes * ∑ k : F.Pool, F.weight (F.honest k.1) := by
    refine (sum_le_sum (g := fun k => F.weight (F.honest k.1.1)) fun k _ => ?_).trans_eq (by rw [Fintype.sum_prod_type, mul_sum]; simp)
    cases b.held (.inl k); exacts [weight_nonneg _, le_rfl]
  have u : ∑ k, F.weight (F.honest k.1) * en (b.spent k) (even F y) ≤ (∑ k : F.Pool, F.weight (F.honest k.1)) * (F.bound * sq F y) := by
    rw [sum_mul]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (en_le (h.spent k) _) (weight_nonneg _)
  have f : F.first = fun i => (∑ k : F.Pool, F.weight (F.honest k.1)) * (F.bound + F.lanes * (F.peak / F.η)) / F.least i.divNat := funext fun i => by rw [Frame.first, all]; ring
  rw [f, quad_over fit] at a
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t q) s]
theorem others {B' : Option (Block n W Y)} (n : ∀ B ∈ B', Fine F B ∧ B.e ^ 2 / B.t = F.price l) (k) : ∀ B ∈ update b.held l B' k, Fine F B ∧ B.e ^ 2 / B.t = F.price k := by
  by_cases e : k = l
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h.fine k
theorem started {t v} (s : b.Starts l t v) {B} (e : (b.started l t v).held l = some B) : B.armed = [] ∧ Within (b.started l t v) (P - diagonal (B.slot F)) := by
  obtain ⟨free, one, fl, kind⟩ := s
  simp only [Book.started, update_self] at e
  have t0 : (t : ℝ) ≠ 0 := by positivity
  have new : Fine F B ∧ B.e ^ 2 / B.t = F.price l := by
    cases e
    rcases l with k | k
    · exact ⟨⟨one, fl, .inr (kind k rfl).2, by simp⟩, by simp only [Frame.price, Sum.elim_inl, Frame.honest, ← (kind k rfl).1]; rfl⟩
    · have : (1 : ℝ) - t * (1 / t) = 0 := by field_simp; ring
      exact ⟨⟨one, fl, .inl this, by simp⟩, by simp only [Block.e, Sum.elim_inr, this]; simp [Frame.price]⟩
  refine ⟨by cases e; rfl, h.others fit (by rintro _ ⟨⟩; cases e; exact new), by rw [transpose_sub, h.symm, diagonal_transpose], h.spent, fun y => ?_⟩
  have := h.left y
  simp only [Book.started, taken_update, sub_mulVec, dotProduct_sub, slot_eq, quad_over fit, new.2, ← free, update_eq_self]
  linarith
theorem armed {B} (e : b.held l = some B) {x : Attempt n W Y} (hx : ∀ j, power x.c j ≤ F.peak) (w) : Within (b.armed l B x w) P := by
  obtain ⟨f, p⟩ := h.fine l B e
  refine ⟨h.others fit (by rintro _ ⟨⟩; exact ⟨⟨f.1, f.2, f.3, List.forall_mem_cons.2 ⟨hx, f.4⟩⟩, p⟩), h.symm, h.spent, fun y => ?_⟩
  have := h.left y
  rw [held_eq e, taken_update, update_idem] at this
  simpa only [Book.armed, taken_update] using this
theorem dropped {B} (e : b.held l = some B) : Within (b.dropped l) (P + diagonal (B.slot F)) := by
  refine ⟨h.others fit (by simp), by rw [transpose_add, h.symm, diagonal_transpose], h.spent, fun y => ?_⟩
  have := h.left y
  rw [held_eq e, taken_update, update_idem] at this
  simp only [Book.dropped, add_mulVec, dotProduct_add, slot_eq, quad_over fit, (h.fine l B e).2]
  linarith
theorem released {B} (e : b.held l = some B) {x : Attempt n W Y} (hx : ∀ k, l = .inl k → ∀ r, b.spent k.1 r + power x.c r ≤ F.bound) :
    Within (b.released l x.c) (P + (diagonal (B.slot F) - B.back x * (B.e • times x.c))) := by
  have d := h.dropped fit e
  obtain ⟨f, p⟩ := h.fine l B e
  have g (y) : y ⬝ᵥ (B.back x * (B.e • times x.c)) *ᵥ y ≤ F.price l * en (power x.c) (even F y) := by
    rw [← p]
    rcases f.cov_ge fit with z | z
    · simp [z]
    · exact gain_le fit _ _ (f.t_pos fit) z y
  refine ⟨d.fine, by rw [← add_sub_assoc, transpose_sub, d.symm, Block.back, conj_symm], fun k j => ?_, fun y => ?_⟩
  · rcases l with k' | k'
    · by_cases c : k = k'.1
      · subst c; simpa [Book.released] using hx k' rfl j
      · simpa [Book.released, c] using h.spent k j
    · exact h.spent k j
  · have a := d.left y; have b' := g y
    rw [← add_sub_assoc, sub_mulVec, dotProduct_sub]
    rcases l with k | k
    · have : ∑ j, F.weight (F.honest j.1) * en ((b.released (.inl k) x.c).spent j) (even F y) =
          ∑ j, F.weight (F.honest j.1) * en (b.spent j) (even F y) + F.price (.inl k) * en (power x.c) (even F y) := by
        rw [← add_sum_erase _ _ (mem_univ k.1), ← add_sum_erase _ _ (mem_univ k.1), add_right_comm]
        refine congrArg₂ _ (by simp only [Book.released, Sum.elim_inl, update_self, en_add, Frame.price]; ring) (sum_congr rfl fun j m => ?_)
        simp only [Book.released, Sum.elim_inl, update_of_ne (ne_of_mem_erase m)]
      rw [this]
      exact a.trans (by simp only [Book.released, Book.dropped]; linarith)
    · simp only [Frame.price, Sum.elim_inr, Pi.zero_apply, zero_mul] at b'
      exact a.trans (by simp only [Book.released, Book.dropped, Sum.elim_inr]; linarith)
end Within
end SetCounts
