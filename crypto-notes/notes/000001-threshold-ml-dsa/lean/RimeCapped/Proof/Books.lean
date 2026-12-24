import RimeCapped.Statement.Box
import RimeCapped.Statement.Constants
import Common.Tools.Ring
/-! # The books under the steps, and the ledger in matrix form -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Matrix Common Row
variable {ρ : Row} {κ : Choice} {n : ℕ} {P : ℝ} {c : Challenge}

/-! ## The product by a challenge -/
theorem times_mulVec (c : Challenge) (y : Vec n ℝ) : times n c *ᵥ y = scale c y := by
  funext p
  simp only [mulVec, dotProduct, times, Matrix.of_apply, scale, ringMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp
theorem energy_eq_dot {m : ℕ} (v : Fin m → ℝ) : energy v = v ⬝ᵥ v := by simp only [energy, dotProduct, sq]
theorem energy_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
/-- The polynomial with the number j of a vector. -/
def block (v : Vec n ℝ) (j : Fin n) : Vec 1 ℝ := fun i => v (finProdFinEquiv (j, i.modNat))
theorem energy_pairs (v : Vec n ℝ) : energy v = ∑ j, ∑ k, v (finProdFinEquiv (j, k)) ^ 2 := by
  rw [energy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
theorem energy_blocks (v : Vec n ℝ) : energy v = ∑ j, energy (block v j) := by
  rw [energy_pairs]
  refine sum_congr rfl fun j _ => ?_
  rw [energy_pairs (n := 1), Fin.sum_univ_one]
  simp only [block, Negacyclic.modNat_pair]
theorem block_scale (c : Challenge) (v : Vec n ℝ) (j : Fin n) : block (scale c v) j = scale c (block v j) := by
  funext i
  simp only [block, scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
/-- The bound on the peak holds for n polynomials. -/
theorem Peak.lift (h : Peak P c) (v : Vec n ℝ) : energy (scale c v) ≤ P * energy v := by
  rw [energy_blocks, energy_blocks v, mul_sum]
  exact sum_le_sum fun j _ => by rw [block_scale]; exact h _
theorem psd_of_form {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v) : M.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.2 ⟨by simpa [IsHermitian] using hM, fun v => by simpa using h v⟩
theorem form_of_psd {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} (h : M.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  simpa using h.dotProduct_mulVec_nonneg v
theorem form_times (c : Challenge) (w v : Vec n ℝ) :
    v ⬝ᵥ ((times n c)ᵀ * diagonal w⁻¹ * times n c) *ᵥ v = ∑ i, scale c v i ^ 2 / w i := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, times_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.inv_apply]
  exact sum_congr rfl fun _ _ => by ring
theorem Peak.psd (h : Peak P c) : (P • 1 - (times n c)ᵀ * times n c).PosSemidef := by
  refine psd_of_form (by simp [transpose_mul]) fun v => ?_
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    times_mulVec, ← energy_eq_dot, ← energy_eq_dot]
  exact sub_nonneg.2 (h.lift v)
/-- The transpose is bounded in the same way. -/
theorem Peak.psd' (h : Peak P c) (hP : 0 ≤ P) : (P • 1 - times n c * (times n c)ᵀ).PosSemidef := by
  refine psd_of_form (by simp [transpose_mul]) fun v => ?_
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← energy_eq_dot, ← energy_eq_dot, smul_eq_mul, sub_nonneg]
  set u := (times n c)ᵀ *ᵥ v with hu
  have e : energy u = v ⬝ᵥ scale c u := by
    rw [energy_eq_dot, ← times_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
  have cs : energy u ^ 2 ≤ energy v * energy (scale c u) := by
    rw [e]; exact sum_mul_sq_le_sq_mul_sq univ v (scale c u)
  have := mul_le_mul_of_nonneg_left (h.lift u) (energy_nonneg v)
  rcases (energy_nonneg u).eq_or_lt with z | z
  · rw [← z]; exact mul_nonneg hP (energy_nonneg v)
  · exact le_of_mul_le_mul_right (by nlinarith) z

/-! ## Counts and slots -/
namespace Books
variable {b : Books ρ} {ℓ m : ℕ}
/-- The open slots lie below the number of slots so far, and the counts lie within their bounds. -/
structure Sound (b : Books ρ) : Prop where
  below : ∀ ℓ ∈ b.slots, ℓ < b.next
  next : b.next ≤ ρ.Qa
  att : b.att ≤ ρ.Qa
  res : b.res ≤ ρ.Q
theorem Sound.empty : (empty : Books ρ).Sound := ⟨by simp [Books.empty], zero_le, zero_le, zero_le⟩
theorem Sound.opened (h : b.Sound) (hm : b.next + m ≤ ρ.Qa) : (b.opened m).Sound :=
  ⟨fun ℓ hℓ => (mem_union.1 hℓ).elim (fun a => (h.below ℓ a).trans_le le_self_add) fun a => (mem_Ico.1 a).2, hm, h.att, h.res⟩
theorem Sound.drawn (h : b.Sound) (hm : b.att + m ≤ ρ.Qa) : (b.drawn m).Sound := ⟨h.below, h.next, hm, h.res⟩
theorem Sound.closed (h : b.Sound) (s : Finset ℕ) : (b.closed s).Sound :=
  ⟨fun ℓ hℓ => h.below ℓ (mem_sdiff.1 hℓ).1, h.next, h.att, h.res⟩
theorem Sound.answered (h : b.Sound) (hr : b.res < ρ.Q) (ℓ : ℕ) (I : Places ρ.m) (c : Challenge) : (b.answered ℓ I c).Sound :=
  ⟨fun k hk => h.below k (mem_of_mem_erase hk), h.next, h.att, hr⟩
theorem Sound.next_notMem (h : b.Sound) : b.next ∉ b.slots := fun a => lt_irrefl _ (h.below _ a)
theorem Sound.lt (h : b.Sound) (hℓ : ℓ ∈ b.slots) : ℓ < ρ.Qa := (h.below ℓ hℓ).trans_le h.next
theorem card_opened (h : ∀ ℓ ∈ b.slots, ℓ < b.next) (m : ℕ) : #(b.opened m).slots = #b.slots + m := by
  rw [opened, card_union_of_disjoint (disjoint_left.2 fun a ha hb => (h a ha).not_ge (mem_Ico.1 hb).1)]; simp
theorem slots_opened_one (b : Books ρ) : (b.opened 1).slots = insert b.next b.slots := by
  simp [opened]
theorem slots_closed_one (b : Books ρ) (ℓ : ℕ) : (b.closed {ℓ}).slots = b.slots.erase ℓ := sdiff_singleton_eq_erase ..
theorem card_closed (h : ℓ ∈ b.slots) : #(b.closed {ℓ}).slots + 1 = #b.slots := by
  rw [slots_closed_one, card_erase_add_one h]
theorem card_answered (h : ℓ ∈ b.slots) (I : Places ρ.m) (c : Challenge) : #(b.answered ℓ I c).slots + 1 = #b.slots :=
  card_erase_add_one h
end Books

/-! ## The ledger in matrix form -/
namespace Part
variable (X : Part ρ n) {b : Books ρ} {ℓ : ℕ}
/-- What a response on (I, c) takes out of the precision. -/
def charge (I : Places ρ.m) (c : Challenge) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ :=
  X.υ ^ 2 • ((times n c)ᵀ * diagonal (X.var I)⁻¹ * times n c)
theorem left_empty : X.left .empty = X.pool • 1 := by simp [left, Books.empty]
theorem left_drawn (m : ℕ) : X.left (b.drawn m) = X.left b := rfl
theorem left_congr {b' : Books ρ} (h : b'.slots = b.slots) (h' : b'.charged = b.charged) : X.left b' = X.left b := by
  rw [left, left, h, h']
theorem left_opened (h : ∀ ℓ ∈ b.slots, ℓ < b.next) (m : ℕ) : X.left (b.opened m) = X.left b - (m * X.p) • 1 := by
  rw [left, left, Books.card_opened h, Nat.cast_add, add_mul, ← sub_sub, sub_smul _ (m * X.p), sub_right_comm]; rfl
theorem left_closed (h : ℓ ∈ b.slots) : X.left (b.closed {ℓ}) = X.left b + X.p • 1 := by
  rw [left, left, ← Books.card_closed h, Nat.cast_add_one, add_one_mul, ← sub_sub, sub_smul _ X.p, sub_right_comm, sub_add_cancel]; rfl
theorem left_answered (h : ℓ ∈ b.slots) (I : Places ρ.m) (c : Challenge) :
    X.left (b.answered ℓ I c) = X.left b + (X.p • 1 - X.charge I c) := by
  rw [left, left, ← Books.card_answered h I c, Nat.cast_add_one, add_one_mul, ← sub_sub, sub_smul _ X.p]
  simp only [Books.answered, List.map_cons, List.sum_cons, charge]
  abel
theorem charge_transpose (I : Places ρ.m) (c : Challenge) : (X.charge I c)ᵀ = X.charge I c := by
  simp [charge, transpose_mul, Matrix.mul_assoc]
theorem form_charge (I : Places ρ.m) (c : Challenge) (v : Vec n ℝ) :
    v ⬝ᵥ X.charge I c *ᵥ v = X.υ ^ 2 * ∑ i, scale c v i ^ 2 / X.var I i := by
  rw [charge, smul_mulVec, dotProduct_smul, form_times, smul_eq_mul]
theorem left_transpose (b : Books ρ) : (X.left b)ᵀ = X.left b := by
  rw [left, transpose_sub, transpose_smul, transpose_one]
  congr 1
  induction b.charged with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, transpose_add, ih]; exact congrArg (· + _) (X.charge_transpose x.1 x.2)
theorem form_left (b : Books ρ) (v : Vec n ℝ) : v ⬝ᵥ X.left b *ᵥ v = (X.pool - #b.slots * X.p) * energy v -
    (b.charged.map fun x => X.υ ^ 2 * ∑ i, scale x.2 v i ^ 2 / X.var x.1 i).sum := by
  rw [left, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← energy_eq_dot, smul_eq_mul]
  congr 1
  induction b.charged with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, add_mulVec, dotProduct_add, ih, List.map_cons, List.sum_cons]
    exact congrArg (· + _) (X.form_charge x.1 x.2 v)
theorem psd_iff (b : Books ρ) (m : ℕ) : (X.left b - (m * X.p) • 1).PosSemidef ↔ ∀ v : Vec n ℝ,
    (b.charged.map fun x => X.υ ^ 2 * ∑ i, scale x.2 v i ^ 2 / X.var x.1 i).sum + (#b.slots + m) * X.p * energy v ≤
      X.pool * energy v := by
  have e (v : Vec n ℝ) : v ⬝ᵥ (X.left b - (m * X.p) • 1) *ᵥ v = X.pool * energy v -
      ((b.charged.map fun x => X.υ ^ 2 * ∑ i, scale x.2 v i ^ 2 / X.var x.1 i).sum + (#b.slots + m) * X.p * energy v) := by
    rw [sub_mulVec, dotProduct_sub, form_left, smul_mulVec, one_mulVec, dotProduct_smul, ← energy_eq_dot, smul_eq_mul]; ring
  exact ⟨fun h v => sub_nonneg.1 (e v ▸ form_of_psd h v),
    fun h => psd_of_form (by simp [left_transpose]) fun v => e v ▸ sub_nonneg.2 (h v)⟩

/-- What the premises give for each part. -/
structure Fine : Prop where
  share : 0 ≤ X.υ
  spare : 0 ≤ X.D
  reserve : X.p = X.υ ^ 2 * ρ.P / X.D
  idle : X.D = 0 → X.υ = 0
  wide : ∀ I i, X.D < X.var I i
  peak : 0 < ρ.P
  pool : 0 ≤ X.pool
variable {X}
theorem Fine.p_nonneg (h : X.Fine) : 0 ≤ X.p := by
  have := h.spare; have := h.peak; rw [h.reserve]; positivity
/-- A response uses no more than the reserve of its slot. -/
theorem Fine.rest_psd (h : X.Fine) (hc : Peak ρ.P c) (I : Places ρ.m) : (X.p • 1 - X.charge I c).PosSemidef := by
  refine psd_of_form (by simp [charge_transpose]) fun v => ?_
  rw [sub_mulVec, dotProduct_sub, form_charge, smul_mulVec, one_mulVec, dotProduct_smul, ← energy_eq_dot, smul_eq_mul, sub_nonneg,
    h.reserve]
  rcases h.spare.eq_or_lt with z | z
  · simp [h.idle z.symm]
  calc _ ≤ X.υ ^ 2 * ∑ i, scale c v i ^ 2 / X.D := by gcongr with i; exact (h.wide I i).le
    _ ≤ X.υ ^ 2 * (ρ.P * energy v / X.D) := by rw [← sum_div]; gcongr; exact hc.lift v
    _ = _ := by ring
end Part

/-- The ledger holds with m more slots if and only if both precisions stay positive semidefinite. -/
theorem Books.holds_iff (b : Books ρ) (m : ℕ) : b.Holds m ↔ ((part1 ρ).left b - (m * (part1 ρ).p) • 1).PosSemidef ∧
    ((part2 ρ).left b - (m * (part2 ρ).p) • 1).PosSemidef := by
  rw [Part.psd_iff, Part.psd_iff]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  simp only [part1, energy, ← sum_div, mul_div_assoc]
theorem Books.holds_zero (b : Books ρ) : b.Holds 0 ↔ ((part1 ρ).left b).PosSemidef ∧ ((part2 ρ).left b).PosSemidef := by
  simpa using b.holds_iff 0
theorem Fit.eta_lt_one (F : Fit ρ κ) : ρ.η < 1 := by
  obtain ⟨⟨a, -, b⟩, -⟩ := F.smoothing; linarith
theorem Fit.part1 (F : Fit ρ κ) : (part1 ρ).Fine := by
  obtain ⟨⟨u, -⟩, -, e, z, p, a, -⟩ := F.shares
  have v := F.variances.1
  exact ⟨u, mul_nonneg e v.le, rfl, fun h => (z ((mul_eq_zero.1 h).resolve_right v.ne')).1,
    fun _ _ => mul_lt_of_lt_one_left v F.eta_lt_one, p, a⟩
theorem Fit.part2 (F : Fit ρ κ) : (part2 ρ).Fine := by
  obtain ⟨-, ⟨u, -⟩, e, z, p, -, a⟩ := F.shares
  obtain ⟨-, v, w⟩ := F.variances
  refine ⟨u, mul_nonneg e v.le, rfl, fun h => (z ((mul_eq_zero.1 h).resolve_right v.ne')).2,
    fun I i => (mul_lt_of_lt_one_left v F.eta_lt_one).trans_le ?_, p, a⟩
  show ρ.VB ≤ var I i
  unfold var; split_ifs; exacts [le_rfl, w.le]

/-! ## The ledger under the steps -/
namespace Books
variable {b : Books ρ} {ℓ m : ℕ}
theorem holds_empty (F : Fit ρ κ) : (empty : Books ρ).Holds 0 := by
  rw [holds_zero, Part.left_empty, Part.left_empty]
  exact ⟨PosSemidef.one.smul F.part1.pool, PosSemidef.one.smul F.part2.pool⟩
theorem Holds.opened (h : b.Holds m) (hb : ∀ ℓ ∈ b.slots, ℓ < b.next) : (b.opened m).Holds 0 := by
  rwa [holds_zero, Part.left_opened _ hb, Part.left_opened _ hb, ← holds_iff]
theorem Holds.drawn (h : b.Holds m) (k : ℕ) : (b.drawn k).Holds m := h
theorem Holds.closed (F : Fit ρ κ) (h : b.Holds 0) (hℓ : ℓ ∈ b.slots) : (b.closed {ℓ}).Holds 0 := by
  rw [holds_zero] at h ⊢
  rw [Part.left_closed _ hℓ, Part.left_closed _ hℓ]
  exact ⟨h.1.add (PosSemidef.one.smul F.part1.p_nonneg), h.2.add (PosSemidef.one.smul F.part2.p_nonneg)⟩
theorem Holds.answered (F : Fit ρ κ) (h : b.Holds 0) (hℓ : ℓ ∈ b.slots) (I : Places ρ.m) (hc : Peak ρ.P c) :
    (b.answered ℓ I c).Holds 0 := by
  rw [holds_zero] at h ⊢
  rw [Part.left_answered _ hℓ, Part.left_answered _ hℓ]
  exact ⟨h.1.add (F.part1.rest_psd hc I), h.2.add (F.part2.rest_psd hc I)⟩
end Books
end RimeCapped
