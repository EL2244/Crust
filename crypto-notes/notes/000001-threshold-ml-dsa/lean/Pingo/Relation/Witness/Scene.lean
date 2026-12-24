import Pingo.Relation.Main

/-! # A scene for the relation at the row 5 of 5

One proof at the first row of parameters: an admissible challenge of 49 signs, a `κ` with 128 nonzero coefficients, a direction
of length close to `2¹³`, the rounded matrix of a reflection, which has no zero entry, masks with six nonzero pieces, and bits
whose sums are 1, 3 and 6. The scores that the equations allow for these early values lie in `[-2, 14]`. -/
noncomputable section
namespace Pingo.Relation.Witness
open Finset Coin Scores

/-- The row 5 of 5. -/
def row : Row :=
  ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376, 7374370726287385786, 14323120023788740558, 50⟩

theorem row_tuned : Tuned row := allTuned row List.mem_cons_self

/-- A challenge, by the places of its nonzero coefficients and of its negative ones. -/
def c (k : Fin 256) : ℤ :=
  if (0x40860226058072000000800205531000020030320840850020000252c9c0c08 : ℕ).testBit k then
    if (0x4006002400801200000080020100000000001032000084000000004248c0400 : ℕ).testBit k then -1 else 1
  else 0

def kappa (t : Fin 128) : ℤ := if t = 0 then 51000 else ((53 * t.val ^ 2 + 7 * t.val) % 601 : ℕ) - 300

def dir (t : Fin 257) : ℤ := ((37 * t.val ^ 2 + 39 * t.val + 5) % 1777 : ℕ) - 888

/-- `2²⁴ (2/257 - 1)` on the diagonal and `2²⁴ · 2/257` elsewhere, rounded. -/
def matrix (i t : Fin 257) : ℤ := 130562 - if i = t then 2 ^ 24 else 0

/-- The reflection in the line of the vector of ones. -/
def mirror : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257 := (ℝ ∙ (WithLp.toLp 2 fun _ => 1 : Glaze.Vec 257)).reflection

/-- The public values, with the sent score `o`. -/
def pub (o : Score) : Public := ⟨c, matrix, 3100000000, o⟩

/-- The early values, with the direction stretched by `g`. -/
def early (g : ℤ) : Early := ⟨kappa, fun | .dir t => g * dir t | .u => 3000000000⟩

/-- The scores that are allowed for the early values. -/
def scores (r : Row) (g : ℤ) : Set ℤ := allowed r c matrix 3100000000 (some (early g))

/-- The values that the tuples below vary, with the honest ones as defaults. -/
structure Pick where
  g : ℤ := 1
  shell : ℕ := 2
  radius : ℤ := 66000
  pad : ℤ := 173428
  product : ℤ := -1932934736753000
  gap : ℤ := -295485420298528710
  carry : ℤ := 1
  root1 : Fin 3 → ℤ := ![614, 11, 22]
  root3 : Fin 4 → ℤ := ![1572431430, 66861, 342, 452]
  root4 : Fin 3 → ℤ := ![11530, 126, 315]
  root6 : Fin 3 → ℤ := ![727, 36, 60]
  y1 : ℤ := 14320071772943352595
  y2 : ℤ := 2685023416
  z : ℤ := 2178344183
  sums : Fin 13 → ℤ := ![1, 6, 1, 3, 1, 6, 1, 6, 1, 3, 1, 6, 1]
  root5 : Fin 3 → ℤ := ![924, 0, 15]
  /-- A change of the shell bits `e₁, …, e₁₅`. -/
  bent : Fin 15 → ℤ := 0
  /-- A change of the half `t₀`. -/
  lift : ℤ := 0

/-- The shared values of a pick. -/
def Pick.shared (k : Pick) : Shared ℤ where
  kappa := kappa
  leaf := (early k.g).leaf
  later
    | .wrap => 1
    | .shell l => (if l.val + 1 = k.shell then 1 else 0) + k.bent l
    | .radius => k.radius
    | .pad => k.pad
    | .product => k.product
    | .gap => k.gap
    | .half l => k.sums l / 2 + if l = 0 then k.lift else 0
    | .carry => k.carry
    | .root1 j => k.root1 j
    | .root3 j => k.root3 j
    | .root4 j => k.root4 j
    | .root5 j => k.root5 j
    | .root6 j => k.root6 j
    | .y1 => k.y1
    | .y2 => k.y2
    | .z => k.z
  sums := k.sums

/-- The prover. -/
def owner : Fin row.T := ⟨0, by decide⟩

/-- The bits of the mask of the score. -/
def bits (l : Fin 13) (U : Sets row.T row.f) : Bool :=
  if l.val % 2 = 0 then decide (⟨1, by decide⟩ ∈ U.1 ∧ ⟨2, by decide⟩ ∈ U.1)
  else if l.val % 3 = 0 then decide (⟨1, by decide⟩ ∈ U.1) else true

/-- Each piece of a mask is its step `W`. -/
def pieces : Shared (Sets row.T row.f → ℤ) :=
  ⟨fun _ _ => step kappaSize, fun e _ => step e.size, fun e _ => step e.size, fun l U => (bits l U).toNat⟩

/-- What the prover sends for a pick. -/
def Pick.sent (k : Pick) : Sent := k.shared.masked (masks owner pieces)

theorem c_small : ∀ k, |c k| ≤ 1 := by decide +kernel

theorem kc_sums : ∑ k, spin c (whole kappa) k ^ 2 = 128455493560 ∧ ∑ k, spin c (whole kappa) k = 50194 ∧
    ∑ k : Fin 256, spin c (whole kappa) k * dir k.castSucc = 203517257 := by decide +kernel

theorem kc_sq : ∑ k, spin c (whole kappa) k ^ 2 = 128455493560 := kc_sums.1
theorem dir_sq : ∑ t, dir t ^ 2 = 67145600 := by decide +kernel

theorem turn (i : Fin 257) : ∑ t, matrix i t * dir t = 130562 * -4766 - 2 ^ 24 * dir i := by
  have : ∑ t, dir t = -4766 := by decide +kernel
  simp only [matrix, sub_mul, sum_sub_distrib, ← mul_sum, this, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem turn_head : ∑ k : Fin 256, spin c (whole kappa) k * ∑ t, matrix k.castSucc t * dir t = -3445686623163960 := by
  have : ∀ k : Fin 256, spin c (whole kappa) k * (130562 * -4766 - 2 ^ 24 * dir k.castSucc) =
      130562 * -4766 * spin c (whole kappa) k - 2 ^ 24 * (spin c (whole kappa) k * dir k.castSucc) := fun k => by ring
  simp only [turn, this, sum_sub_distrib, ← mul_sum, kc_sums.2.1, kc_sums.2.2]
  norm_num

theorem turn_last : ∑ t, matrix (Fin.last 256) t * dir t = 8722650820 := by rw [turn]; decide +kernel

theorem turned (g x : ℤ) : ∑ i, Fin.snoc (α := fun _ => ℤ) (spin c (whole kappa)) x i * ∑ t, matrix i t * (g * dir t) =
    g * (-3445686623163960 + x * 8722650820) := by
  have this (i) : ∑ t, matrix i t * (g * dir t) = g * ∑ t, matrix i t * dir t := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, this, mul_left_comm _ g, ← mul_sum, turn_head, turn_last]
  ring

/-- The left sides, with the long sums written out. -/
def left' (r : Row) (o : Score) (k : Pick) : Rule → ℤ
  | .r1 => 4 * (8200 ^ 2 - k.g ^ 2 * 67145600) + 1
  | .r5 => 4 * (r.Bt ^ 2 - (128455493560 + k.pad ^ 2)) + 1
  | .r6 => 4 * (2 * k.pad - r.Bt ^ 2 + (128455493560 + k.pad ^ 2)) + 1
  | ρ => left r (pub o) k.shared ρ

/-- The right sides, likewise. -/
def right' (r : Row) (o : Score) (k : Pick) : Rule → ℤ
  | .r7 => k.g * (-3445686623163960 + k.pad * 8722650820)
  | ρ => right r (pub o) k.shared ρ

theorem left_eq (r : Row) (o : Score) (k : Pick) : left r (pub o) k.shared = left' r o k := funext fun ρ => by
  have key : ∑ i, k.shared.key (pub o) i ^ 2 = 128455493560 + k.pad ^ 2 := by rw [sum_key, ← kc_sq]; rfl
  cases ρ
  case r1 =>
    have : ∑ t, k.shared.a t ^ 2 = k.g ^ 2 * 67145600 := by
      rw [← dir_sq, mul_sum]; exact sum_congr rfl fun t _ => mul_pow _ _ _
    simp only [left, left', this]
  case r5 => simp only [left, left', key]
  case r6 => simp only [left, left', key]; rfl
  all_goals rfl

theorem right_eq (r : Row) (o : Score) (k : Pick) : right r (pub o) k.shared = right' r o k := funext fun ρ => by
  cases ρ
  case r7 => exact turned k.g k.pad
  all_goals rfl

theorem value_const {T f : ℕ} (i : Fin T) (w : ℤ) : value (without i fun _ : Sets T f => w) = (T - 1).choose f * w := by
  rw [value_without, sum_const, card_without, nsmul_eq_mul]

theorem masks_eq : masks owner pieces =
    ⟨fun _ => 6 * step kappaSize, fun e => 6 * step e.size, fun e => 6 * step e.size, ({} : Pick).sums⟩ := by
  have six (w : ℤ) : value (without owner fun _ : Sets row.T row.f => w) = 6 * w := by
    rw [value_const, show (row.T - 1).choose row.f = 6 by decide +kernel]; rfl
  refine Shared.ext (funext fun _ => six _) (funext fun _ => six _) (funext fun _ => six _) ?_
  decide +kernel

theorem mask_eq : mask owner bits = 5981 := by decide +kernel

theorem values_sent (k : Pick) (h : k.sums = ({} : Pick).sums) : values owner pieces k.sent = k.shared :=
  undone _ _ _ _ _ (by rw [masks_eq]; exact h)

theorem pieces_short : pieces.Pieces owner bits := by
  have this (m) : |step m| < 17 * step m := by
    have : 0 < step m := by rw [step]; positivity
    rw [abs_of_pos this]; omega
  exact ⟨fun _ _ _ => this _, fun _ _ _ => this _, fun _ _ _ => this _, fun _ _ _ => rfl⟩

theorem ranged (o : Score) : (pub o).Ranged :=
  ⟨c_small, fun i t => by simp only [pub, matrix]; split_ifs <;> norm_num, by norm_num [pub]⟩

theorem near_mirror : Near near matrix mirror := fun v => by
  refine (rounded (1 / 2) 0 matrix (fun i t => 2 / 257 - if i = t then 1 else 0) mirror (fun i t => ?_) (fun v => ?_) v).trans
    (mul_le_mul_of_nonneg_right (by norm_num [near]) (norm_nonneg _))
  · simp only [matrix]; split_ifs <;> norm_num [abs_le]
  · rw [zero_mul, norm_le_zero_iff, sub_eq_zero, mirror, Submodule.reflection_singleton_apply]
    ext i
    simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, sub_mul, sum_sub_distrib, ← mul_sum]
    ring

theorem ceilings : Ceilings fun l => ends l / 2 ^ 12 := fun l _ => by
  rw [mul_div_cancel₀ _ (by norm_num), Int.ceil_natCast]

/-- The allowed scores lie in `[-2, 14]`. -/
theorem scores_small : ∀ n ∈ scores row 1, -2 ≤ n ∧ n ≤ 14 := fun n hn => by
  obtain ⟨-, ϱ, h0, h1, h⟩ := bracket row c matrix _ (early 1) row_tuned n hn
  have pad : padOf row c kappa = 173428 := by rw [padOf, kc_sq]; decide +kernel
  have top : ends ((early 1).top 3100000000) = 66504 := by decide +kernel
  have turn : ∑ i, keyOf row c (early 1).kappa i * ∑ t, matrix i t * (early 1).a t = -1932934736753000 :=
    (turned 1 (padOf row c kappa)).trans (by rw [pad]; norm_num)
  rw [top] at h1
  rw [turn, abs_le] at h
  simp only [row] at h
  omega

/-- With a direction thirty times too long, no score is allowed. -/
theorem scores_long : scores row 30 = ∅ := Set.eq_empty_of_forall_notMem fun n hn => by
  have h := (bracket row c matrix _ (early 30) row_tuned n hn).1.1
  have : ∑ t, (early 30).a t ^ 2 = 30 ^ 2 * 67145600 := by
    rw [← dir_sq, mul_sum]; exact sum_congr rfl fun t _ => mul_pow _ _ _
  omega

end Pingo.Relation.Witness
