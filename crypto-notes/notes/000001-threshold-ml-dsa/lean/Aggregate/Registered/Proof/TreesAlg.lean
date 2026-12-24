import Aggregate.Registered.Proof.TreesRounds

/-! # Registered flat form: the true values of the product trees -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Inner.XLink
open Aggregate.Circuit.Compact (W)
open Aggregate.Flat (cat)
variable {E : Type} [Field E] [Fintype E] [CharP E 2]

theorem split_drop (a b : ℕ) (p : ℕ → E) (F : ℕ → E) : ∑ x ∈ range (2 ^ (a + b)), eqv (a + b) p x * F x =
    ∑ h ∈ range (2 ^ b), eqv b (drop a p) h * ∑ l ∈ range (2 ^ a), eqv a p l * F (2 ^ a * h + l) := by
  rw [sum_eqv_add]
  exact sum_congr rfl fun h _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by unfold drop; ring
theorem div_mod {a l : ℕ} (hl : l < 2 ^ a) (h : ℕ) : (2 ^ a * h + l) / 2 ^ a = h ∧ (2 ^ a * h + l) % 2 ^ a = l :=
  ⟨by rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]⟩

theorem top_nibbles (w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) (y p : ℕ) : top (w + 4) (nibbles data H) y p =
    ∏ j ∈ range (2 ^ w), ∏ l ∈ range 64, if data (2 ^ w * p + j) y l then H (64 * (2 ^ w * p + j) + l) else 1 := by
  rw [top_eq, add_comm w 4, prod_pow_add]
  refine prod_congr rfl fun j _ => ?_
  rw [show (64 : ℕ) = 2 ^ (2 + 4) from rfl, prod_pow_add]
  refine prod_congr rfl fun u hu => ?_
  have hu' : u < 16 := mem_range.1 hu
  rw [nibbles, nibble, pow_add, mul_assoc, show (2 ^ 4 * (2 ^ w * p) + (2 ^ 4 * j + u)) / 16 = 2 ^ w * p + j by omega,
    show (2 ^ 4 * (2 ^ w * p) + (2 ^ 4 * j + u)) % 16 = u by omega]
  exact prod_congr rfl fun b _ => by rw [add_assoc (64 * _)]; rfl

namespace Rows
variable (o : Rows) (z c : ℕ → ℕ → W) (η : ℕ → E)
theorem raise_zero (f : ℕ → ℕ) : raise η 0 14 f = ∏ t ∈ range 14, η t ^ f t := by simp only [raise, zero_add]
theorem raise_sum {α : Type} (s : Finset α) (f : α → ℕ → ℕ) :
    raise η 0 14 (fun t => ∑ a ∈ s, f a t) = ∏ a ∈ s, raise η 0 14 (f a) := by
  simp only [raise_zero, ← prod_pow_eq_pow_sum]
  exact prod_comm
theorem raise_nil : raise η 0 14 (fun _ => 0) = 1 := by simp [raise]

/-- The bits and leaves of the whole tree, and its nodes. -/
def data (j y b : ℕ) : Bool := o.bit z c (j / 2 ^ (o.hx + 8)) (j / 256 % 2 ^ o.hx) (j % 256) y b
@[inherit_doc data]
def nodes (sd y xh : ℕ) : E := raise η 0 14 (o.node z c sd xh y)

theorem top_nodes (y p : ℕ) : top 12 (nibbles (o.data z c) fun l => raise η 0 14 (o.leaf l)) y p =
    o.nodes z c η (p / 2 ^ o.hx) y (p % 2 ^ o.hx) := by
  rw [top_nibbles 8, nodes]
  unfold node
  rw [raise_sum]
  refine prod_congr rfl fun loc hl => ?_
  rw [raise_sum]
  refine prod_congr rfl fun b hb => ?_
  have h1 : loc < 256 := mem_range.1 hl
  have h2 := mem_range.1 hb
  rw [data, leaf, add_comm o.hx 8, add_comm o.hx 14, pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    show (2 ^ 8 * p + loc) / 2 ^ 8 = p by omega, show (2 ^ 8 * p + loc) / 256 = p by omega,
    show (2 ^ 8 * p + loc) % 256 = loc by omega, show (64 * (2 ^ 8 * p + loc) + b) / 2 ^ 14 = p by omega,
    show (64 * (2 ^ 8 * p + loc) + b) / 64 % 256 = loc by omega, show (64 * (2 ^ 8 * p + loc) + b) % 64 = b by omega]
  split_ifs
  · rfl
  · exact (raise_nil η).symm

theorem ext_sides (q sg : ℕ → E) :
    ext2 o.r (o.hx + 2) (top 12 (nibbles (o.data z c) fun l => raise η 0 14 (o.leaf l))) (Flat.cat (o.r + o.hx) q sg) =
      ∑ sd : Fin 4, eqv 2 sg sd * ![ext2 o.r o.hx (o.nodes z c η 0) q, ext2 o.r o.hx (o.nodes z c η 1) q,
        ext2 o.r o.hx (o.nodes z c η 2) q, 1] sd := by
  have one : ext2 o.r o.hx (o.nodes z c η 3) q = 1 := by
    rw [ext2_eq, ← sum_eqv_one (o.r + o.hx) q]
    exact sum_congr rfl fun x _ => by simp [nodes, node, bit, raise]
  have : ∀ sd, ∑ l ∈ range (2 ^ (o.r + o.hx)), eqv (o.r + o.hx) q l * eqv 2 sg sd *
      o.nodes z c η ((2 ^ (o.r + o.hx) * sd + l) / 2 ^ o.r / 2 ^ o.hx) ((2 ^ (o.r + o.hx) * sd + l) % 2 ^ o.r)
        ((2 ^ (o.r + o.hx) * sd + l) / 2 ^ o.r % 2 ^ o.hx) = eqv 2 sg sd * ext2 o.r o.hx (o.nodes z c η sd) q := fun sd => by
    rw [ext2_eq, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have lt : l / 2 ^ o.r < 2 ^ o.hx := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact mem_range.1 hl)
    rw [pow_add, mul_assoc (2 ^ o.r), Nat.mul_add_div (by positivity), Nat.mul_add_mod, (div_mod lt sd).1, (div_mod lt sd).2]
    ring
  rw [ext2_eq, ← add_assoc, split_sum]
  simp only [top_nodes, this]
  simp [sum_range_succ, Fin.sum_univ_four, one]

theorem top_root (y : ℕ) : top o.hx (o.nodes z c η 1) y 0 =
    raise η 0 14 fun t => ∑ xh ∈ range (2 ^ o.hx), o.node z c 1 xh y t := by
  rw [top_eq, raise_sum]
  exact prod_congr rfl fun _ _ => by rw [mul_zero, zero_add, nodes]

/-! ## The claim on the bits, by sides -/

theorem regroup (jr : ℕ) (row word : ℕ → E) (G : ℕ → ℕ → E) :
    ∑ j ∈ range (2 ^ (jr + 2)), eqv (jr + 2) (Flat.cat jr (drop 4 row) word) j *
      ∑ i ∈ range (2 ^ (4 + 6)), eqv (4 + 6) (Flat.cat 4 row (drop 2 word)) i * G j i =
    ∑ y ∈ range (2 ^ (4 + jr)), eqv (4 + jr) row y * ∑ j ∈ range (2 ^ (2 + 6)), eqv (2 + 6) word j *
      G (y / 16 + 2 ^ jr * (j % 4)) (16 * (j / 4) + y % 16) := Bottom.regroup jr 2 row word G

/-- The weighted bits of a word. -/
def weigh (bit : ℕ → E) (x : W) : E := ∑ l ∈ range 64, eqv 6 bit l * if x.getLsbD l then 1 else 0

theorem bits_split (h : o.Ok) (row word bit : ℕ → E) : let ry := Flat.cat o.hx (drop 8 word) row
    ∑ i ∈ range (2 ^ o.r), ∑ j ∈ range (2 ^ (o.hx + 10)), ∑ l ∈ range 64,
      eqv o.r row i * eqv (o.hx + 10) word j * eqv 6 bit l * (if o.data z c j i l then 1 else 0) =
    eqv 2 (drop (o.hx + 8) word) 0 * (∑ j ∈ range (2 ^ (o.r + o.hx - 2)), ∑ i ∈ range 1024, ∑ b ∈ range 64,
      eqv (o.r + o.hx - 2) (Flat.cat (o.r + o.hx - 4) (drop 4 ry) word) j * (eqv 10 (Flat.cat 4 ry (drop 2 word)) i *
        eqv 6 bit b) * (if (z j (7168 + i)).getLsbD b then 1 else 0)) +
    eqv 2 (drop (o.hx + 8) word) 1 * (1 + word 7) * (∑ i ∈ range (2 ^ (o.r + o.hx + 4)), ∑ j ∈ range 8, ∑ b ∈ range 64,
      eqv (o.r + o.hx + 4) (Flat.cat 4 word ry) i * eqv 3 (drop 4 word) j * eqv 6 bit b * (if (c i j).getLsbD b then 1 else 0)) +
    eqv 2 (drop (o.hx + 8) word) 2 * eqv 4 (drop 4 word) 0 * (∑ i ∈ range (2 ^ (o.r + o.hx + 4)), ∑ j ∈ range 8,
      ∑ b ∈ range 64, eqv (o.r + o.hx + 4) (Flat.cat 4 word ry) i * eqv 3 (fun _ => 1) j * eqv 6 bit b *
        (if (c i j).getLsbD b then 1 else 0)) := by
  intro ry
  obtain ⟨h3, h4, -⟩ := h
  let g (sd y₀ loc : ℕ) : E := if sd = 0 then weigh bit (z (y₀ / 16 + 2 ^ (o.r + o.hx - 4) * (loc % 4)) (7168 + 16 * (loc / 4) + y₀ % 16))
    else if sd = 1 ∧ loc < 128 then weigh bit (c (loc % 16 + 16 * y₀) (loc / 16))
    else if sd = 2 ∧ loc < 16 then weigh bit (c (loc + 16 * y₀) 7) else 0
  let S (sd : ℕ) : E := ∑ y₀ ∈ range (2 ^ (o.hx + o.r)), eqv (o.hx + o.r) ry y₀ * ∑ loc ∈ range (2 ^ 8), eqv 8 word loc * g sd y₀ loc
  have all : ∑ i ∈ range (2 ^ o.r), ∑ j ∈ range (2 ^ (o.hx + 10)), ∑ l ∈ range 64,
      eqv o.r row i * eqv (o.hx + 10) word j * eqv 6 bit l * (if o.data z c j i l then 1 else 0) =
      ∑ sd ∈ range (2 ^ 2), eqv 2 (drop (o.hx + 8) word) sd * S sd := by
    have e : ∀ i, ∑ j ∈ range (2 ^ (o.hx + 10)), ∑ l ∈ range 64,
        eqv o.r row i * eqv (o.hx + 10) word j * eqv 6 bit l * (if o.data z c j i l then 1 else 0) =
        ∑ sd ∈ range (2 ^ 2), eqv 2 (drop (o.hx + 8) word) sd * ∑ xh ∈ range (2 ^ o.hx), eqv o.hx (drop 8 word) xh *
          eqv o.r row i * ∑ loc ∈ range (2 ^ 8), eqv 8 word loc * g sd (2 ^ o.hx * i + xh) loc := fun i => by
      simp only [mul_assoc, ← mul_sum]
      rw [show o.hx + 10 = 8 + o.hx + 2 by omega, split_drop, mul_sum, add_comm 8 o.hx]
      refine sum_congr rfl fun sd _ => ?_
      rw [mul_left_comm, add_comm o.hx 8, split_drop, mul_sum]
      refine congrArg _ (sum_congr rfl fun xh hx => ?_)
      rw [mul_left_comm]
      refine congrArg _ (congrArg _ (sum_congr rfl fun loc hl => congrArg _ ?_))
      have h1 : loc < 256 := mem_range.1 hl
      have h2 := div_mod (mem_range.1 hx) sd
      have e0 : 2 ^ (8 + o.hx) * sd + (2 ^ 8 * xh + loc) = 2 ^ 8 * (2 ^ o.hx * sd + xh) + loc := by ring
      have e1 : (2 ^ 8 * (2 ^ o.hx * sd + xh) + loc) / 256 = 2 ^ o.hx * sd + xh := by omega
      have e2 : (2 ^ 8 * (2 ^ o.hx * sd + xh) + loc) / 2 ^ (o.hx + 8) = sd := by
        rw [add_comm o.hx 8, pow_add, ← Nat.div_div_eq_div_mul]; exact (congrArg (· / 2 ^ o.hx) e1).trans h2.1
      have e3 : (2 ^ 8 * (2 ^ o.hx * sd + xh) + loc) % 256 = loc := by omega
      simp only [data, e0, e1, e2, e3, h2.2, g, weigh, Rows.bit, add_comm xh]
      split_ifs <;> first | rfl | contradiction | simp
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun sd _ => ?_
    rw [← mul_sum]
    exact congrArg _ (split_sum o.hx o.r (drop 8 word) row fun y₀ => ∑ loc ∈ range (2 ^ 8), eqv 8 word loc * g sd y₀ loc).symm
  have entries : ∀ (wd : ℕ → E), ∑ i ∈ range (2 ^ (o.r + o.hx + 4)), ∑ j ∈ range 8, ∑ b ∈ range 64,
      eqv (o.r + o.hx + 4) (Flat.cat 4 word ry) i * eqv 3 wd j * eqv 6 bit b * (if (c i j).getLsbD b then 1 else 0) =
      ∑ y₀ ∈ range (2 ^ (o.hx + o.r)), eqv (o.hx + o.r) ry y₀ * ∑ i ∈ range (2 ^ 4), eqv 4 word i *
        ∑ j ∈ range (2 ^ 3), eqv 3 wd j * weigh bit (c (2 ^ 4 * y₀ + i) j) := fun wd => by
    simp only [mul_assoc, ← mul_sum]
    rw [show o.r + o.hx + 4 = 4 + (o.hx + o.r) by omega, split_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm, mul_assoc]; rfl
  have s0 := regroup (o.r + o.hx - 4) ry word fun j i => weigh bit (z j (7168 + i))
  rw [show o.r + o.hx - 4 + 2 = o.r + o.hx - 2 by omega, show 4 + (o.r + o.hx - 4) = o.hx + o.r by omega] at s0
  have s1 : S 1 = (1 + word 7) * ∑ y₀ ∈ range (2 ^ (o.hx + o.r)), eqv (o.hx + o.r) ry y₀ * ∑ i ∈ range (2 ^ 4), eqv 4 word i *
      ∑ j ∈ range (2 ^ 3), eqv 3 (drop 4 word) j * weigh bit (c (2 ^ 4 * y₀ + i) j) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, split_drop 7 1, pow_one, sum_range_succ, sum_range_one, split_drop 4 3,
      sum_eq_zero (s := range (2 ^ 7)) fun l _ => by simp only [g]; rw [if_neg one_ne_zero, if_neg (by omega), if_neg (by omega), mul_zero],
      mul_zero (eqv 1 (drop 7 word) 1), add_zero]
    refine congrArg _ (congrArg₂ _ (by simp [eqv, drop]) ?_)
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have h1 : i < 16 := mem_range.1 hi
    have h2 : j < 8 := mem_range.1 hj
    simp only [g]
    rw [if_neg one_ne_zero, if_pos ⟨trivial, by omega⟩, show (2 ^ 7 * 0 + (2 ^ 4 * j + i)) % 16 + 16 * y = 2 ^ 4 * y + i by omega,
      show (2 ^ 7 * 0 + (2 ^ 4 * j + i)) / 16 = j by omega, mul_left_comm]
  have s2 : S 2 = eqv 4 (drop 4 word) 0 * ∑ y₀ ∈ range (2 ^ (o.hx + o.r)), eqv (o.hx + o.r) ry y₀ * ∑ i ∈ range (2 ^ 4),
      eqv 4 word i * ∑ j ∈ range (2 ^ 3), eqv 3 (fun _ => 1) j * weigh bit (c (2 ^ 4 * y₀ + i) j) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, split_drop 4 4, sum_eq_single 0 (fun h _ h0 => by
      rw [sum_eq_zero fun l _ => by simp only [g]; rw [if_neg two_ne_zero, if_neg (by omega), if_neg (by omega), mul_zero],
        mul_zero]) (by simp)]
    refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => congrArg _ ?_))
    have h1 : i < 16 := mem_range.1 hi
    rw [sum_eqv_of_bits (x := 7) (by norm_num) fun k hk => by interval_cases k <;> simp [bitsOf] <;> decide]
    simp only [g]
    rw [if_neg two_ne_zero, if_neg (by omega), if_pos ⟨trivial, by omega⟩, show 2 ^ 4 * 0 + i + 16 * y = 2 ^ 4 * y + i by omega]
  have s0' : S 0 = ∑ j ∈ range (2 ^ (o.r + o.hx - 2)), ∑ i ∈ range 1024, ∑ b ∈ range 64,
      eqv (o.r + o.hx - 2) (Flat.cat (o.r + o.hx - 4) (drop 4 ry) word) j * (eqv 10 (Flat.cat 4 ry (drop 2 word)) i *
        eqv 6 bit b) * (if (z j (7168 + i)).getLsbD b then 1 else 0) := by
    refine Eq.trans ?_ (s0.symm.trans (sum_congr rfl fun j _ => ?_))
    · simp only [S, g, if_true, add_assoc]
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [weigh, mul_sum, mul_sum]
      exact sum_congr rfl fun b _ => by ring
  have s3 : S 3 = 0 := sum_eq_zero fun y _ => by
    rw [sum_eq_zero fun l _ => by simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero], mul_zero]
  rw [all, entries, entries, ← s0', mul_assoc, mul_assoc, ← s1, ← s2, show (2 : ℕ) ^ 2 = 4 from rfl, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_one, s3, mul_zero, add_zero]
end Rows

end Aggregate.Registered
