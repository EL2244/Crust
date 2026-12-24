import GyreHelped.Engine.Witness.Relay.RateDefs
import GyreHelped.Engine.Witness.Relay.Chance
import GyreHelped.Engine.Proof.Circuit.Live
import Common.LowBits.Proof.KeysRing
/-! # A lane is seldom void

On a uniform tape, a lane of a group is live unless one of its 98,416 fresh values is zero, which has chance at most `98416/q`, or
its candidates run short. A candidate fails the range test only if its ten high bits are all one, which has chance at most
`2^-10`, and candidates read places of their own. So an exponential moment bounds the chance that 13 of the 1,292 candidates for
`ξ` fail, or 15 of the 1,550 for `R`, by `1/1000` each, and a lane is live with chance at least `98/100` (`lane_live`). Batch 1 of key
generation is not void unless one of its 5,904 draws is zero (`key_live`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Circuit (root)
open scoped BigOperators

namespace Live

/-- A map that shifts onto every value sends the uniform draw to the uniform draw. -/
theorem expect_onto {G G' : Type} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G'] (φ : G → G')
    (h : ∀ y, ∃ s, ∀ x, φ (x + s) = φ x + y) (F : G' → ℝ) : 𝔼 x, F (φ x) = 𝔼 y, F y := by
  choose s hs using h
  have add {K : Type} [AddCommGroup K] [Fintype K] (f : K → ℝ) (b : K) : 𝔼 x, f (x + b) = 𝔼 x, f x :=
    Finset.expect_equiv (Equiv.addRight b) (by simp) fun _ _ => rfl
  calc 𝔼 x, F (φ x) = 𝔼 y : G', 𝔼 x, F (φ (x + s y)) :=
        (Finset.expect_const univ_nonempty _).symm.trans
          (Finset.expect_congr rfl fun y _ => (add (fun x => F (φ x)) (s y)).symm)
    _ = 𝔼 x : G, 𝔼 y, F y := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [← add F (φ x)]
        exact Finset.expect_congr rfl fun y _ => by rw [hs, add_comm]
    _ = _ := Finset.expect_const univ_nonempty _

/-- The values of one lane at distinct places are uniform and independent. -/
theorem expect_places {n κ : ℕ} {C B : Type} [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B] (ι : C → B → Fin n)
    (hι : ∀ c b c' b', ι c b = ι c' b' → c = c' ∧ b = b') (l : Fin κ) (F : (C → B → Fq) → ℝ) :
    𝔼 τ : Fin n → Fin κ → Fq, F (fun c b => τ (ι c b) l) = 𝔼 x, F x := by
  refine expect_onto (fun (τ : Fin n → Fin κ → Fq) c b => τ (ι c b) l) (fun y => ?_) F
  refine ⟨fun i _ => if h : ∃ cb : C × B, ι cb.1 cb.2 = i then y h.choose.1 h.choose.2 else 0, fun x => ?_⟩
  funext c b
  have h : ∃ cb : C × B, ι cb.1 cb.2 = ι c b := ⟨(c, b), rfl⟩
  obtain ⟨e1, e2⟩ := hι _ _ _ _ h.choose_spec
  simp only [Pi.add_apply, dif_pos h, e1, e2]

theorem expect_zero : 𝔼 a : Fq, (if a = 0 then 1 else 0 : ℝ) = 1 / q := by
  rw [expect_eq_sum_div_card, sum_ite_eq', if_pos (mem_univ _), card_univ, ZMod.card]

/-- A nonzero value whose bit is one. -/
def One (a : Fq) : Prop := a ≠ 0 ∧ a = root (a * a)

theorem root_val (a : Fq) : (root (a * a)).val ≤ q / 2 := by
  have h : ∃ s : Fq, s.val ≤ q / 2 ∧ s * s = a * a := by
    by_cases ha : a.val ≤ q / 2
    · exact ⟨a, ha, rfl⟩
    · refine ⟨-a, ?_, by ring⟩
      have h0 : a ≠ 0 := fun e => ha (by simp [e])
      have := ZMod.val_lt a
      rw [ZMod.neg_val, if_neg h0]
      unfold q at *
      omega
  exact (epsilon_spec h).1

theorem one_half : 𝔼 a : Fq, (if One a then 1 else 0 : ℝ) ≤ 1 / 2 := by
  have c : #{a : Fq | One a} ≤ 4190208 := by
    have e : #(Ico 1 4190209) = 4190208 := Nat.card_Ico _ _
    rw [← e]
    refine card_le_card_of_injOn ZMod.val (fun a ha => ?_) fun a _ b _ h => ZMod.val_injective q h
    obtain ⟨h0, h1⟩ := (mem_filter.1 (mem_coe.1 ha)).2
    have h2 := root_val a
    rw [← h1] at h2
    have h3 : a.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero a).1 e)
    unfold q at h2
    exact mem_coe.2 (mem_Ico.2 ⟨by omega, by omega⟩)
  have c' : (#{a : Fq | One a} : ℝ) ≤ 4190208 := by exact_mod_cast c
  rw [expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card]
  generalize (#{a : Fq | One a} : ℝ) = N at c'
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q], div_le_iff₀ (by norm_num)]
  linarith

/-- The exponential moment of the count of blocks of ten values whose bits are all one. -/
theorem moment (m : ℕ) :
    𝔼 x : Fin m → Fin 10 → Fq, (2 : ℝ) ^ #{c | ∀ b, One (x c b)} ≤ (1025 / 1024) ^ m := by
  have e (x : Fin m → Fin 10 → Fq) : (2 : ℝ) ^ #{c | ∀ b, One (x c b)} =
      ∏ c, (1 + ∏ b, if One (x c b) then (1 : ℝ) else 0) := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun c _ => ?_
    rw [prod_boole]
    simp only [mem_univ, forall_const]
    split_ifs <;> norm_num
  simp only [e]
  rw [LowBits.expect_prod_pi fun (_ : Fin m) (y : Fin 10 → Fq) => 1 + ∏ b, if One (y b) then (1 : ℝ) else 0]
  have one : 𝔼 y : Fin 10 → Fq, (1 + ∏ b, if One (y b) then (1 : ℝ) else 0) ≤ 1025 / 1024 := by
    rw [expect_add_distrib, expect_const univ_nonempty,
      LowBits.expect_prod_pi fun (_ : Fin 10) (a : Fq) => if One a then (1 : ℝ) else 0, prod_const, card_univ, Fintype.card_fin]
    have h := pow_le_pow_left₀ (expect_nonneg fun a _ => by split_ifs <;> norm_num) one_half 10
    linarith [show (1 / 2 : ℝ) ^ 10 = 1 / 1024 by norm_num]
  have zero : 0 ≤ 𝔼 y : Fin 10 → Fq, (1 + ∏ b, if One (y b) then (1 : ℝ) else 0) :=
    expect_nonneg fun y _ => add_nonneg zero_le_one (prod_nonneg fun b _ => by split_ifs <;> norm_num)
  rw [prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ zero one m

/-- The same at distinct places of one lane. -/
theorem moment_at {n κ m : ℕ} (ι : Fin m → Fin 10 → Fin n) (hι : ∀ c b c' b', ι c b = ι c' b' → c = c' ∧ b = b') (l : Fin κ) :
    𝔼 τ : Fin n → Fin κ → Fq, (2 : ℝ) ^ #{c | ∀ b, One (τ (ι c b) l)} ≤ (1025 / 1024) ^ m :=
  (expect_places ι hι l fun x => (2 : ℝ) ^ #{c | ∀ b, One (x c b)}).trans_le (moment m)

/-- A candidate that fails has its ten high bits set. -/
theorem high_of_fail {v : Fin 23 → Bool} (h : ¬ Ahead.value v < q) (b : Fin 10) : v ⟨13 + b.val, by omega⟩ = true := by
  have hc := (Ahead.RangeTest.counts v).2.2
  have h10 : Ahead.RangeTest.highOnes v = 10 := by
    by_contra hn
    exact h (hc.2 fun c => hn c.1)
  have e : (univ.filter fun i : Fin 23 => 13 ≤ i.val ∧ v i = true) = univ.filter fun i : Fin 23 => 13 ≤ i.val :=
    eq_of_subset_of_card_le (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩)
      ((show #(univ.filter fun i : Fin 23 => 13 ≤ i.val) = 10 by decide).trans h10.symm).le
  have : (⟨13 + b.val, by omega⟩ : Fin 23) ∈ univ.filter fun i : Fin 23 => 13 ≤ i.val := mem_filter.2 ⟨mem_univ _, by simp⟩
  rw [← e] at this
  exact (mem_filter.1 this).2.2

/-- Enough candidates pass if few fail. -/
theorem pick_some {c n : ℕ} (pass : Fin c → Bool) (h : #{i | pass i = false} + n ≤ c) : ∃ f, Circuit.pickFirst c n pass = some f := by
  have e : ((List.finRange c).filter pass).length = #{i | pass i = true} := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange c).filter _)]
    congr 1
    ext i
    simp
  have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin c))) (fun i => pass i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at s
  exact ⟨_, dif_pos (by omega)⟩

attribute [local irreducible] Circuit.size Circuit.freshList Circuit.keptList

/-- The place of a fresh value on the tape of a group. -/
def placeOf (κ : ℕ) (x : Circuit.Fresh) : Fin (Circuit.size κ) := ⟨Circuit.freshList.idxOf x, Circuit.fresh_lt_size κ x⟩
theorem placeOf_inj {κ : ℕ} {x y : Circuit.Fresh} (h : placeOf κ x = placeOf κ y) : x = y := by
  have e : Circuit.freshList.idxOf x = Circuit.freshList.idxOf y := congrArg Fin.val h
  rw [← Circuit.getD_idxOf (Circuit.mem_freshList x) x, e, Circuit.getD_idxOf (Circuit.mem_freshList y)]
theorem fresh_le (κ : ℕ) : 98416 ≤ Circuit.size κ := by rw [Circuit.size_eq]; split_ifs <;> norm_num

/-- The places of the ten high bits of each candidate for `ξ`. -/
def highX (κ : ℕ) (c : Fin 1292) (b : Fin 10) : Fin (Circuit.size κ) := placeOf κ (.bit (.xi c ⟨13 + b.val, by omega⟩))
/-- The same for `R`. -/
def highR (κ : ℕ) (c : Fin 1550) (b : Fin 10) : Fin (Circuit.size κ) := placeOf κ (.bit (.r c ⟨13 + b.val, by omega⟩))

attribute [local irreducible] Circuit.prepareBy Circuit.outOf Circuit.clearAns in
/-- A lane with no zero among its fresh values and few candidates with all high bits set is live. -/
theorem live_of {κ : ℕ} (τ : GroupTape κ) (A : Mat) (l : Fin κ) (h0 : ∀ i : Fin 98416, τ (i.castLE (fresh_le κ)) l ≠ 0)
    (hx : #{c | ∀ b, One (τ (highX κ c b) l)} ≤ 12) (hr : #{c | ∀ b, One (τ (highR κ c b) l)} ≤ 14) :
    (τ.out A).void l = false := by
  set σ : ℕ → Fin κ → Fq := fun i => if h : i < Circuit.size κ then τ ⟨i, h⟩ else 0 with hσ
  set z := Circuit.laneOf (Circuit.blkT 1 σ 0) l
  have fr (x : Circuit.Fresh) : Circuit.fresh z x = τ (placeOf κ x) l := by
    have hp := Circuit.fresh_lt_size κ x
    simp only [z, Circuit.fresh, Circuit.laneOf, Circuit.blkT, if_pos hp, hσ, Circuit.place_one, dif_pos hp]
    rfl
  have hz : Circuit.NonZero z := fun x => by
    have hl := Circuit.fresh_lt x
    rw [Circuit.length_freshList] at hl
    rw [fr]
    exact h0 ⟨_, hl⟩
  have one (x : Ahead.BitPlace) (h : Circuit.bb z x = true) : One (τ (placeOf κ (.bit x)) l) := by
    rw [← fr]
    exact ⟨hz _, of_decide_eq_true h⟩
  obtain ⟨f, hf⟩ := pick_some (n := 5 * 256) (Ahead.vxOf Circuit.ρ0 (Circuit.drawOf z)) (by
    refine le_trans (Nat.add_le_add_right ((card_le_card fun c hc => ?_).trans hx) _) (by norm_num)
    have h := (mem_filter.1 hc).2
    rw [Ahead.vxOf, Circuit.bxOf_eq hz] at h
    exact mem_filter.2 ⟨mem_univ _, fun b => one _ (high_of_fail (of_decide_eq_false h) b)⟩)
  obtain ⟨g, hg⟩ := pick_some (n := 6 * 256) (Ahead.vrOf Circuit.ρ0 (Circuit.drawOf z)) (by
    refine le_trans (Nat.add_le_add_right ((card_le_card fun c hc => ?_).trans hr) _) (by norm_num)
    have h := (mem_filter.1 hc).2
    rw [Ahead.vrOf, Circuit.brOf_eq hz] at h
    exact mem_filter.2 ⟨mem_univ _, fun b => one _ (high_of_fail (of_decide_eq_false h) b)⟩)
  have e : τ.out A = Circuit.outOf LinearMap.id Circuit.cs (Circuit.blkT 1 σ 0) (Circuit.clearAns Circuit.cs A (Circuit.blkT 1 σ 0)) := by
    refine (congrArg (fun c : Circ κ _ (Fin 1 → _) => c.run.2 0) (Circuit.groups_blk (B := 1) A σ)).trans ?_
    rw [Circ.all_run]
    exact Circuit.run_prepareBy _ A _
  rw [e]
  exact (Circuit.laneOk_of_draw A (Circuit.blkT 1 σ 0) l hz hf hg).2

/-- A sum of flags that one of `m` uniform values is zero has mean `m/q`. -/
theorem zeros_mean {Ω : Type} [Fintype Ω] {m : ℕ} (f : Fin m → Ω → Fq)
    (h : ∀ i, 𝔼 x, (if f i x = 0 then 1 else 0 : ℝ) = 1 / q) :
    𝔼 x, ∑ i, (if f i x = 0 then 1 else 0 : ℝ) = m / q := by
  rw [expect_sum_comm, sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
theorem zeros_ge {m : ℕ} {f : Fin m → Fq} (h : ¬ ∀ i, f i ≠ 0) : (1 : ℝ) ≤ ∑ i, if f i = 0 then 1 else 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact (if_pos (not_not.1 hi)).ge.trans
    (single_le_sum (f := fun i => if f i = 0 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ i))
theorem zeros_nonneg {m : ℕ} (f : Fin m → Fq) : (0 : ℝ) ≤ ∑ i, if f i = 0 then 1 else 0 :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem flag_ge {P Z : Prop} [Decidable P] {a : ℝ} {x y : ℕ} (h : Z → x ≤ 12 → y ≤ 14 → P) (a0 : 0 ≤ a) (a1 : ¬ Z → 1 ≤ a) :
    1 - a - 2 ^ x / 2 ^ 13 - 2 ^ y / 2 ^ 15 ≤ (if P then 1 else 0 : ℝ) := by
  have px : (0 : ℝ) ≤ 2 ^ x / 2 ^ 13 := by positivity
  have py : (0 : ℝ) ≤ 2 ^ y / 2 ^ 15 := by positivity
  split_ifs with hP
  · linarith
  by_cases hz : Z
  · by_cases hx : x ≤ 12
    · have : (1 : ℝ) ≤ 2 ^ y / 2 ^ 15 :=
        (one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two (by by_contra c; exact hP (h hz hx (by omega))))
      linarith
    · have : (1 : ℝ) ≤ 2 ^ x / 2 ^ 13 := (one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two (by omega))
      linarith
  · linarith [a1 hz]

set_option exponentiation.threshold 2000 in
theorem tails : (1025 / 1024 : ℝ) ^ 1292 / 2 ^ 13 ≤ 1 / 1000 ∧ (1025 / 1024 : ℝ) ^ 1550 / 2 ^ 15 ≤ 1 / 1000 := by
  have a : 1025 ^ 1292 * 1000 ≤ 1024 ^ 1292 * 2 ^ 13 := by decide +kernel
  have b : 1025 ^ 1550 * 1000 ≤ 1024 ^ 1550 * 2 ^ 15 := by decide +kernel
  constructor <;> rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  · exact_mod_cast a
  · exact_mod_cast b
end Live
open _root_.GyreHelped.Engine.Witness.Live

attribute [local irreducible] Circuit.size GroupTape.out in
/-- **A lane is seldom void.** On a uniform tape, under every matrix, each lane of a group is live with chance at least `98/100`. -/
theorem lane_live (κ : ℕ) (A : Mat) (l : Fin κ) : 98 / 100 ≤ laneLive κ A l := by
  have z := zeros_mean (fun (i : Fin 98416) (τ : GroupTape κ) => τ (i.castLE (fresh_le κ)) l) fun i =>
    (expect_onto (fun τ : GroupTape κ => τ (i.castLE (fresh_le κ)) l) (fun y => ⟨fun _ _ => y, fun _ => rfl⟩)
      fun a => if a = 0 then (1 : ℝ) else 0).trans expect_zero
  have x := moment_at (highX κ) (fun c b c' b' h => by
    have := placeOf_inj h
    simp only [Circuit.Fresh.bit.injEq, Ahead.BitPlace.xi.injEq, Fin.mk.injEq] at this
    exact ⟨this.1, Fin.ext (by omega)⟩) l
  have y := moment_at (highR κ) (fun c b c' b' h => by
    have := placeOf_inj h
    simp only [Circuit.Fresh.bit.injEq, Ahead.BitPlace.r.injEq, Fin.mk.injEq] at this
    exact ⟨this.1, Fin.ext (by omega)⟩) l
  have all := expect_le_expect (s := (univ : Finset (GroupTape κ))) fun τ _ =>
    flag_ge (live_of τ A l) (zeros_nonneg fun i => τ (i.castLE (fresh_le κ)) l) zeros_ge
  rw [expect_sub_distrib, expect_sub_distrib, expect_sub_distrib, expect_const univ_nonempty, ← expect_div, ← expect_div, z] at all
  have x' := (div_le_div_of_nonneg_right x (show (0 : ℝ) ≤ 2 ^ 13 by positivity)).trans tails.1
  have y' := (div_le_div_of_nonneg_right y (show (0 : ℝ) ≤ 2 ^ 15 by positivity)).trans tails.2
  have n : ((98416 : ℕ) : ℝ) / q ≤ 12 / 1000 := by norm_num [q]
  refine le_trans ?_ all
  linarith

attribute [local irreducible] Key.circuit in
/-- **Batch 1 of key generation is seldom void**: with chance at most `5904/q` on a uniform tape. -/
theorem key_live : 1 - 5904 / q ≤ keyLive := by
  have hl : 5904 ≤ Key.tapeLen := by norm_num [Key.tapeLen]
  have z := zeros_mean (fun (i : Fin 5904) (τ : Key.Tape) => τ (i.castLE hl)) fun i =>
    (expect_onto (fun τ : Key.Tape => τ (i.castLE hl)) (fun y => ⟨fun _ => y, fun _ => rfl⟩)
      fun a => if a = 0 then (1 : ℝ) else 0).trans expect_zero
  have all := expect_le_expect (s := (univ : Finset Key.Tape)) fun τ _ =>
    show 1 - ∑ i : Fin 5904, (if τ (i.castLE hl) = 0 then 1 else 0 : ℝ) ≤
      if (Key.circuit LinearMap.id (Key.clear τ)).run.2 ≠ none then 1 else 0 by
    by_cases h : ∀ i : Fin 5904, τ (i.castLE hl) ≠ 0
    · rw [if_pos (live_of_ne fun x hx => by
        rw [Key.clear, Gyre.Circuit.nth, dif_pos (hx.trans_le hl)]
        exact h ⟨x, hx⟩)]
      linarith [zeros_nonneg fun i : Fin 5904 => τ (i.castLE hl)]
    · have := zeros_ge h
      split_ifs <;> linarith
  rw [expect_sub_distrib, expect_const univ_nonempty, z] at all
  exact le_trans (by norm_num) all
end GyreHelped.Engine.Witness
