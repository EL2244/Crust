import Gyre.Band.Proof.OpenCoords
import Gyre.Band.Proof.Spread
import Gyre.Band.Proof.LawClear
/-! # The run for attempts that open their band -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (View offset scale_modq_apply)
open scoped BigOperators

theorem card_between (a b : ℤ) : (#{x : Fq | a ≤ x.val ∧ x.val < b} : ℤ) ≤ max (b - a) 0 := by
  have h := card_le_card_of_injOn (s := {x : Fq | a ≤ x.val ∧ x.val < b}) (t := Ico a b) (fun x => (x.val : ℤ))
    (fun x hx => mem_coe.2 (mem_Ico.2 (mem_filter.1 (mem_coe.1 hx)).2))
    fun x _ y _ h => ZMod.val_injective q (Int.ofNat_injective h)
  rw [Int.card_Ico] at h
  omega
/-- Values in one of three intervals. -/
theorem share_three {p : Fq → Prop} [DecidablePred p] {a b c w n : ℤ} (ha : 0 ≤ a) (hb : b ≤ q) (hw : 0 ≤ w)
    (hn : a + (q - b) + w ≤ n) (h : ∀ x, p x → (x.val : ℤ) < a ∨ b ≤ x.val ∨ c ≤ x.val ∧ x.val < c + w) :
    (#{x | p x} : ℝ) / q ≤ n / q := by
  have h1 := card_between 0 a
  have h2 := card_between b q
  have h3 := card_between c (c + w)
  have h4 : #{x | p x} ≤ #{x : Fq | (0 : ℤ) ≤ x.val ∧ x.val < a} + #{x : Fq | b ≤ x.val ∧ (x.val : ℤ) < q} +
      #{x : Fq | c ≤ x.val ∧ x.val < c + w} := by
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := ZMod.val_lt x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases h x (mem_filter.1 hx).2 with h | h | h
    exacts [.inl (.inl ⟨by omega, h⟩), .inl (.inr ⟨h, by omega⟩), .inr h]
  have : (#{x | p x} : ℤ) ≤ n := by omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg _)

def InZ (x : Fq) : Prop := ¬ (Inside (x.val - 8 * 32767) ∧ Inside x.val)
def InR (d : Fq) (w : ZMod 16) (e : ℤ) (x : Fq) : Prop :=
  ¬ ∃ b, verdict d w e (x.val - 16 * 8191) = some b ∧ verdict d w e x.val = some b
theorem shareZ : (#{x | InZ x} : ℝ) / q ≤ chiZ := by
  refine (share_three (a := 263704) (b := q - 1568) (c := 0) (w := 0) (n := 8 * 32767 + 3136) (by norm_num) (by omega) le_rfl
    (by omega) fun x hx => ?_).trans_eq (by unfold chiZ; norm_num)
  unfold InZ Inside at hx
  omega
theorem shareR (d : Fq) (w : ZMod 16) (e : ℤ) : (#{x | InR d w e x} : ℝ) / q ≤ chiR := by
  have o1 := offset_le d; have o2 := lt_offset d; have hw := ZMod.val_lt w
  refine (share_three (a := max (offset d + 3136) (3024 - w.val) + 131056) (b := min (offset d + q - 3136) (8377152 - w.val))
    (c := 16 * ((if 0 ≤ e then 261889 else if w = 0 then -261888 else -261887) - e + 261880) - w.val) (w := 131056)
    (n := 32 * 8191 + 6416) (by omega) (by omega) (by norm_num) (by simp only [q, Nat.cast_ofNat]; omega)
    fun x hx => ?_).trans_eq (by unfold chiR; norm_num)
  by_contra hn
  refine hx ⟨decide (Hints w (lowPart w x.val + e)), ?_, ?_⟩ <;> rw [verdict_some, abs_lt, decide_eq_true_iff] <;>
    unfold Hints lowPart <;> simp only [q, Nat.cast_ofNat] at * <;> split_ifs at * <;>
    first | exact ⟨by omega, trivial⟩ | exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩

variable (s : Pair) (c : Vec 6 (ZMod 16) → Fin 256 → ℤ) (d : Vec 6 Fq) (e : Vec 6 (ZMod 16) → Vec 6 ℤ)
  (h1 : ∀ w i, |scale (c w) s.1 i| ≤ 196) (h2 : ∀ w k, |scale (c w) s.2 k| ≤ 196)
include h1 in
theorem yAt_sub (v : View) {i} (h : i ∉ bandZ v) : ∃ y, ∀ a, yAt s c v i a = y + -(a.val : Fq) := by
  have h : Inside ((v.2.1 i).val - 8 * 32767) ∧ Inside (v.2.1 i).val := by_contra fun n => h (mem_filter.2 ⟨mem_univ _, n⟩)
  have hb := abs_le.1 (h1 v.1 i)
  refine ⟨nonceOf (v.2.1 i - 8 * (scale (c v.1) s.1 i : ℤ)), fun a => ?_⟩
  have ha := a.isLt
  have hv : ((v.2.1 i - 8 * (scale (c v.1) s.1 i : ℤ)).val : ℤ) = (v.2.1 i).val - 8 * scale (c v.1) s.1 i := by
    unfold Inside at h
    refine Common.val_of_int ?_ (by omega) (by simp only [q, Nat.cast_ofNat] at h; omega)
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← sub_eq_add_neg, ← nonceOf_sub _ _ (by unfold Inside at h; omega), yAt, Pi.smul_apply, scale_modq_apply]
  congr 1; rw [nsmul_eq_mul]; push_cast; ring
include h2 in
theorem wAt_sub (v : View) {k} (h : k ∉ bandR d (e v.1) v) : ∃ w, ∀ a, wAt s c d v k a = w - (a.val : Fq) := by
  obtain ⟨b, l, u⟩ : ∃ b, verdict (d k) (v.1 k) (e v.1 k) ((v.2.2 k).val - 16 * 8191) = some b ∧
    verdict (d k) (v.1 k) (e v.1 k) (v.2.2 k).val = some b := by_contra fun n => h (mem_filter.2 ⟨mem_univ _, n⟩)
  have l := (verdict_some.1 l).1.1
  have u := (verdict_some.1 u).1.2.1
  have hb := abs_le.1 (h2 v.1 k)
  refine ⟨commitOf (d k) (v.1 k) (v.2.2 k + 16 * (scale (c v.1) s.2 k : ℤ)), fun a => ?_⟩
  have ha := a.isLt
  have hv : Online.lift (d k) (v.2.2 k + 16 * (scale (c v.1) s.2 k : ℤ)) = (v.2.2 k).val + 16 * scale (c v.1) s.2 k := by
    rw [← lift_of (d k) (n := (v.2.2 k).val + 16 * scale (c v.1) s.2 k) (by omega) (by omega)]
    congr 1; push_cast; rw [ZMod.natCast_zmod_val]
  rw [← commitOf_sub _ _ _ _ (by omega), wAt, Pi.smul_apply, scale_modq_apply]
  congr 1; rw [nsmul_eq_mul]; push_cast; ring

/-- The view is shown, and the patterns are the two bands. -/
def openRun : Run Unit View where
  y _ := yAt s c
  w _ := wAt s c d
  I _ := bandZ
  J _ v := bandR d (e v.1) v
  η _ _ a := -(a.val : Fq)
  hy _ v _ h := yAt_sub s c h1 v h
  hw _ v _ h := wAt_sub s c d e h2 v h
  flat _ := flat_at s c d

theorem prod_outside {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (a : ι → ℝ) :
    ∏ i ∈ ({i | p i} : Finset ι)ᶜ, a i = ∏ i, if p i then 1 else a i := by
  rw [prod_ite, prod_const_one, one_mul, compl_filter]
theorem expect_three {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → γ → ℝ) (g : β → ℝ) :
    (𝔼 v : α × β × γ, f v.1 v.2.2 * g v.2.1) = 𝔼 a, (𝔼 z, f a z) * 𝔼 y, g y := by
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun a _ => ?_
  rw [← univ_product_univ, expect_product, expect_comm, expect_mul_expect]
theorem mean_ite {p : Fq → Prop} [DecidablePred p] {b χ : ℝ} (hb : b ≤ 1) (h : (#{x | p x} : ℝ) / q ≤ χ) :
    (𝔼 x, if p x then 1 else b) ≤ (1 - χ) * b + χ :=
  expect_mix hb (fun x => by split_ifs; exacts [le_rfl, hb]) (fun x n => by rw [if_neg n]) h

theorem open_mixes : (openRun s c d e h1 h2).Mixes := by
  intro f x
  have d1 (z) : dir 8192 z ≤ 1 := dir_le_one (by norm_num [q]) z
  have d2 (z) : dir 32768 z ≤ 1 := dir_le_one (by norm_num [q]) z
  have n (p : Fq → Prop) [DecidablePred p] (W z) : 0 ≤ 𝔼 y, if p y then 1 else dir W z :=
    expect_nonneg fun y _ => by split_ifs; exacts [zero_le_one, dir_nonneg _ _]
  have one (v : View) : (∏ k ∈ (bandR d (e v.1) v)ᶜ, dir 8192 (f k)) * ∏ i ∈ (bandZ v)ᶜ, spread (fun a => -(a.val : Fq)) (x i) =
      (∏ k, if InR (d k) (v.1 k) (e v.1 k) (v.2.2 k) then 1 else dir 8192 (f k)) *
        ∏ i, if InZ (v.2.1 i) then 1 else dir 32768 (x i) := by
    simp only [spread_shift (c := 0) fun a => (zero_sub _).symm]
    exact congrArg₂ (· * ·) ((prod_outside _ _).trans (prod_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
      ((prod_outside _ _).trans (prod_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl))
  refine (Fintype.expect_const _).trans_le ((expect_congr rfl fun v _ => one v).trans_le ?_)
  have split := expect_three (α := Vec 6 (ZMod 16)) (β := Vec 5 Fq) (γ := Vec 6 Fq)
    (fun w z => ∏ k, if InR (d k) (w k) (e w k) (z k) then 1 else dir 8192 (f k))
    fun y => ∏ i, if InZ (y i) then 1 else dir 32768 (x i)
  refine split.trans_le (expect_le univ_nonempty fun w _ => ?_)
  rw [expect_pi fun k z => if InR (d k) (w k) (e w k) z then 1 else dir 8192 (f k),
    expect_pi fun i y => if InZ y then 1 else dir 32768 (x i)]
  have a := prod_le_prod₀ (s := univ) (fun k _ => n (InR (d k) (w k) (e w k)) 8192 (f k)) fun k _ =>
    mean_ite (d1 (f k)) (shareR (d k) (w k) (e w k))
  exact mul_le_mul a (prod_le_prod₀ (fun i _ => n InZ 32768 (x i)) fun i _ => mean_ite (d2 (x i)) shareZ)
    (prod_nonneg fun i _ => n _ _ _) ((prod_nonneg fun k _ => n _ _ _).trans a)
end Gyre.Band
