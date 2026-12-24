import Refine.MoulinHelped.Proof.Open.Spec
import Refine.MoulinHelped.Proof.Tags.Forms
import Refine.MoulinHelped.Proof.Tags.Products
open Common Moulin MoulinMajority MoulinMajority.Check MoulinHelped
/-! # tags.rs: the values of each field are the halves of the model's values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped
open Refine.Helped.Ext (ExtIs)
variable {G : Setup}

open Moulin.Engine (nth)
abbrev D8 : Usize := 8#usize
abbrev D16 : Usize := 16#usize
/-- Sums for the test of degrees read no hash, so any hash functions serve. -/
local instance : moulin_majority.Ext := @moulin_majority.Ext.mk ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩ (fun _ _ => fail .panic)
  (fun _ => fail .panic) fun _ _ => fail .panic
local instance : Algebra (ZMod (modulus false)) (Extension.Root (7 : Fp) (8#usize : Usize).val) := inferInstanceAs (Algebra Fp _)
local instance : Algebra (ZMod (modulus true)) (Extension.Root (5 : Fq) (16#usize : Usize).val) := inferInstanceAs (Algebra Fq _)
theorem holds_iff {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)} {l : List F} {n : ℕ} {z : Vals} :
    Holds L l n (fun k => half h (z k)) ↔ HoldsIn L h l n z := by
  rw [holdsIn_iff]
  refine ⟨fun t => ⟨t.goods, List.ext_getElem (by simp [t.1]) fun i h1 _ => by simpa using (t.2 i (by simpa [t.1] using h1)).2⟩, fun ⟨g, e⟩ => ?_⟩
  have len : l.length = n := by simpa using congrArg List.length e
  exact ⟨len, fun i hi => ⟨g _ (List.getElem_mem _), by simpa [hi, len ▸ hi] using congrArg (·[i]?) e⟩⟩
/-- The products of key generation. At x = keyWithMasks o they are tagRelations o. -/
def products (x : Vals) (o : OutputShares) : Vals :=
  cat (2952, 1296) (MoulinHelped.byCoef (369, 81) fun b => shareBlock x b * tagKey x - MoulinHelped.tagAt x b) (triples o)
theorem products_eq (o : OutputShares) : products (keyWithMasks o) o = tagRelations o := rfl
variable {t : MoulinHelped.Task G} {n i k : ℕ} {x test s : Vals} {more : Kp × Kq → Vals} {z : List Vals} {o : OutputShares}
theorem entry_one : entryOf n x test s more 1 z = narrow (element test n) := rfl
theorem entry_two : entryOf n x test s more 2 z = cat (8, 16) (narrow (tagKey x - element test 0))
    (cat (8, 16) (narrow (combineBy (wide (z.getD 0 0)) (shareBlock x) - element test 1)) (more (wide (z.getD 0 0)))) := rfl
theorem entry_three : entryOf n x test s more 3 z = narrow (element (z.getD 1 0) 0 * (element (z.getD 1 0) 1 + element test 1) +
    element (z.getD 1 0) 1 * element test 0 + (element test 2 + element s 0) - combineBy (wide (z.getD 0 0)) (MoulinHelped.tagAt x) - element test 4) := rfl
theorem entry_four : entryOf n x test s more 4 z = narrow (wide (z.getD 2 0) * element test 3 + (element test 5 + element s 1)) := rfl
section
variable {m : ℕ} {N : Usize} {a : ZMod m} [Fact m.Prime] [NeZero N.val] {x t s : ℕ → ZMod m} {ρ e d : Extension.Root a N.val}
theorem third_eq : third a n x t s ρ e d =
    e * (d + tAt a t 1) + d * tAt a t 0 + (tAt a t 2 + elt a s 0) - weigh a ρ (n / N.val + 1) (tagAt a n x) - tAt a t 4 := by rw [third, add_assoc (_ + _)]
theorem fourth_eq : fourth a t s e = e * tAt a t 3 + (tAt a t 5 + elt a s N.val) := add_assoc ..
end

theorem holds_p {l : List field.Fp} {n : ℕ} {z : Vals} : Holds fpLaws l n (fun k => (z k).1) ↔ HoldsP l n z := (holds_iff (h := false)).trans holdsIn_p
theorem elt_p (v : Vals) (b : ℕ) : elt (N := D8) (7 : Fp) (fun k => (v k).1) (D8.val * b) = (element v b).1 := rfl
theorem wide_p (v : Vals) : elt (N := D8) (7 : Fp) (fun k => (v k).1) 0 = (wide v).1 := by unfold elt; simp only [Nat.zero_add]; rfl
theorem t_p (v : Vals) (b : ℕ) : tAt (N := D8) (7 : Fp) (fun k => (v k).1) b = (element v b).1 := rfl
theorem elt0_p (v : Vals) : elt (N := D8) (7 : Fp) (fun k => (v k).1) 0 = (element v 0).1 := elt_p v 0
theorem elt1_p (v : Vals) : elt (N := D8) (7 : Fp) (fun k => (v k).1) D8.val = (element v 1).1 := elt_p v 1
theorem tk_p (x : Vals) : tkOf (N := D8) (7 : Fp) 2944 (fun k => (x k).1) = (tagKey x).1 := rfl
theorem tag_p (x : Vals) (b : ℕ) : tagAt (N := D8) (7 : Fp) 2944 (fun k => (x k).1) b = (MoulinHelped.tagAt x b).1 := rfl
section
variable {u v : Kp × Kq} {a b : Extension.Root (7 : Fp) D8.val} (ha : a = u.1) (hb : b = v.1)
include ha hb
theorem add_p : a + b = (u + v).1 := by subst ha hb; rfl
theorem sub_p : a - b = (u - v).1 := by subst ha hb; rfl
theorem mul_p : a * b = (u * v).1 := by subst ha hb; rfl
end
theorem record_p (x : Vals) {b : ℕ} (hb : b < 369) : vAt (N := D8) (7 : Fp) 2944 (fun k => (x k).1) b = (shareBlock x b).1 := by
  unfold vAt shareBlock
  split
  · rfl
  · rw [← elt_p]
    exact elt_congr fun c hc => (if_pos (show 8 * (b - 1) + c < 2944 by have : c < 8 := hc; omega)).symm
theorem weigh_p (ρ : Kp × Kq) {y} {y' : ℕ → Kp × Kq} (e : ∀ b < 369, y b = (y' b).1) :
    weigh (N := D8) (7 : Fp) ρ.1 (2944 / D8.val + 1) y = (combineBy ρ y').1 := sum_congr rfl fun b hb => congrArg (_ * ·) (e b (mem_range.1 hb))
theorem row_p {y} {u : Kp × Kq} (p : ℕ) (e : y p = u.1) {c k : ℕ} (hc : c < 8) (hk : k = 8 * p + c) :
    byElem (N := D8) (7 : Fp) y k = (narrow u c).1 := by
  rw [hk]; refine (byElem_at (N := D8) y p hc).trans ?_
  show _ = nth (Check.coords u.1) c
  rw [nth, dif_pos hc, e]; rfl
theorem coef_p {y} {u : ℕ → Kp × Kq} (e : ∀ b < 369, y b = (u b).1) (m : ℕ × ℕ) (hm : m.1 = 369) {k : ℕ} (hk : k < 8 * 369) :
    byCoef (N := D8) (7 : Fp) (2944 / D8.val + 1) y k = (MoulinHelped.byCoef m u k).1 := by
  have a : k / 369 < 8 := by omega
  simp only [MoulinHelped.byCoef, cut, hm, if_pos hk, nth, dif_pos a]
  rw [← e _ (Nat.mod_lt _ (by decide))]
  exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt a))
theorem fit_p {r} {ρ : Kp × Kq} (hr : KIs r ρ.1) {first last : Slice field.Fp} (h0 : first.val = []) {n : ℕ × ℕ} {z : Vals}
    (hz : HoldsP last.val (n.1 + 8) z) : open.fit_sum field.Fp.Insts.Moulin_coreFieldScalar (extension.Ext.Insts.Moulin_coreFieldElement D8 field.Fp.Insts.Moulin_coreFieldScalar) r first last ⦃ v =>
      HoldsP (show alloc.vec.Vec field.Fp from v).val 8 (fitSum n ρ z) ⦄ := by
  obtain ⟨g, e⟩ := (Ext.laws_iff fpLaws (7 : Fp) Ext.names_p (by decide)).1 hr
  have hz' := holdsIn_p.2 hz
  refine spec_mono (fit_sum_spec (h := false) (L := fpLaws) (Ext.laws fpLaws (7 : Fp) Ext.names_p (by decide)) (by decide) (by decide) r g
    first last (n := n.1) (x := z) (by rw [hz'.length]; simp) (by rw [h0]; exact hz')) fun v hv => ?_
  refine holdsIn_p.1 ((holdsIn_iff (h := false)).2 ⟨hv.1, hv.2.trans ?_⟩)
  rw [Ext.laws_coords, e]
  exact List.ext_getElem (by simp) fun k h1 _ => by
    have hk : k < 8 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, fitSum, narrow, half, nth, dif_pos hk]; rfl
def sum_p (m : ℕ × ℕ) (y : Vals) (ρ : Kp) : Kp :=
  (wide (skip m y)).1 + ∑ k ∈ range m.1, (y k).1 • ρ ^ (k + 1)
theorem fitSum_p (m : ℕ × ℕ) (y : Vals) (r : Kp × Kq) : ∃ u, fitSum m r y = narrow u ∧ sum_p m y r.1 = u.1 := ⟨_, rfl, rfl⟩
/-- The half of a party's entry in list i. -/
theorem points_p (hw : Usize.max = 2 ^ 64 - 1) {sd : tags.Side field.Fp D8} (hx : HoldsP sd.held.val 5912 x) (ht : HoldsP sd.test.val (8 * (n + 1)) test)
    (hs : HoldsP sd.sums.val (2 * 8) s) (hn : 6 ≤ n ∧ n ≤ 63)
    (hd : i = 2 → if t.receivers = ∅ then sd.dealt.val = [] else ∃ m y, HoldsP sd.dealt.val (m.1 + 8) y ∧ ∀ r, more r = fitSum m r y)
    {step : Usize} (e : step.val = i) (hi : 1 ≤ i ∧ i ≤ 4) {o : Slice field.Fp} {no : ℕ} (ho : 2 ≤ i → HoldsP o.val no (z.getD (i - 2) 0) ∧ 8 ≤ no ∧ (i = 3 → 2 * 8 ≤ no))
    (hc : 3 ≤ i → KIs sd.coin (wide (z.getD 0 0)).1) : tags.Side.points field.Fp.Insts.Moulin_coreFieldScalar sd step o ⦃ r =>
      HoldsP (show alloc.vec.Vec field.Fp from r.1).val (8 * countOf t i) (entryOf n x test s more i z) ∧
      ∃ c d, r.2 = { sd with coin := c, dealt := d } ∧ (i < 2 → d = sd.dealt) ∧ (2 ≤ i → KIs c (wide (z.getD 0 0)).1) ⦄ := by
  have S : SideIs fpLaws sd 2944 (fun k => (x k).1) (n + 1) (fun k => (test k).1) fun k => (s k).1 :=
    ⟨holds_p.2 hx, holds_p.2 ht, holds_p.2 hs, by decide, by norm_num, by omega, by omega, by decide⟩
  obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · refine spec_mono (points_one (a := (7 : Fp)) S e o) fun r ⟨a, b⟩ => ⟨holds_p.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun c => by omega⟩
    rw [entry_one]; exact row_p 0 (t_p test n) hk (by omega)
  · obtain ⟨h1, h2, -⟩ := ho le_rfl
    replace hd := hd rfl
    have two {j more'} (hj : j ≤ 1) (hm : j = 1 → ∃ u, more (wide (z.getD 0 0)) = narrow u ∧ more' = u.1) (k) (hk : k < 8 * (2 + j)) :
        byElem (N := D8) (7 : Fp) (second (7 : Fp) 2944 (fun k => (x k).1) (fun k => (test k).1) more' (wide (z.getD 0 0)).1) k =
          (entryOf n x test s more 2 z k).1 := by
      simp only [entry_two, cat]
      split_ifs with c1 c2
      · exact row_p 0 (sub_p (tk_p x) (t_p test 0)) c1 (by omega)
      · exact row_p 1 (sub_p (weigh_p _ fun b => record_p x) (t_p test 1)) c2 (by omega)
      · obtain ⟨u, e1, e2⟩ := hm (by omega)
        rw [e1]; exact row_p 2 e2 (by omega) (by omega)
    by_cases c : t.receivers = ∅
    · rw [if_pos c] at hd
      refine spec_mono (points_two (more := fun _ => 0) Ext.names_p hw copies_p S e (holds_p.2 h1) h2 (.inl ⟨rfl, hd⟩)) fun r ⟨a, c', b, g⟩ => ?_
      rw [wide_p] at a g
      exact ⟨by rw [countOf, if_pos rfl, if_pos c]; exact holds_p.1 (a.congr (two (by omega) (by omega))), c', _, b, fun u => by omega, fun _ => g⟩
    · rw [if_neg c] at hd
      obtain ⟨m, y, hy, hm⟩ := hd
      refine spec_mono (points_two (more := sum_p m y) Ext.names_p hw copies_p S e (holds_p.2 h1) h2 (.inr ⟨rfl, fun d => ?_, fun c ρ hc => ?_⟩))
        fun r ⟨a, c', b, g⟩ => ?_
      · have := (holds_p.2 hy).1; simp [d] at this
      · refine spec_mono (fit_p (ρ := (ρ, 0)) hc (by simp [Std.Array.empty]) (by rwa [deref_val'])) fun v hv => (holds_p.2 hv).congr fun k hk => ?_
        obtain ⟨u, e1, e2⟩ := fitSum_p m y (ρ, 0)
        rw [e1]; exact (row_p 0 e2 hk (by omega)).symm
      · rw [wide_p] at a g
        exact ⟨by rw [countOf, if_pos rfl, if_neg c]; exact holds_p.1 (a.congr (two le_rfl fun _ => hm _ ▸ fitSum_p m y _)), c', _, b, fun u => by omega, fun _ => g⟩
  · obtain ⟨h1, -, h3⟩ := ho (by omega)
    refine spec_mono (points_three Ext.names_p hw S e (holds_p.2 h1) (h3 rfl) (hc le_rfl)) fun r ⟨a, b⟩ =>
      ⟨holds_p.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun _ => hc le_rfl⟩
    rw [entry_three]
    exact row_p 0 (third_eq.trans (sub_p (sub_p (add_p (add_p (mul_p (elt0_p _) (add_p (elt1_p _) (t_p test 1))) (mul_p (elt1_p _) (t_p test 0)))
      (add_p (t_p test 2) (elt0_p s))) (weigh_p _ fun b _ => tag_p x b)) (t_p test 4))) hk (by omega)
  · obtain ⟨h1, h2, -⟩ := ho (by omega)
    refine spec_mono (points_four Ext.names_p S e (holds_p.2 h1) h2) fun r ⟨a, b⟩ =>
      ⟨holds_p.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun _ => hc (by omega)⟩
    rw [entry_four]
    exact row_p 0 (fourth_eq.trans (add_p (mul_p (wide_p _) (t_p test 3)) (add_p (t_p test 5) (elt1_p s)))) hk (by omega)
theorem pair_p (o : OutputShares) (k : ℕ) (hk : k < 2 * 8) : byElem (N := D8) (7 : Fp) (fun j => elt (7 : Fp) (fun k => (o .tagTest k).1) (D8.val * (3 * j)) *
    elt (7 : Fp) (fun k => (o .tagTest k).1) (D8.val * (3 * j + 1)) - elt (7 : Fp) (fun k => (o .tagTest k).1) (D8.val * (3 * j + 2))) k = (triples o k).1 := by
  simp only [triples, cat]
  split_ifs with c
  exacts [row_p 0 (sub_p (mul_p (elt_p _ 0) (elt_p _ 1)) (elt_p _ 2)) c (by omega),
    row_p 1 (sub_p (mul_p (elt_p _ 3) (elt_p _ 4)) (elt_p _ 5)) (by omega) (by omega)]
/-- The two triples on the test's values. -/
theorem triples_p (hw : System.Platform.numBits = 64) {v : Slice field.Fp} (hv : HoldsP v.val (8 * k) (o .tagTest)) (hk : 6 ≤ k) :
    tags.triples 8#usize field.Fp.Insts.Moulin_coreFieldScalar v ⦃ r => HoldsP (show alloc.vec.Vec field.Fp from r).val 16 (triples o) ⦄ :=
  spec_mono (triples_spec (N := D8) Ext.names_p (by decide) (max_64 hw) copies_p (holds_p.2 hv) hk) fun _ h => holds_p.1 (h.congr (pair_p o))
theorem tag_products_p (hw : System.Platform.numBits = 64) {held v : Slice field.Fp} (hx : HoldsP held.val 5912 x) (hv : HoldsP v.val (8 * k) (o .tagTest))
    (hk : 6 ≤ k) : tags.tag_products 8#usize field.Fp.Insts.Moulin_coreFieldScalar held v ⦃ r => HoldsP (show alloc.vec.Vec field.Fp from r).val 2968 (products x o) ⦄ := by
  refine spec_mono (tag_products_spec (N := D8) (n := 2944) Ext.names_p (max_64 hw) (by decide) copies_p (holds_p.2 hx) (by norm_num) (by decide)
    (holds_p.2 hv) hk) fun _ h => holds_p.1 (h.congr fun i hi => ?_)
  have hi : i < 2968 := hi
  show (if i < 2952 then _ else _) = (if i < 2952 then _ else _)
  split_ifs with c
  exacts [coef_p (fun b hb => sub_p (mul_p (record_p x hb) (tk_p x)) (tag_p x b)) _ rfl c, pair_p o _ (show i - 2952 < _ by omega)]

theorem holds_q {l : List field.Fq} {n : ℕ} {z : Vals} : Holds fqLaws l n (fun k => (z k).2) ↔ HoldsQ l n z := (holds_iff (h := true)).trans holdsIn_q
theorem elt_q (v : Vals) (b : ℕ) : elt (N := D16) (5 : Fq) (fun k => (v k).2) (D16.val * b) = (element v b).2 := rfl
theorem wide_q (v : Vals) : elt (N := D16) (5 : Fq) (fun k => (v k).2) 0 = (wide v).2 := by unfold elt; simp only [Nat.zero_add]; rfl
theorem t_q (v : Vals) (b : ℕ) : tAt (N := D16) (5 : Fq) (fun k => (v k).2) b = (element v b).2 := rfl
theorem elt0_q (v : Vals) : elt (N := D16) (5 : Fq) (fun k => (v k).2) 0 = (element v 0).2 := elt_q v 0
theorem elt1_q (v : Vals) : elt (N := D16) (5 : Fq) (fun k => (v k).2) D16.val = (element v 1).2 := elt_q v 1
theorem tk_q (x : Vals) : tkOf (N := D16) (5 : Fq) 1280 (fun k => (x k).2) = (tagKey x).2 := rfl
theorem tag_q (x : Vals) (b : ℕ) : tagAt (N := D16) (5 : Fq) 1280 (fun k => (x k).2) b = (MoulinHelped.tagAt x b).2 := rfl
section
variable {u v : Kp × Kq} {a b : Extension.Root (5 : Fq) D16.val} (ha : a = u.2) (hb : b = v.2)
include ha hb
theorem add_q : a + b = (u + v).2 := by subst ha hb; rfl
theorem sub_q : a - b = (u - v).2 := by subst ha hb; rfl
theorem mul_q : a * b = (u * v).2 := by subst ha hb; rfl
end
theorem record_q (x : Vals) {b : ℕ} (hb : b < 81) : vAt (N := D16) (5 : Fq) 1280 (fun k => (x k).2) b = (shareBlock x b).2 := by
  unfold vAt shareBlock
  split
  · rfl
  · rw [← elt_q]
    exact elt_congr fun c hc => (if_pos (show 16 * (b - 1) + c < 1280 by have : c < 16 := hc; omega)).symm
theorem weigh_q (ρ : Kp × Kq) {y} {y' : ℕ → Kp × Kq} (e : ∀ b < 81, y b = (y' b).2) :
    weigh (N := D16) (5 : Fq) ρ.2 (1280 / D16.val + 1) y = (combineBy ρ y').2 := sum_congr rfl fun b hb => congrArg (_ * ·) (e b (mem_range.1 hb))
theorem row_q {y} {u : Kp × Kq} (p : ℕ) (e : y p = u.2) {c k : ℕ} (hc : c < 16) (hk : k = 16 * p + c) :
    byElem (N := D16) (5 : Fq) y k = (narrow u c).2 := by
  rw [hk]; refine (byElem_at (N := D16) y p hc).trans ?_
  show _ = nth (coordsq u.2) c
  rw [nth, dif_pos hc, e]; rfl
theorem coef_q {y} {u : ℕ → Kp × Kq} (e : ∀ b < 81, y b = (u b).2) (m : ℕ × ℕ) (hm : m.2 = 81) {k : ℕ} (hk : k < 16 * 81) :
    byCoef (N := D16) (5 : Fq) (1280 / D16.val + 1) y k = (MoulinHelped.byCoef m u k).2 := by
  have a : k / 81 < 16 := by omega
  simp only [MoulinHelped.byCoef, cut, hm, if_pos hk, nth, dif_pos a]
  rw [← e _ (Nat.mod_lt _ (by decide))]
  exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt a))
theorem fit_q {r} {ρ : Kp × Kq} (hr : KqIs r ρ.2) {first last : Slice field.Fq} (h0 : first.val = []) {n : ℕ × ℕ} {z : Vals}
    (hz : HoldsQ last.val (n.2 + 16) z) : open.fit_sum field.Fq.Insts.Moulin_coreFieldScalar (extension.Ext.Insts.Moulin_coreFieldElement D16 field.Fq.Insts.Moulin_coreFieldScalar) r first last ⦃ v =>
      HoldsQ (show alloc.vec.Vec field.Fq from v).val 16 (fitSum n ρ z) ⦄ := by
  obtain ⟨g, e⟩ := (Ext.laws_iff fqLaws (5 : Fq) Ext.names_q (by decide)).1 hr
  have hz' := holdsIn_q.2 hz
  refine spec_mono (fit_sum_spec (h := true) (L := fqLaws) (Ext.laws fqLaws (5 : Fq) Ext.names_q (by decide)) (by decide) (by decide) r g
    first last (n := n.2) (x := z) (by rw [hz'.length]; simp) (by rw [h0]; exact hz')) fun v hv => ?_
  refine holdsIn_q.1 ((holdsIn_iff (h := true)).2 ⟨hv.1, hv.2.trans ?_⟩)
  rw [Ext.laws_coords, e]
  exact List.ext_getElem (by simp) fun k h1 _ => by
    have hk : k < 16 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, fitSum, narrow, half, nth, dif_pos hk]; rfl
def sum_q (m : ℕ × ℕ) (y : Vals) (ρ : Kq) : Kq :=
  (wide (skip m y)).2 + ∑ k ∈ range m.2, (y k).2 • ρ ^ (k + 1)
theorem fitSum_q (m : ℕ × ℕ) (y : Vals) (r : Kp × Kq) : ∃ u, fitSum m r y = narrow u ∧ sum_q m y r.2 = u.2 := ⟨_, rfl, rfl⟩
/-- The half of a party's entry in list i. -/
theorem points_q (hw : Usize.max = 2 ^ 64 - 1) {sd : tags.Side field.Fq D16} (hx : HoldsQ sd.held.val 2608 x) (ht : HoldsQ sd.test.val (16 * (n + 1)) test)
    (hs : HoldsQ sd.sums.val (2 * 16) s) (hn : 6 ≤ n ∧ n ≤ 63)
    (hd : i = 2 → if t.receivers = ∅ then sd.dealt.val = [] else ∃ m y, HoldsQ sd.dealt.val (m.2 + 16) y ∧ ∀ r, more r = fitSum m r y)
    {step : Usize} (e : step.val = i) (hi : 1 ≤ i ∧ i ≤ 4) {o : Slice field.Fq} {no : ℕ} (ho : 2 ≤ i → HoldsQ o.val no (z.getD (i - 2) 0) ∧ 16 ≤ no ∧ (i = 3 → 2 * 16 ≤ no))
    (hc : 3 ≤ i → KqIs sd.coin (wide (z.getD 0 0)).2) : tags.Side.points field.Fq.Insts.Moulin_coreFieldScalar sd step o ⦃ r =>
      HoldsQ (show alloc.vec.Vec field.Fq from r.1).val (16 * countOf t i) (entryOf n x test s more i z) ∧
      ∃ c d, r.2 = { sd with coin := c, dealt := d } ∧ (i < 2 → d = sd.dealt) ∧ (2 ≤ i → KqIs c (wide (z.getD 0 0)).2) ⦄ := by
  have S : SideIs fqLaws sd 1280 (fun k => (x k).2) (n + 1) (fun k => (test k).2) fun k => (s k).2 :=
    ⟨holds_q.2 hx, holds_q.2 ht, holds_q.2 hs, by decide, by norm_num, by omega, by omega, by decide⟩
  obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · refine spec_mono (points_one (a := (5 : Fq)) S e o) fun r ⟨a, b⟩ => ⟨holds_q.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun c => by omega⟩
    rw [entry_one]; exact row_q 0 (t_q test n) hk (by omega)
  · obtain ⟨h1, h2, -⟩ := ho le_rfl
    replace hd := hd rfl
    have two {j more'} (hj : j ≤ 1) (hm : j = 1 → ∃ u, more (wide (z.getD 0 0)) = narrow u ∧ more' = u.2) (k) (hk : k < 16 * (2 + j)) :
        byElem (N := D16) (5 : Fq) (second (5 : Fq) 1280 (fun k => (x k).2) (fun k => (test k).2) more' (wide (z.getD 0 0)).2) k =
          (entryOf n x test s more 2 z k).2 := by
      simp only [entry_two, cat]
      split_ifs with c1 c2
      · exact row_q 0 (sub_q (tk_q x) (t_q test 0)) c1 (by omega)
      · exact row_q 1 (sub_q (weigh_q _ fun b => record_q x) (t_q test 1)) c2 (by omega)
      · obtain ⟨u, e1, e2⟩ := hm (by omega)
        rw [e1]; exact row_q 2 e2 (by omega) (by omega)
    by_cases c : t.receivers = ∅
    · rw [if_pos c] at hd
      refine spec_mono (points_two (more := fun _ => 0) Ext.names_q hw copies_q S e (holds_q.2 h1) h2 (.inl ⟨rfl, hd⟩)) fun r ⟨a, c', b, g⟩ => ?_
      rw [wide_q] at a g
      exact ⟨by rw [countOf, if_pos rfl, if_pos c]; exact holds_q.1 (a.congr (two (by omega) (by omega))), c', _, b, fun u => by omega, fun _ => g⟩
    · rw [if_neg c] at hd
      obtain ⟨m, y, hy, hm⟩ := hd
      refine spec_mono (points_two (more := sum_q m y) Ext.names_q hw copies_q S e (holds_q.2 h1) h2 (.inr ⟨rfl, fun d => ?_, fun c ρ hc => ?_⟩))
        fun r ⟨a, c', b, g⟩ => ?_
      · have := (holds_q.2 hy).1; simp [d] at this
      · refine spec_mono (fit_q (ρ := (0, ρ)) hc (by simp [Std.Array.empty]) (by rwa [deref_val'])) fun v hv => (holds_q.2 hv).congr fun k hk => ?_
        obtain ⟨u, e1, e2⟩ := fitSum_q m y (0, ρ)
        rw [e1]; exact (row_q 0 e2 hk (by omega)).symm
      · rw [wide_q] at a g
        exact ⟨by rw [countOf, if_pos rfl, if_neg c]; exact holds_q.1 (a.congr (two le_rfl fun _ => hm _ ▸ fitSum_q m y _)), c', _, b, fun u => by omega, fun _ => g⟩
  · obtain ⟨h1, -, h3⟩ := ho (by omega)
    refine spec_mono (points_three Ext.names_q hw S e (holds_q.2 h1) (h3 rfl) (hc le_rfl)) fun r ⟨a, b⟩ =>
      ⟨holds_q.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun _ => hc le_rfl⟩
    rw [entry_three]
    exact row_q 0 (third_eq.trans (sub_q (sub_q (add_q (add_q (mul_q (elt0_q _) (add_q (elt1_q _) (t_q test 1))) (mul_q (elt1_q _) (t_q test 0)))
      (add_q (t_q test 2) (elt0_q s))) (weigh_q _ fun b _ => tag_q x b)) (t_q test 4))) hk (by omega)
  · obtain ⟨h1, h2, -⟩ := ho (by omega)
    refine spec_mono (points_four Ext.names_q S e (holds_q.2 h1) h2) fun r ⟨a, b⟩ =>
      ⟨holds_q.1 (a.congr fun k hk => ?_), sd.coin, sd.dealt, b, fun _ => rfl, fun _ => hc (by omega)⟩
    rw [entry_four]
    exact row_q 0 (fourth_eq.trans (add_q (mul_q (wide_q _) (t_q test 3)) (add_q (t_q test 5) (elt1_q s)))) hk (by omega)
theorem pair_q (o : OutputShares) (k : ℕ) (hk : k < 2 * 16) : byElem (N := D16) (5 : Fq) (fun j => elt (5 : Fq) (fun k => (o .tagTest k).2) (D16.val * (3 * j)) *
    elt (5 : Fq) (fun k => (o .tagTest k).2) (D16.val * (3 * j + 1)) - elt (5 : Fq) (fun k => (o .tagTest k).2) (D16.val * (3 * j + 2))) k = (triples o k).2 := by
  simp only [triples, cat]
  split_ifs with c
  exacts [row_q 0 (sub_q (mul_q (elt_q _ 0) (elt_q _ 1)) (elt_q _ 2)) c (by omega),
    row_q 1 (sub_q (mul_q (elt_q _ 3) (elt_q _ 4)) (elt_q _ 5)) (by omega) (by omega)]
/-- The two triples on the test's values. -/
theorem triples_q (hw : System.Platform.numBits = 64) {v : Slice field.Fq} (hv : HoldsQ v.val (16 * k) (o .tagTest)) (hk : 6 ≤ k) :
    tags.triples 16#usize field.Fq.Insts.Moulin_coreFieldScalar v ⦃ r => HoldsQ (show alloc.vec.Vec field.Fq from r).val 32 (triples o) ⦄ :=
  spec_mono (triples_spec (N := D16) Ext.names_q (by decide) (max_64 hw) copies_q (holds_q.2 hv) hk) fun _ h => holds_q.1 (h.congr (pair_q o))
theorem tag_products_q (hw : System.Platform.numBits = 64) {held v : Slice field.Fq} (hx : HoldsQ held.val 2608 x) (hv : HoldsQ v.val (16 * k) (o .tagTest))
    (hk : 6 ≤ k) : tags.tag_products 16#usize field.Fq.Insts.Moulin_coreFieldScalar held v ⦃ r => HoldsQ (show alloc.vec.Vec field.Fq from r).val 1328 (products x o) ⦄ := by
  refine spec_mono (tag_products_spec (N := D16) (n := 1280) Ext.names_q (max_64 hw) (by decide) copies_q (holds_q.2 hx) (by norm_num) (by decide)
    (holds_q.2 hv) hk) fun _ h => holds_q.1 (h.congr fun i hi => ?_)
  have hi : i < 1328 := hi
  show (if i < 1296 then _ else _) = (if i < 1296 then _ else _)
  split_ifs with c
  exacts [coef_q (fun b hb => sub_q (mul_q (record_q x hb) (tk_q x)) (tag_q x b)) _ rfl c, pair_q o _ (show i - 1296 < _ by omega)]
/-- Public values y join the key's part mod q, and the tag key times them joins the tags. -/
theorem shift_q (hw : System.Platform.numBits = 64) {held by' : Slice field.Fq} {y : Vals} (hx : HoldsQ held.val 2608 x) (hy : HoldsQ by'.val 1280 y) :
    tags.shift 16#usize field.Fq.Insts.Moulin_coreFieldScalar held by' ⦃ r => HoldsQ r.val 2608 (x + cut (0, 1280) y +
      cat (2960, 1312) 0 (MoulinHelped.byCoef (0, 81) fun b => shareBlock (cut (0, 1280) y) b * tagKey x)) ⦄ := by
  refine spec_mono (shift_spec (N := D16) (n := 1280) Ext.names_q (max_64 hw) (by decide) (holds_q.2 hx) (by norm_num) (by decide) (holds_q.2 hy))
    fun _ h => holds_q.1 (h.congr fun i hi => ?_)
  have hi : i < 2608 := hi
  show _ + _ + (if 1312 ≤ i then _ else _) = _ + _ + (if i < 1312 then _ else _)
  congr 1
  by_cases c : 1312 ≤ i
  · rw [if_pos c, if_neg (by omega)]
    refine coef_q (fun b hb => mul_q ?_ (tk_q x)) _ rfl (show i - 1312 < _ by omega)
    rw [← record_q _ hb, vAt]
    split
    · unfold elt; symm; rw [LinearEquiv.symm_apply_eq, map_zero]; funext c; simp [cut]
    · exact elt_congr fun c hc => (if_pos (show 16 * (b - 1) + c < 1280 by have : c < 16 := hc; omega)).symm
  · rw [if_neg c, if_pos (by omega)]; rfl
end Refine.Helped.Tags
