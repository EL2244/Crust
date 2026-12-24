import Refine.GlazeKeygen.Proof.Sets
import Refine.GlazeKeygen.Proof.Algebra.Count
/-! # Lemma D (a) and (b), and the sum of shares -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)

open Finset (powerset filter sum_congr mem_filter mem_powerset)
open scoped Finset

namespace Alg
theorem sum_flat {α β M : Type} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by induction l <;> simp [*]
theorem sum_upTo {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ((range n).map f).sum = ∑ a ∈ Finset.range n, f a := by
  induction n <;> simp [List.range_succ, Finset.sum_range_succ, *]
theorem abs_sum_le {α : Type} (l : List α) (f : α → ℤ) (B : ℤ) (h : ∀ x ∈ l, |f x| ≤ B) : |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    have := abs_add_le (f a) (l.map f).sum
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith

variable {k : Held}
theorem mem_level (hN : k.c.N ≤ 25) {a w} (h : w ∈ k.level a) : w < 2 ^ (k.c.N - 1) ∧ pop w = a := (mem_lex_range (by omega)).1 h
theorem mem_levels (hN : k.c.N ≤ 25) {w} (h : w ∈ k.levels) : w < 2 ^ (k.c.N - 1) ∧ pop w < k.c.m := by
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 h
  have := mem_level hN hw
  exact ⟨this.1, this.2 ▸ List.mem_range.1 ha⟩
theorem mem_groups {G} : G ∈ k.groups ↔ G ⊆ Finset.range k.c.N ∧ k.i ∈ G ∧ #G ≤ k.c.m := by simp [Held.groups]
theorem full_eq : k.groups.filter (#· = k.c.m) = k.c.holders.filter (k.i ∈ ·) := by
  ext G; simp only [mem_filter, mem_groups, Class.holders, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩, fun h => ⟨⟨h.1.1, h.2, h.1.2.le⟩, h.1.2⟩⟩
variable (hN : k.c.N ≤ 25) (hi : k.i < k.c.N)
include hN hi
theorem sum_words {M : Type} [AddCommMonoid M] (f : ℕ → M) (F : Finset ℕ → M) (h : ∀ w ∈ k.levels, f w = F (k.grp w)) :
    (k.levels.map f).sum = ∑ G ∈ k.groups, F G := by rw [List.map_congr_left h, sum_levels hN hi]
theorem sum_level {M : Type} [AddCommMonoid M] {a} (ha : a < k.c.m) (F : Finset ℕ → M) :
    ((k.level a).map fun w => F (k.grp w)).sum = ∑ G ∈ k.groups with #G = a + 1, F G := by
  rw [Finset.sum_filter, ← sum_levels hN hi fun G => if #G = a + 1 then F G else 0, Held.levels, sum_flat, sum_upTo,
    Finset.sum_eq_single_of_mem a (Finset.mem_range.2 ha)]
  · exact congrArg _ (List.map_congr_left fun w hw => by
      have := mem_level hN hw
      rw [if_pos (by rw [(grp_facts hN hi this.1).2.1, this.2])])
  · intro b _ hb
    rw [List.map_congr_left (g := fun _ => 0) fun w hw => by
      have := mem_level hN hw
      rw [if_neg (by rw [(grp_facts hN hi this.1).2.1, this.2]; omega)]]
    simp
theorem card_level {a} (ha : a < k.c.m) : #(k.groups.filter (#· = a + 1)) = (k.c.N - 1).choose a := by
  have := sum_level hN hi ha fun _ => (1 : ℕ)
  simpa [Held.level, lex_length] using this.symm
theorem outside {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S) {w} (hw : w < 2 ^ (k.c.N - 1)) :
    pop w = #(k.grp w) - 1 ∧ pop (w &&& k.idle S) = #(k.grp w \ S) := by
  have a := (grp_facts hN hi hw).2.1
  have b := (idle_facts hN hi hS h).2.2 w hw
  have c := Finset.card_inter_add_card_sdiff (k.grp w) S
  omega
theorem under_groups {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S) (e) :
    k.under #S (k.idle S) (k.val · e) k.levels = ∑ G ∈ k.groups, k.c.W #S (#G - 1) #(G \ S) * k.value G e :=
  sum_words hN hi _ _ fun w hw => by
    have := outside hN hi hS h (mem_levels hN hw).1
    rw [← this.1, ← this.2]; rfl
omit hN hi
/-- The weight that a piece takes from the estimates of the groups inside its holders. -/
theorem inside {S H : Finset ℕ} (h : k.i ∈ S) (hH : H ∈ k.c.holders.filter (k.i ∈ ·)) :
    ∑ G ∈ k.groups.filter (#· < k.c.m) with G ⊆ H, k.c.beta #S #G (#(G ∩ S) - 1) =
      ∑ s ∈ Finset.Ico 1 k.c.m, ∑ b ∈ Finset.range s,
        k.c.beta #S s b * ((k.c.m - #(H \ S) - 1).choose b * (#(H \ S)).choose (s - 1 - b) : ℕ) := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hH
  obtain ⟨h1, h3⟩ := Finset.mem_powersetCard.1 h1
  have hm : 1 ≤ k.c.m := Nat.le_add_left ..
  have e : (k.groups.filter (#· < k.c.m)).filter (· ⊆ H) = (powerset H).filter fun G => k.i ∈ G ∧ #G ≤ k.c.m - 1 := by
    ext G; simp only [mem_filter, mem_groups, mem_powerset]
    exact ⟨fun x => ⟨x.2, x.1.1.2.1, by omega⟩, fun x => ⟨⟨⟨x.1.trans h1, x.2.1, by omega⟩, by omega⟩, x.1⟩⟩
  have c := Finset.card_inter_add_card_sdiff H S
  rw [e, sum_congr rfl (g := fun G => (fun b j => k.c.beta #S (b + j + 1) b) (#(G ∩ S) - 1) #(G \ S)) fun G hG => by
    have h1 := Finset.card_inter_add_card_sdiff G S
    have h2 : 0 < #(G ∩ S) := Finset.card_pos.2 ⟨k.i, Finset.mem_inter.2 ⟨(mem_filter.1 hG).2.1, h⟩⟩
    simp only; congr 1; omega]
  refine (Count.groups h2 h (k.c.m - 1) fun b j => k.c.beta #S (b + j + 1) b).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [add_comm 1 a]
  refine sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.1 hb
  rw [mul_comm, show b + (a - b) + 1 = a + 1 by omega, show a + 1 - 1 - b = a - b by omega, show k.c.m - #(H \ S) = #(H ∩ S) by omega]
end Alg
open Alg

variable {k : Held} {rows sets} (hc : classOf rows sets = some k.c) (hi : k.i < k.c.N) {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S)
  (hs : S.card ∈ k.c.sizes)
include hc hi
section
include hS h hs
theorem under_eq (e) : k.under S.card (k.idle S) (k.val · e) k.levels = 2 ^ 30 * k.share S e - k.c.D * k.acc S e := by
  have hN := (facts hc).sizes.2.2.1
  rw [under_groups hN hi hS h, ← Finset.sum_filter_add_sum_filter_not k.groups (#· < k.c.m)]
  have e1 : k.groups.filter (¬ #· < k.c.m) = k.c.holders.filter (k.i ∈ ·) := by
    rw [← full_eq]; exact Finset.filter_congr fun G hG => by have := (mem_groups.1 hG).2.2; omega
  have e2 : ∑ G ∈ k.groups with #G < k.c.m, k.c.W #S (#G - 1) #(G \ S) * k.value G e =
      -k.c.D * ∑ G ∈ k.groups with #G < k.c.m, k.c.beta #S #G (#(G ∩ S) - 1) * k.value G e := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun G hG => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hG
    have c := Finset.card_inter_add_card_sdiff G S
    have d : 0 < #(G ∩ S) := Finset.card_pos.2 ⟨k.i, Finset.mem_inter.2 ⟨(mem_groups.1 h1).2.1, h⟩⟩
    rw [Class.W, if_pos (by omega), show #G - 1 + 1 = #G by omega, show #G - 1 - #(G \ S) = #(G ∩ S) - 1 by omega, mul_assoc]
  have e3 : ∑ H ∈ k.c.holders with k.i ∈ H, k.c.W #S (#H - 1) #(H \ S) * k.value H e = 2 ^ 30 * k.share S e -
      k.c.D * ∑ H ∈ k.c.holders with k.i ∈ H, (∑ G ∈ k.groups.filter (#· < k.c.m) with G ⊆ H, k.c.beta #S #G (#(G ∩ S) - 1)) * k.value H e := by
    rw [Held.share, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun H hH => ?_
    have c := Finset.card_inter_add_card_sdiff H S
    have d := (Finset.mem_powersetCard.1 (mem_filter.1 hH).1).2
    have hm : 1 ≤ k.c.m := Nat.le_add_left ..
    rw [Class.W, if_neg (by omega), inside h hH, show k.c.m - #(H \ S) = #(H ∩ S) by omega, Pi.smul_apply, nsmul_eq_mul]
    ring
  have e4 : ∑ H ∈ k.c.holders with k.i ∈ H, (∑ G ∈ k.groups.filter (#· < k.c.m) with G ⊆ H, k.c.beta #S #G (#(G ∩ S) - 1)) * k.value H e =
      ∑ G ∈ k.groups with #G < k.c.m, k.c.beta #S #G (#(G ∩ S) - 1) * ∑ H ∈ k.c.holders with G ⊆ H, k.value H e := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm' fun H G => ?_
    simp only [mem_filter]
    exact ⟨fun x => ⟨⟨x.1.1, x.2.2⟩, x.2.1⟩, fun x => ⟨⟨x.1.1, x.1.2 (mem_groups.1 x.2.1).2.1⟩, x.2, x.1.2⟩⟩
  rw [e1, e2, e3, e4, Held.acc, Finset.sum_apply]
  simp only [Held.estimate, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  ring
theorem share_eq (e) : k.share S e = ((k.level (k.c.m - 1)).map fun w => (k.c.D / (k.c.m - pop (w &&& k.idle S)) : ℕ) * k.val w e).sum := by
  have hN := (facts hc).sizes.2.2.1
  have hm : 1 ≤ k.c.m := Nat.le_add_left ..
  have := sum_level hN hi (a := k.c.m - 1) (by omega) fun G => ((k.c.D / #(G ∩ S) : ℕ) : ℤ) * k.value G e
  rw [show k.c.m - 1 + 1 = k.c.m by omega, full_eq] at this
  rw [Held.share, Finset.sum_apply]
  simp only [Pi.smul_apply, nsmul_eq_mul]
  rw [← this]
  refine congrArg _ (List.map_congr_left fun w hw => ?_)
  have a := mem_level hN hw
  have b := (idle_facts hN hi hS h).2.2 w a.1
  rw [show k.c.m - pop (w &&& k.idle S) = #(k.grp w ∩ S) by omega]; rfl
omit hc hs in
theorem groups_by (t : ℕ → ℕ → ℤ) : ∑ G ∈ k.groups, t (#G - 1) #(G \ S) = ∑ a ∈ Finset.range k.c.m,
    ∑ j ∈ Finset.range (min a (k.c.N - #S) + 1), ((k.c.N - #S).choose j * (#S - 1).choose (a - j) : ℕ) * t a j := by
  have := Count.groups' (Finset.mem_range.2 hi) h k.c.m t
  rwa [Finset.card_sdiff_of_subset hS, Finset.inter_eq_right.2 hS, Finset.card_range] at this
theorem under_lt (e) : |k.under S.card (k.idle S) (k.val · e) k.levels| < 2 ^ 54 - 2 ^ 30 := by
  have F := facts hc
  rw [under_groups F.sizes.2.2.1 hi hS h]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ((figures hc).2.2.2 _ hs).2.2.1
  simp only [mul_assoc]
  rw [← groups_by hi hS h fun a j => |k.c.W #S a j| * most (k.c.level (a + 1))]
  refine Finset.sum_le_sum fun G hG => ?_
  obtain ⟨-, h2, h3⟩ := mem_groups.1 hG
  have : 0 < #G := Finset.card_pos.2 ⟨_, h2⟩
  rw [abs_mul, show #G - 1 + 1 = #G by omega]
  exact mul_le_mul_of_nonneg_left (value_le F this h3 e) (abs_nonneg _)
theorem rest_eq (e) : k.rest S e = -((2 ^ 29 - k.under S.card (k.idle S) (k.val · e) k.levels) / 2 ^ 30) := by
  rw [under_eq hc hi hS h hs, Held.rest]
  generalize k.share S e = x
  generalize (k.c.D : ℤ) * k.acc S e = y
  omega
theorem share_lt (e) : |k.share S e| < 2 ^ 41 := by
  have F := facts hc
  have hm : 1 ≤ k.c.m := Nat.le_add_left ..
  refine lt_of_le_of_lt ?_ ((figures hc).2.2.2 _ hs).2.2.2
  have := groups_by hi hS h fun a j => if a = k.c.m - 1 then ((k.c.D / (k.c.m - j) : ℕ) : ℤ) * most (k.c.level k.c.m) else 0
  rw [Finset.sum_eq_single_of_mem (k.c.m - 1) (Finset.mem_range.2 (by omega)) fun b _ hb => by simp [hb]] at this
  simp only [if_true, Nat.cast_mul, mul_assoc] at this ⊢
  rw [← this, Held.share, Finset.sum_apply, ← full_eq, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun G hG => ?_)
  obtain ⟨-, h2, h3⟩ := mem_groups.1 hG
  have p : 0 < #G := Finset.card_pos.2 ⟨_, h2⟩
  have c := Finset.card_inter_add_card_sdiff G S
  by_cases x : #G = k.c.m
  · rw [if_pos x, if_pos (by omega), Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast, show k.c.m - #(G \ S) = #(G ∩ S) by omega]
    exact mul_le_mul_of_nonneg_left (x ▸ value_le F p h3 e) (Nat.cast_nonneg _)
  · rw [if_neg x, if_neg (by omega), abs_zero]
end
theorem level_lt {a} (ha : a < k.c.m) {L : List ℕ} (hL : L.Sublist (k.level a)) (e) : |(L.map (k.val · e)).sum| < 2 ^ 29 := by
  have F := facts hc
  have hN := F.sizes.2.2.1
  have v {G : Finset ℕ} (hG : #G = a + 1) : |k.value G e| ≤ most (k.c.level (a + 1)) := hG ▸ value_le F (by omega) (by omega) e
  refine lt_of_le_of_lt ((abs_sum_le L _ (most (k.c.level (a + 1))) fun w hw => ?_).trans ?_) ((figures hc).2.2.1 a ha)
  · have := mem_level hN (hL.subset hw)
    exact v (by rw [(grp_facts hN hi this.1).2.1, this.2])
  · refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (v (Finset.card_range _)))
    exact_mod_cast hL.length_le.trans_eq (lex_length ..)
theorem val_lt {w} (hw : w ∈ k.levels) (e) : |k.val w e| < 2 ^ 13 := by
  have F := facts hc
  have hN := F.sizes.2.2.1
  have a := mem_levels hN hw
  have b := (grp_facts hN hi a.1).2.1
  exact (value_le F (by omega) (by omega) e).trans_lt ((figures hc).1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
theorem level_abs (s e) : ∑ G ∈ k.groups with #G = s, |k.value G e| < 2 ^ 29 := by
  have F := facts hc
  by_cases x : 1 ≤ s ∧ s ≤ k.c.m
  · obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
    refine lt_of_le_of_lt ?_ ((figures hc).2.2.1 a (by omega))
    rw [← card_level F.sizes.2.2.1 hi (by omega), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun G hG => (mem_filter.1 hG).2 ▸ value_le F (by have := (mem_filter.1 hG).2; omega)
      (by have := (mem_filter.1 hG).2; omega) e
  · rw [Finset.sum_eq_zero fun G hG => ?_]
    · norm_num
    obtain ⟨h1, h2⟩ := mem_filter.1 hG
    obtain ⟨-, h3, h4⟩ := mem_groups.1 h1
    have : 0 < #G := Finset.card_pos.2 ⟨_, h3⟩
    omega
theorem sums_eq : k.dealtOf k.levels = k.dealt ∧ k.weighedOf k.levels = k.weighed ∧ (∀ e, |k.dealt e| < 2 ^ 29) ∧
    ∀ x < k.c.N, k.commonOf k.levels x = k.common (k.others ++ [k.i])[x]! := by
  have F := facts hc
  have hN := F.sizes.2.2.1
  have hm : 1 ≤ k.c.m := Nat.le_add_left ..
  have dealers : k.c.holders.filter (fun H => k.c.dealer (word H) = k.i) = k.groups.filter fun G => #G = k.c.m ∧ k.c.dealer (word G) = k.i := by
    rw [← Finset.filter_filter, full_eq, Finset.filter_filter]
    refine Finset.filter_congr fun H hH => ⟨fun x => ⟨?_, x⟩, fun x => x.2⟩
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hH
    have : word H ∈ k.c.ordered := (mem_lex_range (by omega)).2
      ⟨(members_word h1).2, (pop_word (h1.trans (Finset.range_subset_range.2 (by omega)))).trans h2⟩
    exact (testBit_word ..).1 (x ▸ (dealer_mem hN hm this).2)
  refine ⟨?_, ?_, fun e => ?_, fun x hx => ?_⟩
  · rw [Held.dealt, dealers, Finset.sum_filter]
    refine sum_words hN hi _ _ fun w hw => ?_
    have := grp_facts hN hi (mem_levels hN hw).1
    rw [this.1, this.2.1]; rfl
  · funext e
    rw [Held.weighed, ← full_eq, Finset.sum_filter]
    refine sum_words hN hi _ _ fun w hw => ?_
    rw [(grp_facts hN hi (mem_levels hN hw).1).2.1]; rfl
  · rw [Held.dealt, dealers, Finset.sum_apply]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _))
      (level_abs hc hi k.c.m e)
    exact fun G hG => mem_filter.2 ⟨(mem_filter.1 hG).1, (mem_filter.1 hG).2.1⟩
  · have o := others_eq hN hi
    have l : k.others.length = k.c.N - 1 := by simp [o]
    have n : 0 < k.c.N - 1 := by have := F.sizes; omega
    by_cases last : x = k.c.N - 1
    · have : (k.others ++ [k.i])[x]! = k.i := by simp [last, ← l]
      rw [this, Held.common, if_pos rfl, Held.commonOf, sum_words hN hi _ (fun G => if G = {k.i} then k.value G else 0) fun w hw => ?_]
      · rw [Finset.sum_ite_eq', if_pos (mem_groups.2 ⟨by simpa using hi, by simp, by simpa using hm⟩)]
      have a := (mem_levels hN hw).1
      refine if_congr ?_ rfl rfl
      rw [if_pos last]
      refine ⟨fun z => z ▸ (grp_pair hN hi n).2, fun z => Nat.eq_of_testBit_eq fun p => ?_⟩
      by_cases hp : p < k.c.N - 1
      · have := (grp_facts hN hi a).2.2.2 p hp
        rw [z, Finset.mem_singleton] at this
        have ne : other k.i p ≠ k.i := by unfold other; split <;> omega
        simpa [ne] using this
      · simpa using Nat.testBit_eq_false_of_lt (a.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · have hx' : x < k.c.N - 1 := by omega
      have : (k.others ++ [k.i])[x]! = other k.i x := by
        rw [getElem!_pos _ x (by simp; omega), List.getElem_append_left (by omega)]; simp [o]
      have ne : other k.i x ≠ k.i := by unfold other; split <;> omega
      rw [this, Held.common, if_neg ne, Finset.sum_filter]
      refine sum_words hN hi _ _ fun w hw => if_congr ?_ rfl rfl
      rw [if_neg last]
      exact ((grp_facts hN hi (mem_levels hN hw).1).2.2.2 x hx').symm
omit hc hi
theorem bounds : Bounds := by
  intro rows sets k hc hi
  refine ⟨fun G hG e => ?_, level_abs hc hi, fun S hS h hs e => ?_⟩
  · obtain ⟨-, h2, h3⟩ := mem_groups.1 hG
    have : 0 < #G := Finset.card_pos.2 ⟨_, h2⟩
    exact (value_le (facts hc) this h3 e).trans_lt ((figures hc).1 _ (Finset.mem_Icc.2 ⟨this, h3⟩))
  · have a := under_lt hc hi hS h hs e
    refine ⟨share_lt hc hi hS h hs e, ?_, ?_⟩
    · rw [rest_eq hc hi hS h hs, abs_lt] at *; omega
    · rw [← under_eq hc hi hS h hs]; omega
theorem adds : Adds := by
  intro k S h1 h2 hS h3
  have e (i : ℕ) : Held.share { k with i } S = ∑ H ∈ k.c.holders with i ∈ H, (k.c.D / #(H ∩ S) : ℕ) • k.value H := rfl
  simp only [e]
  rw [Finset.sum_comm' (t' := k.c.holders) (s' := fun H => H ∩ S) fun i H => by simp only [mem_filter, Finset.mem_inter]; tauto,
    Finset.smul_sum]
  refine sum_congr rfl fun H hH => ?_
  obtain ⟨a, b⟩ := Finset.mem_powersetCard.1 hH
  have c := Finset.card_union_add_card_inter H S
  have d := Finset.card_le_card (Finset.union_subset a hS)
  have f := Finset.card_le_card (Finset.inter_subset_left (s₁ := H) (s₂ := S))
  rw [Finset.card_range] at d
  have g : k.c.m = k.c.N - k.c.T + 1 := rfl
  have u : #(H ∩ S) ∈ Finset.Icc 1 k.c.m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have v : #(H ∩ S) ∣ k.c.D := Finset.dvd_lcm (f := id) u
  rw [Finset.sum_const, smul_smul, Nat.mul_div_cancel' v]

end Refine.GlazeKeygen
