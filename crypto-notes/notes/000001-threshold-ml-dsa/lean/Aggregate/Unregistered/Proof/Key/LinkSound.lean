import Aggregate.Circuit.Proof.MessageRows.Table
import Aggregate.Unregistered.Proof.Key.LinkPoly
import Aggregate.Unregistered.Proof.Key.LinkSets

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered.Link

open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN eqN_add)

section Sums
variable {E : Type} [CommRing E]

theorem sum_mem (l : List ℕ) (hl : l.Nodup) (N : ℕ) (hN : ∀ a ∈ l, a < N) (f : ℕ → E) :
    ∑ a ∈ range N, (if a ∈ l then f a else 0) = (l.map f).sum := by
  rw [← sum_filter, ← List.sum_toFinset f hl]
  congr 1
  ext a
  simp only [mem_filter, mem_range, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨hN a h, h⟩⟩

theorem sum_list {α : Type} (N : ℕ) (f : α → ℕ → E) : ∀ l : List α,
    ∑ a ∈ range N, (l.map fun p => f p a).sum = (l.map fun p => ∑ a ∈ range N, f p a).sum
  | [] => by simp
  | p :: t => by simp only [List.map_cons, List.sum_cons, sum_add_distrib, sum_list N f t]

theorem sum_at (N k : ℕ) (hk : k < N) (g : E) (w : ℕ → E) : ∑ a ∈ range N, (if k = a then g else 0) * w a = g * w k := by
  simp [ite_mul, sum_ite_eq, hk]

theorem sum_single {α : Type} (key : α → ℕ) (g : α → E) : ∀ l : List α, (l.map key).Nodup → ∀ p ∈ l,
    (l.map fun q => if key q = key p then g q else 0).sum = g p
  | [], _, _, hp => by simp at hp
  | q :: t, h, p, hp => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [if_pos rfl, List.sum_eq_zero, add_zero]
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact if_neg fun e : key r = key p => h.1 (e ▸ List.mem_map_of_mem hr)
    · rw [if_neg fun e : key q = key p => h.1 (by rw [e]; exact List.mem_map_of_mem hp), zero_add, sum_single key g t h.2 p hp]

theorem sum_range_mul (m : ℕ) (f : ℕ → E) : ∀ n, ∑ k ∈ range (m * n), f k = ∑ j ∈ range n, ∑ a ∈ range m, f (a + m * j)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_range_mul m f n, sum_range_succ]
    simp only [add_comm (m * n)]

theorem wordEl_zero (X : E) : wordEl X (0 : W) = 0 := by simp [wordEl, el]

def gap (X : E) (z P : ℕ → W) (a : ℕ) : E :=
  (if a ∈ pubAt then wordEl X (z (wordAt a)) - wordEl X (P a) else 0) +
    (copies.map fun p => if p.1 = a then wordEl X (z (wordAt p.1)) + wordEl X (z (wordAt p.2)) else 0).sum

theorem gap_sum (X : E) (z P : ℕ → W) (w : ℕ → E) : ∑ a ∈ range (2 ^ 13), gap X z P a * w a =
    ((pubAt.map fun a => w a * wordEl X (z (wordAt a))).sum +
      (copies.map fun p => w p.1 * (wordEl X (z (wordAt p.1)) + wordEl X (z (wordAt p.2)))).sum) -
    (pubAt.map fun a => w a * wordEl X (P a)).sum := by
  have h1 : ∑ a ∈ range (2 ^ 13), (if a ∈ pubAt then wordEl X (z (wordAt a)) - wordEl X (P a) else 0) * w a =
      (pubAt.map fun a => w a * wordEl X (z (wordAt a))).sum - (pubAt.map fun a => w a * wordEl X (P a)).sum := by
    rw [← sum_mem _ pub_nodup _ pub_lt, ← sum_mem _ pub_nodup _ pub_lt, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : ∑ a ∈ range (2 ^ 13), (copies.map fun p =>
      if p.1 = a then wordEl X (z (wordAt p.1)) + wordEl X (z (wordAt p.2)) else 0).sum * w a =
      (copies.map fun p => w p.1 * (wordEl X (z (wordAt p.1)) + wordEl X (z (wordAt p.2)))).sum := by
    simp only [← List.sum_map_mul_right]
    rw [sum_list]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [sum_at _ _ (dst_lt p hp), mul_comm]
  simp only [gap, add_mul, sum_add_distrib]
  rw [h1, h2]
  ring

theorem gap_pub (X : E) (z P : ℕ → W) (a : ℕ) (ha : a ∈ pubAt) :
    gap X z P a = wordEl X (z (wordAt a)) - wordEl X (P a) := by
  rw [gap, if_pos ha, List.sum_eq_zero, add_zero]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact if_neg fun e : p.1 = a => dst_not_pub p hp (by rw [e]; exact ha)

theorem gap_copy (X : E) (z P : ℕ → W) (p : ℕ × ℕ) (hp : p ∈ copies) :
    gap X z P p.1 = wordEl X (z (wordAt p.1)) + wordEl X (z (wordAt p.2)) := by
  rw [gap, if_neg (dst_not_pub p hp), zero_add]
  exact sum_single (·.1) (fun q => wordEl X (z (wordAt q.1)) + wordEl X (z (wordAt q.2))) copies dst_nodup p hp

theorem diff_eq (X : E) (n : ℕ) (rows : List Row) (z : ℕ → ℕ → W) (cs cw : ℕ → E) :
    linkSum X n z cs cw - pt X n rows cs cw =
      ∑ j ∈ range (2 ^ n), eqN n cs j * ∑ a ∈ range (2 ^ 13), gap X (z j) (slotWord rows j) a * eqN 13 cw a := by
  rw [linkSum, pt, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [gap_sum, mul_sub]

theorem diff_powers (X : E) (n : ℕ) (rows : List Row) (z : ℕ → ℕ → W) (x : ℕ → E) :
    linkSum X n z (fun i => x (13 + i)) x - pt X n rows (fun i => x (13 + i)) x =
      ∑ k ∈ range (2 ^ (13 + n)),
        gap X (z (k / 2 ^ 13)) (slotWord rows (k / 2 ^ 13)) (k % 2 ^ 13) * eqN (13 + n) x k := by
  rw [diff_eq, pow_add, sum_range_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  rw [eqN_add 13 n x a j ha', Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha', zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  ring

theorem weigh_sum (cw φ : ℕ → E) : ∑ a ∈ range (2 ^ 13), wordWeight cw a * φ a =
    (pubAt.map fun a => eqN 13 cw a * φ a).sum + (copies.map fun p => eqN 13 cw p.1 * (φ p.1 + φ p.2)).sum := by
  simp only [wordWeight, add_mul, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← sum_mem _ pub_nodup _ pub_lt]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  · simp only [← List.sum_map_mul_right]
    rw [sum_list]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [add_mul, sum_add_distrib]
    rw [sum_at _ _ (dst_lt p hp), sum_at _ _ (src_lt p hp), mul_add]

end Sums

end Aggregate.Circuit.Unregistered.Link

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Link
open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN)

theorem link_sound : LinkSound := by
  intro E _ _ X n rows z
  refine ⟨fun h cs cw => ?_, fun hinj h => ?_⟩
  · refine sum_congr rfl fun j hj => congrArg _ ?_
    obtain ⟨h1, h2⟩ := h j (mem_range.1 hj)
    rw [List.sum_eq_zero (l := copies.map _), add_zero]
    · exact congrArg List.sum (List.map_congr_left fun a ha => by rw [h1 a ha])
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [h2 p hp, CharTwo.add_self_eq_zero, mul_zero]
  · obtain ⟨j, hj, a, ha, hg⟩ : ∃ j < 2 ^ n, ∃ a < 2 ^ 13, gap X (z j) (slotWord rows j) a ≠ 0 := by
      by_contra hc
      push_neg at hc
      refine h fun j hj => ⟨fun a ha => hinj ?_, fun p hp => hinj ?_⟩
      · have := hc j hj a (pub_lt a ha)
        rwa [gap_pub X _ _ a ha, sub_eq_zero] at this
      · have := hc j hj p.1 (dst_lt p hp)
        rwa [gap_copy X _ _ p hp, CharTwo.add_eq_zero] at this
    obtain ⟨S, hS, hu⟩ := few_roots (13 + n)
      (fun k => gap X (z (k / 2 ^ 13)) (slotWord rows (k / 2 ^ 13)) (k % 2 ^ 13))
      ⟨a + 2 ^ 13 * j, by rw [pow_add]; nlinarith, by
        simpa only [Nat.add_mul_div_left _ _ (show 0 < 2 ^ 13 by norm_num), Nat.div_eq_of_lt ha, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha] using hg⟩
    refine ⟨S, hS, fun u e => hu u ?_⟩
    rw [← diff_powers X n rows z fun i => u ^ 2 ^ i, sub_eq_zero]
    exact e

theorem link_weigh (E : Type) [CommRing E] (X : E) (cw : ℕ → E) (n : ℕ) (z : ℕ → ℕ → W) (cs : ℕ → E) :
    linkSum X n z cs cw = ∑ j ∈ range (2 ^ n), ∑ a ∈ range (2 ^ 13), ∑ b ∈ range 64,
      eqN n cs j * (wordWeight cw a * X ^ b) * el ((z j (wordAt a)).getLsbD b) := by
  refine sum_congr rfl fun j _ => ?_
  rw [← weigh_sum cw fun a => wordEl X (z j (wordAt a)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [wordEl, mul_sum, mul_sum]
  exact sum_congr rfl fun b _ => by ring

end Aggregate.Circuit.Unregistered
