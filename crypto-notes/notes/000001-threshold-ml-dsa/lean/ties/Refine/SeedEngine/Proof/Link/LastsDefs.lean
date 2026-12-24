import Refine.SeedEngine.Proof.Link.Base
/-! # The sums of the last row: their form and their total -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)
variable {m slots : ℕ} {u : List K}

/-- The element whose four words stand in lane a. -/
def lowAt (l : link.Low) (a : ℕ) : K := digits gen (wide [(l.val[0]!).val[a]!, (l.val[1]!).val[a]!, (l.val[2]!).val[a]!, (l.val[3]!).val[a]!])
/-- L holds the 2^k-th roots of the tables of eq, and the sums S. -/
structure IsLast (L : link.Last) (m slots : ℕ) (u : List K) (k : ℕ) (S : ℕ → K) : Prop where
  low : L.low.val.length = m ∧ ∀ c (h : c < L.low.val.length), ∀ a < 64, lowAt L.low.val[c] a = root k (eqAt (u.take 6) a * zeta m ^ c)
  middle : elsK L.middle.val = (eqs ((u.drop 6).take 8)).map (root k)
  high : elsK L.high.val = (eqs (u.drop 14)).map (root k)
  sum : L.sum.val.length = slots ∧ ∀ j < slots, sumK L.sum.val[j]! = S j
/-- v holds the sums for k = 0 to most, and T gives their total in each slot. -/
def Tallies (v : List link.Last) (m slots : ℕ) (u : List K) (most : ℕ) (T : ℕ → K) : Prop :=
  v.length = most + 1 ∧ ∃ S : ℕ → ℕ → K, (∀ k (h : k < v.length), IsLast v[k] m slots u k (S k)) ∧
    ∀ j < slots, T j = ∑ k ∈ range (most + 1), S k j ^ 2 ^ k

theorem horner_step (f : ℕ → K) (n i : ℕ) (h : i < n) :
    (∑ r ∈ range i, f (n - i + r) ^ 2 ^ r) ^ 2 + f (n - 1 - i) = ∑ r ∈ range (i + 1), f (n - (i + 1) + r) ^ 2 ^ r := by
  have e := frob_sum (range i) (fun r => f (n - i + r) ^ 2 ^ r) 1
  rw [pow_one] at e
  rw [sum_range_succ', e, pow_zero, pow_one, show n - (i + 1) + 0 = n - 1 - i by omega]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [← pow_mul, ← pow_succ, show n - (i + 1) + (r + 1) = n - i + r by omega]

theorem total_spec {most T} (v : Slice link.Last) (h : Tallies v.val m slots u most T) (j : Usize) (hj : j.val < slots) :
    link.total v j ⦃ r => elK r = T j.val ⦄ := by
  obtain ⟨hl, S, hS, hT⟩ := h
  unfold link.total link.total_loop
  refine index_loop _ (fun i (o : k.K) => elK o = ∑ r ∈ range i, S (most + 1 - i + r) j.val ^ 2 ^ r) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e I
    have hi : i.val < most + 1 := by simpa [hl] using hi
    simp only [link.total_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨n, hn⟩
    step as ⟨p, hp⟩
    have ep : p.val = most + 1 - 1 - i.val := by simp only [Slice.len_val, Slice.length, hl] at hn; omega
    step as ⟨L, hL⟩
    have hs := (hS p.val (by omega)).sum
    rw [← hL] at hs
    step as ⟨w, hw⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [hc, ha, I, hb, get_at hw rfl, hs.2 _ hj, ep]
    exact horner_step (fun k => S k j.val) (most + 1) i.val hi
  · intro it it' o e I
    simp only [link.total_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, hT _ hj]
    simp [hl]

/-- A change of sum number k by the root of A adds A to the total. -/
theorem Tallies.set {v most T} (h : Tallies v m slots u most T) {k : ℕ} (hk : k < v.length) :
    ∃ S, IsLast v[k] m slots u k S ∧ ∀ L (A : ℕ → K), IsLast L m slots u k (fun j => S j + A j) →
      Tallies (v.set k L) m slots u most fun j => T j + A j ^ 2 ^ k := by
  obtain ⟨hl, S, hS, hT⟩ := h
  refine ⟨S k, hS k hk, fun L A hL => ⟨by simpa using hl, Function.update S k fun j => S k j + A j, fun i hi => ?_, fun j hj => ?_⟩⟩
  · by_cases c : i = k
    · subst c
      rw [List.getElem_set_self, Function.update_self]; exact hL
    · rw [List.getElem_set_ne (Ne.symm c), Function.update_of_ne c]; exact hS i _
  · have hm : k ∈ range (most + 1) := mem_range.2 (by omega)
    beta_reduce
    rw [hT j hj, ← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, Function.update_self, frob_add, add_right_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

end Refine.SeedEngine.Batch.Proof.Link
