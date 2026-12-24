import Refine.Glaze.Statement.Check
/-! # Two sums over the members of a set -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Finset

/-- Signed terms of a symmetric table cancel. -/
theorem signed_sum {M : Type} [AddCommGroup M] (T : Finset ℕ) (f : ℕ → ℕ → M) (h : ∀ i ∈ T, ∀ j ∈ T, f i j = f j i) :
    ∑ i ∈ T, ∑ j ∈ T, (if i < j then f i j else if j < i then -f i j else 0) = 0 := by
  have a : ∀ i j, (if i < j then f i j else if j < i then -f i j else 0) =
      (if i < j then f i j else 0) - if j < i then f i j else 0 := by
    intro i j
    split_ifs <;> first | omega | simp
  simp only [a, sum_sub_distrib]
  rw [sub_eq_zero, sum_comm]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [h j hj i hi]

theorem cancels : Cancels := by
  intro O p key content k x hn hid hs
  rw [← signed_sum p.set.toFinset (fun i j => mask O.H (key i).pairs[j]! content k x) fun i hi j hj => by
    have := hs i hi j hj
    dsimp only at this ⊢
    rw [this]]
  refine sum_congr rfl fun i hi => ?_
  rw [Pool.masks, ← List.sum_toFinset _ hn, hid i (List.mem_toFinset.1 hi)]

theorem checkPad_fold (H : Hash) (pairs : List Bytes) (me : ℕ) (pool view : Bytes) : ∀ (set : List ℕ) (a pad : F3),
    set.foldlM (fun pad other => if other = me then some pad else
      (pairPad H pairs[other]! pool view me other).map fun x => if me < other then pad + x else pad - x) a = some pad →
    pad = a + (set.map fun j => if me < j then (pairPad H pairs[j]! pool view me j).getD 0
      else if j < me then -(pairPad H pairs[j]! pool view me j).getD 0 else 0).sum
  | [], a, pad, h => by simp at h; simp [h]
  | j :: set, a, pad, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [checkPad_fold H pairs me pool view set b pad h2, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    split at h1
    · rename_i e
      cases h1
      simp [e]
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
      rw [hx]
      split
      · rfl
      · rw [if_pos (by omega), sub_eq_add_neg]; rfl

theorem macCheck : MacCheck := by
  intro H set T pairs coins n E mu Δ pool view lambda links rho pad hn hT hs hl hm hp across
  have e1 : ∀ i ∈ T, pad i = ∑ j ∈ T, (if i < j then across i j else if j < i then -across i j else 0) +
      ∑ j ∈ set.toFinset \ T, (if i < j then across i j else -across i j) := by
    intro i hi
    rw [checkPad_fold H _ i pool view set 0 _ (hp i hi), zero_add, ← List.sum_toFinset _ hn, ← sum_sdiff hT, add_comm]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    have : j ≠ i := fun e => (mem_sdiff.1 hj).2 (e ▸ hi)
    split
    · rfl
    · rw [if_pos (by omega)]
  have e2 := signed_sum T across fun i hi j hj => by
    simp only [across, pairPad]
    rw [hs i hi j hj, min_comm, max_comm]
  rw [sum_add_distrib, sum_congr rfl e1, sum_add_distrib, e2, zero_add, add_right_comm, add_sub_cancel_right, add_comm,
    sum_sdiff hT]
  have e3 : ∀ i ∈ set.toFinset, checkShare (coins i) lambda links rho = ∑ k ∈ range n, ∑ j : Fin 4, rho[4 * k + j.val]! *
      (((coins i)[k]!).macs j.succ + lambda j • ((coins i)[k]!).macs 0 - links[k]! j • ((coins i)[k]!).key) :=
    fun i hi => by rw [checkShare, hl i (List.mem_toFinset.1 hi)]
  rw [sum_congr rfl e3, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a, b, c⟩ := hm k (mem_range.1 hk)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← smul_sum, ← smul_sum, a, b, c j, sub_smul, add_smul, mul_smul]

theorem offsets : Offsets := by
  intro H set T pairs coins n E mu Δ pool view lambda links rho pad x hn hT hs hl hm hp h0 across
  have m := macCheck H set T pairs coins n E mu Δ pool view lambda links rho pad hn hT hs hl hm fun i hi => (hp i hi).1
  dsimp only at m
  rw [← m, ← sum_sdiff hT, sum_congr rfl fun i hi => (hp i hi).2] at *
  rw [sum_add_distrib (s := set.toFinset \ T), sum_sub_distrib, sum_comm (s := set.toFinset \ T)]
  linear_combination h0

end Refine.Glaze
