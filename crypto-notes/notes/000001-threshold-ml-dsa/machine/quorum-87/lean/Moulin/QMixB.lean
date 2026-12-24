import Moulin.JBlocks
/-! The parts of an answer that one chunk reads, and that no other chunk reads. -/
namespace Threshold.Moulin.Blk
open Skel E2E E2E.RO Fields MM Spec Classical

/-- The parts of chunk n from b', all else from b. -/
def sel (n : Nat) (b b' : Big) : Big :=
  (fun m => if m.val / 64 = n then b'.1 m else b.1 m, fun m => if m.val / 8 = n then b'.2.1 m else b.2.1 m,
    fun m => if m.val / 16 = n then b'.2.2.1 m else b.2.2.1 m,
    fun m => if 64 * (15 * m.2.val + m.1.val / 256) + m.1.val % 256 / 4 = n then b'.2.2.2 m else b.2.2.2 m)
theorem ite_ite {α : Type} (c : Prop) [Decidable c] (x y : α) : (if c then (if c then x else y) else (if c then y else x)) = x := by
  by_cases h : c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
theorem sel_sel (n : Nat) (b b' : Big) : sel n (sel n b b') (sel n b' b) = b :=
  Prod.ext (funext fun m => ite_ite (m.val / 64 = n) (b.1 m) (b'.1 m)) (Prod.ext (funext fun m => ite_ite (m.val / 8 = n) (b.2.1 m) (b'.2.1 m))
    (Prod.ext (funext fun m => ite_ite (m.val / 16 = n) (b.2.2.1 m) (b'.2.2.1 m))
      (funext fun m => ite_ite (64 * (15 * m.2.val + m.1.val / 256) + m.1.val % 256 / 4 = n) (b.2.2.2 m) (b'.2.2.2 m))))
theorem byte_sel (n : Nat) (b b' : Big) (m : Nat) : (sel n b b').byte m = (if m / 64 = n then b' else b).byte m := by
  by_cases c : m / 64 = n
  · simp only [Big.byte, sel, if_pos c]
  · simp only [Big.byte, sel, if_neg c]
theorem bigP_sel (n : Nat) (b b' : Big) (m : Nat) : bigP (sel n b b') m = bigP (if m / 8 = n then b' else b) m := by
  by_cases c : m / 8 = n
  · simp only [bigP, sel, if_pos c]
  · simp only [bigP, sel, if_neg c]
theorem bigQ_sel (n : Nat) (b b' : Big) (m : Nat) : bigQ (sel n b b') m = bigQ (if m / 16 = n then b' else b) m := by
  by_cases c : m / 16 = n
  · simp only [bigQ, sel, if_pos c]
  · simp only [bigQ, sel, if_neg c]
theorem bigG_sel (n : Nat) (b b' : Big) (m k : Nat) :
    bigG (sel n b b') m k = bigG (if 64 * (15 * k + m / 256) + m % 256 / 4 = n then b' else b) m k := by
  by_cases c : 64 * (15 * k + m / 256) + m % 256 / 4 = n
  · simp only [bigG, sel, if_pos c]
  · simp only [bigG, sel, if_neg c]
theorem chunk_sel (u : Use) (n : Nat) (b b' : Big) (t : Nat) {j : Nat} (hj : j < 64) :
    chunkOf u (sel n b b') t j = chunkOf u (if 64 * t + j = n then b' else b) t j := by
  have pad : (tab 64 fun i => (sel n b b').byte (4096 * t + 64 * j + i)) =
      tab 64 fun i => (if 64 * t + j = n then b' else b).byte (4096 * t + 64 * j + i) :=
    List.map_congr_left fun i hi => by
      have := inR hi
      rw [byte_sel, show (4096 * t + 64 * j + i) / 64 = 64 * t + j by omega]
  cases u
  · simp only [chunkOf, pad]
  · simp only [chunkOf, pad]
    exact congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => by
      rw [bigP_sel, show (512 * t + 8 * j + i) / 8 = 64 * t + j by omega])
  · simp only [chunkOf, pad]
    exact congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => by
      rw [bigQ_sel, show (1024 * t + 16 * j + i) / 16 = 64 * t + j by omega])
  · simp only [chunkOf]
    refine congrArg yOf (congrArg List.flatten (List.map_congr_left fun i hi => ?_))
    have := inR hi
    rw [bigG_sel, show 64 * (15 * (t / 15) + (256 * (t % 15) + 4 * j + i) / 256) + (256 * (t % 15) + 4 * j + i) % 256 / 4 = 64 * t + j by omega]
theorem puts (x : XQ) : ∃ put : Big → Big → Big, (∀ b b', put (put b b') (put b' b) = b) ∧
    (∀ b b', (route x).2 (put b b') = (route x).2 b') ∧
    ∀ z, z ≠ x → (route z).1 = (route x).1 → ∀ b b', (route z).2 (put b b') = (route z).2 b := by
  rcases route_cases x with ⟨e, a⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a
  · refine ⟨fun _ b' => b', fun _ _ => rfl, fun _ _ => rfl, fun z hz h => absurd ?_ hz⟩
    rw [a] at h
    rcases route_cases z with ⟨e', a'⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a'
    · rw [a'] at h; rw [e, e', Pt.h.inj h]
    · rw [route_named hc ht hj] at h; cases h
    · rw [a'] at h; cases h
  · refine ⟨sel (64 * t + j), sel_sel _, fun b b' => ?_, fun z hz h b b' => ?_⟩
    · rw [route_named hc ht hj]
      show chunkOf (use c) (sel _ b b') t j = chunkOf (use c) b' t j
      rw [chunk_sel _ _ _ _ _ hj, if_pos rfl]
    · rw [route_named hc ht hj] at h
      rcases route_cases z with ⟨e', a'⟩ | ⟨c', t', j', hc', ht', hj', rfl⟩ | a'
      · rw [a'] at h; cases h
      · rw [route_named hc' ht' hj'] at h ⊢
        obtain rfl : c' = c := Pt.ro.inj h
        have ne : 64 * t' + j' ≠ 64 * t + j := fun e => hz (by rw [show t' = t by omega, show j' = j by omega])
        show chunkOf _ (sel _ b b') t' j' = chunkOf _ b t' j'
        rw [chunk_sel _ _ _ _ _ hj', if_neg ne]
      · rw [a'] at h; exact absurd (Pt.ro.inj h ▸ hc) (junk_not_wf z)
  · refine ⟨fun _ b' => b', fun _ _ => rfl, fun _ _ => rfl, fun z hz h => absurd ?_ hz⟩
    rw [a] at h
    rcases route_cases z with ⟨e', a'⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a'
    · rw [a'] at h; cases h
    · rw [route_named hc ht hj] at h; exact absurd (Pt.ro.inj h ▸ hc) (junk_not_wf x)
    · rw [a'] at h; exact junk_inj (Pt.ro.inj h)
end Threshold.Moulin.Blk
