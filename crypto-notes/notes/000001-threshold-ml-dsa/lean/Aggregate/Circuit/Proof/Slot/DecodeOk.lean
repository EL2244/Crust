import Aggregate.Circuit.Proof.Slot.Decode
import Aggregate.Circuit.Statement.SlotMeaning

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ

theorem xorR_unique (f : ℕ → Bool) : ∀ n, (∀ a < n, ∀ b < n, f a = true → f b = true → a = b) →
    xorR f n = decide (∃ k < n, f k = true)
  | 0, _ => by simp [xorR]
  | n + 1, h => by
      rw [xorR_succ, xorR_unique f n (fun a ha b hb => h a (by omega) b (by omega))]
      by_cases hn : f n = true
      · have hno : ¬ ∃ k < n, f k = true := by
          rintro ⟨k, hk, hfk⟩
          have := h k (by omega) n (by omega) hfk hn
          omega
        have hyes : ∃ k < n + 1, f k = true := ⟨n, by omega, hn⟩
        simp only [hno, hyes, decide_false, decide_true, hn, Bool.false_xor]
      · simp only [Bool.not_eq_true] at hn
        rw [hn, Bool.xor_false]
        congr 1
        apply propext
        constructor
        · rintro ⟨k, hk, h1⟩
          exact ⟨k, by omega, h1⟩
        · rintro ⟨k, hk, h1⟩
          refine ⟨k, ?_, h1⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | h2
          · exact h2
          · subst h2; rw [hn] at h1; exact absurd h1 (by simp)

theorem posOf_lt (z : ℕ → W) (t : ℕ) : posOf z t < 256 := by
  unfold posOf
  rw [Fin.sum_univ_eq_sum_range (fun i => if (z (240 + i)).getLsbD t = true then 2 ^ i else 0) 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_pow, zero_add]
  have b0 := Bool.toNat_le ((z (240 + 0)).getLsbD t)
  have b1 := Bool.toNat_le ((z (240 + 1)).getLsbD t)
  have b2 := Bool.toNat_le ((z (240 + 2)).getLsbD t)
  have b3 := Bool.toNat_le ((z (240 + 3)).getLsbD t)
  have b4 := Bool.toNat_le ((z (240 + 4)).getLsbD t)
  have b5 := Bool.toNat_le ((z (240 + 5)).getLsbD t)
  have b6 := Bool.toNat_le ((z (240 + 6)).getLsbD t)
  have b7 := Bool.toNat_le ((z (240 + 7)).getLsbD t)
  simp only [Nat.reducePow] at *
  omega

theorem pairsOf_nodup (c : Fin 256 → ℤ) : (pairsOf c).Nodup := by
  unfold pairsOf pairs
  rw [Multiset.nodup_add]
  refine ⟨Multiset.Nodup.map (fun a b h => by simpa using h) (Finset.nodup _),
    Multiset.Nodup.map (fun a b h => by simpa using h) (Finset.nodup _), ?_⟩
  refine Multiset.disjoint_left.2 fun {x} hx hy => ?_
  rw [Multiset.mem_map] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, hb⟩ := hy
  simp at hb

theorem decode_ok (z : ℕ → W) (c : Fin 256 → ℤ) (h : ∀ x ∈ decodeAnds, x.Ok z)
    (hp : outPairs sL.proj z = pairsOf c) (n : Fin 256) :
    posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1) := by
  have hL : ∀ x ∈ decodeList, x.Ok z := by rw [← decodeAnds_eq]; exact h
  let g : Fin 49 → Fin 256 × Bool := fun e => (Fin.ofNat 256 (posOf z e), pb z 8 e)
  have hso : sL.proj.sibOut = 240 := rfl
  have hg : outPairs sL.proj z = (Finset.univ : Finset (Fin 49)).val.map g := by
    unfold outPairs; rw [hso]; rfl
  have hinj : ∀ a b : Fin 49, g a = g b → a = b := by
    have hnd := pairsOf_nodup c
    rw [← hp, hg] at hnd
    intro a b hab
    exact (Multiset.nodup_map_iff_inj_on (Finset.univ.nodup)).1 hnd a (by simp) b
      (by simp) hab
  have hofn : ∀ t, posOf z t = n.val ↔ Fin.ofNat 256 (posOf z t) = n := by
    intro t
    constructor
    · intro e; apply Fin.ext; simp [Fin.ofNat, e, Nat.mod_eq_of_lt n.isLt]
    · intro e; have := congrArg Fin.val e; simp [Fin.ofNat, Nat.mod_eq_of_lt (posOf_lt z t)] at this; exact this
  have key : ∀ sg < 2, (z (cBase + n.val / 16)).getLsbD (4 * (n.val % 16) + 2 + sg) =
      decide ((n, decide (sg = 1)) ∈ pairsOf c) := by
    intro sg hsg
    rw [decode_xor z hL n.val n.isLt sg hsg, xorR_unique _ 49 ?_]
    · congr 1
      apply propext
      rw [← hp, hg, Multiset.mem_map]
      constructor
      · rintro ⟨k, hk, hk2⟩
        simp only [decide_eq_true_eq] at hk2
        refine ⟨⟨k, hk⟩, by simp, ?_⟩
        simp only [g, Prod.mk.injEq]
        exact ⟨(hofn k).1 hk2.1, hk2.2⟩
      · rintro ⟨e, -, he⟩
        simp only [g, Prod.mk.injEq] at he
        exact ⟨e.val, e.isLt, by simp only [decide_eq_true_eq]; exact ⟨(hofn e).2 he.1, he.2⟩⟩
    · intro a ha b hb h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      have := hinj ⟨a, ha⟩ ⟨b, hb⟩ (by
        simp only [g, Prod.mk.injEq]
        exact ⟨by rw [(hofn a).1 h1.1, (hofn b).1 h2.1], by rw [h1.2, h2.2]⟩)
      exact congrArg Fin.val this
  have m := mem_pairs (fun n => decide (c n = 1)) (fun n => decide (c n = -1)) n
  refine ⟨?_, ?_⟩
  · have := key 0 (by norm_num)
    rw [Nat.add_zero, show decide ((0 : ℕ) = 1) = false from rfl] at this
    unfold posBit
    rw [this]
    unfold pairsOf
    rw [decide_eq_decide]
    exact m.1.trans decide_eq_true_iff
  · have := key 1 (by norm_num)
    rw [show decide ((1 : ℕ) = 1) = true from rfl] at this
    unfold negBit
    rw [show 4 * (n.val % 16) + 3 = 4 * (n.val % 16) + 2 + 1 by ring, this]
    unfold pairsOf
    rw [decide_eq_decide]
    exact m.2.trans decide_eq_true_iff

end Aggregate.Circuit.Rounds.Circ.Slot
