import Refine.MoulinMajorityFull.Proof.PackedSumsNat
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed

theorem filter_div_enum {w : ℕ} (hw : 0 < w) (P : ℕ → Prop) [DecidablePred P] (c : ℕ) :
    (List.range c).filter (fun n => P (n / w)) =
      ((List.range (Check.ceilDiv c w)).filter P).flatMap (fun g => (List.range (servedN w c g)).map (g * w + ·)) := by
  have hsv : ∀ g r, r < servedN w c g ↔ r < w ∧ g * w + r < c := by
    intro g r; unfold servedN; split_ifs <;> omega
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?h1 ?h2 ?hp
  case hp =>
    apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) ?_).2
    · intro n
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨hn, hp⟩
        refine ⟨n / w, ⟨?_, hp⟩, n % w, (hsv _ _).2 ⟨Nat.mod_lt _ hw, by rw [Nat.div_add_mod']; exact hn⟩, by rw [Nat.div_add_mod']⟩
        rw [per_def, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw, Nat.add_mul, one_mul]
        have := Nat.div_mul_le_self n w; omega
      · rintro ⟨g, ⟨_, hp⟩, r, hr, rfl⟩
        have := (hsv _ _).1 hr
        refine ⟨this.2, ?_⟩
        rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt this.1, zero_add]
    · apply List.nodup_flatMap.2
      refine ⟨fun g _ => (List.nodup_range).map (fun a b h => by omega), ?_⟩
      apply ((List.nodup_range).filter _).pairwise_of_forall_ne
      intro a ha b hb hab
      simp only [List.disjoint_left, List.mem_map, List.mem_range]
      rintro x ⟨r, hr, rfl⟩ ⟨r', hr', e⟩
      have h1 := ((hsv _ _).1 hr).1; have h2 := ((hsv _ _).1 hr').1
      have : a = b := by
        have ea : (a * w + r) / w = a := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h1, zero_add]
        have eb : (b * w + r') / w = b := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h2, zero_add]
        rw [← ea, ← eb, e]
      exact hab this
  case h1 => exact (List.pairwise_lt_range (n := c)).filter _
  case h2 =>
    apply List.pairwise_flatMap.2
    refine ⟨fun g _ => ?_, ?_⟩
    · exact List.pairwise_map.2 ((List.pairwise_lt_range).imp (fun h => by omega))
    · apply ((List.pairwise_lt_range).filter _).imp
      intro a b hab x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨r, hr, rfl⟩ := hx; obtain ⟨r', hr', rfl⟩ := hy
      have h1 := ((hsv _ _).1 hr).1
      have : (a + 1) * w ≤ b * w := Nat.mul_le_mul_right _ hab
      rw [Nat.add_mul, one_mul] at this; omega
end Refine.MoulinMajorityFull.Packed
