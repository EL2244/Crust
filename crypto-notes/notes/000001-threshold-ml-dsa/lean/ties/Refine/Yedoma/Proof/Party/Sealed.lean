import Refine.Yedoma.Proof.Party.Returns
import Refine.Yedoma.Proof.Sets
/-! # The sealed form at a holder -/
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Rust yedoma

/-- A set of n holders among the first n is the set of all. -/
theorem all_of_card {U : U32} {n : ℕ} (hn : n ≤ 31) (small : ∀ j, U.val.testBit j → j < n) (c : card U = n) : U = word32 (2 ^ n - 1) := by
  have a : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hn
  have sub : (listed U).toFinset ⊆ Finset.range n := fun j hj => Finset.mem_range.2 (small j (mem_listed.1 (List.mem_toFinset.1 hj)).2)
  have e := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup (listed_nodup U), Finset.card_range]; exact c.ge)
  refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => ?_)
  rw [word32_val (by omega), Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨small j, fun h => (mem_listed.1 (List.mem_toFinset.1 (e ▸ Finset.mem_range.2 h))).2⟩

theorem sealedHolder : SealedHolder := by
  intro X h F
  refine ⟨F.2.2.1.2.2.2, fun x a e => ⟨?_, ?_⟩⟩
  · rintro b out rfl ok sealed
    simp only [Ask.move, Holder.join] at e
    split at e
    swap
    · cases e; cases ok
    split at e
    · cases e; cases ok
    next q o places ad =>
    obtain ⟨⟨h1, h2, g⟩, -, adm, -, -, sets, -⟩ := admit_all ad
    obtain ⟨v, -, -, kn, -⟩ := fixed_facts F
    refine ⟨q, o, h1, h2, (g sealed).imp_left (all_of_card v.sizes.2.2.2.2.2 fun j hj => ?_)⟩
    have bit : q.preparers.val.testBit j := by
      unfold guardsOf at hj
      split at hj
      · exact hj
      · rw [← sets.2.1, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.2
    have j32 : j < 32 := by
      by_contra big
      rw [Nat.testBit_lt_two_pow (q.preparers.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using big)))] at bit
      cases bit
    exact kn ▸ adm.1.2.2.2.2.1 j (Finset.mem_union_left _ (by simpa [SeedEngine.members, j32] using bit))
  by_cases x1 : ∃ fresh b, x = .salt fresh b
  · obtain ⟨fresh, b, rfl⟩ := x1
    cases e
    obtain ⟨w, eo, s⟩ | ⟨s, k, n, eo, st⟩ := draw_cases h fresh (bytes b.val)
    · rw [eo]; exact ⟨(Prod.mk.inj (Prod.mk.inj s.2.1).2).1, (Prod.mk.inj s.2.1).1⟩
    · rw [eo, (Prod.mk.inj st.2.1).1]
      refine ⟨(Prod.mk.inj (Prod.mk.inj st.2.1).2).1, ?_⟩
      unfold Holder.nextSalt at n
      split at n
      · obtain ⟨y, ey, z, ez, rfl, -, eb⟩ := sealedSalt_ok n
        have ey : h.keys.«seal» = some y := ey
        exact ⟨by simp [countOf, ey, ez], fun _ e => Option.mem_unique e ey ▸ eb⟩
      · next plain =>
        split at n <;> cases n
        have : h.keys.«seal» = none := by simpa using plain
        simp [countOf, this]
  by_cases x2 : ∃ l, x = .admits l
  · obtain ⟨l, rfl⟩ := x2
    cases e; exact ⟨rfl, rfl⟩
  have s : (a.2.keys, a.2.guards, a.2.last) = (h.keys, h.guards, h.last) :=
    (((move_gains e).resolve_left x1).resolve_left x2).elim (·.2.1) fun ⟨_, _, _, _, g⟩ => g.2.1
  cases x with
  | salt fresh b => exact absurd ⟨_, _, rfl⟩ x1
  | admits l => exact absurd ⟨_, rfl⟩ x2
  | _ => exact ⟨(Prod.mk.inj (Prod.mk.inj s).2).1, (Prod.mk.inj s).1⟩

end Refine.Yedoma.PartyProof
