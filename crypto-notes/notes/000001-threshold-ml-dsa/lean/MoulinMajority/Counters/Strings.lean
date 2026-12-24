import MoulinMajority.Sealed.OnBytes.Chosen.Game
import MoulinMajority.Proof.ByteEncode
/-! # The strings of corrupt machines are found under the cap of the search -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Common
variable {G : Setup}

/-- **Strings.** The string of a corrupt machine holds the least counter, among all numbers, at which it is the key of no honest member. -/
theorem Site.strings_least (T : Site) (hG : G.Ok) (pk : Party G → Bytes) (j : Party G) (hj : j ∈ G.corrupt) :
    ∃ k, IsLeast {k | ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ le 784 (G.point j) ++ le 784 k} k ∧ T.strings pk j = le 784 (G.point j) ++ le 784 k := by
  unfold Site.strings
  simp only [if_pos hj]
  cases e : (List.range 129).find? fun k => ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ le 784 (G.point j) ++ le 784 k with
  | some k =>
    obtain ⟨y, -, l⟩ := List.find?_range_eq_some.1 e
    refine ⟨k, ⟨of_decide_eq_true y, fun b hb => not_lt.1 fun u => ?_⟩, rfl⟩
    have := l b u
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hb
  | none =>
    exfalso
    have all : ∀ k : ℕ, ∃ i, k ∈ range 129 → i ∈ G.members T.home ∧ pk i = le 784 (G.point j) ++ le 784 k := fun k => by
      by_cases hk : k < 129
      · have := List.find?_eq_none.1 e k (List.mem_range.2 hk)
        rw [decide_eq_true_eq] at this
        push Not at this
        obtain ⟨i, m, u⟩ := this
        exact ⟨i, fun _ => ⟨(mem_sdiff.1 m).1, u⟩⟩
      · exact ⟨j, fun m => absurd (mem_range.1 m) hk⟩
    choose f hf using all
    have big := card_le_card_of_injOn (s := range 129) (t := G.members T.home) f (fun k m => (hf k m).1) fun a ha b hb u => by
      have e := List.append_cancel_left ((hf a ha).2.symm.trans (u ▸ (hf b hb).2))
      have ha : a < 129 := mem_range.1 ha
      have hb : b < 129 := mem_range.1 hb
      have lt : 129 < 256 ^ 784 := by decide +kernel
      exact Byte.le_inj (ha.trans lt) (hb.trans lt) e
    have small : #(G.members T.home) ≤ 128 :=
      (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 _).1.injOn).trans (by simp)
    rw [card_range] at big
    omega
end MoulinMajority.Sealed.OnBytes.Chosen.Making
