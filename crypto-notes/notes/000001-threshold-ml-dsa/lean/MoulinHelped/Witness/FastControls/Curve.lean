import MoulinMajority.Proof.Packed.AlgFit
import MoulinHelped.Witness.Specs.CtlSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Classical Finset

variable {G : Setup}

theorem curve_at_zero {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  simp [curve, Finset.sum_range_succ']

theorem curve_free {s : Finset (Party G)} {f : ℕ} (hx : Set.InjOn G.point s) (h1 : ∀ j ∈ s, 1 ≤ G.point j)
    (h128 : ∀ j ∈ s, G.point j ≤ 128) (hs : #s ≤ f) (v : Party G → Vals) (y : Vals) :
    ∃ c : ℕ → Vals, c 0 = y ∧ ∀ j ∈ s, v j = curve f c (G.point j) := by
  let x : Option (Party G) → ℕ := fun o => o.elim 0 G.point
  let S : Finset (Option (Party G)) := insert none (s.map Function.Embedding.some)
  let w : Option (Party G) → Vals := fun o => o.elim y v
  have hxS : Set.InjOn x S := by
    intro a ha b hb e
    simp only [S, coe_insert, Set.mem_insert_iff, coe_map, Set.mem_image, mem_coe, Function.Embedding.some_apply] at ha hb
    rcases ha with rfl | ⟨a, ha, rfl⟩ <;> rcases hb with rfl | ⟨b, hb, rfl⟩
    · rfl
    · exact absurd e (by simp [x]; have := h1 b hb; omega)
    · exact absurd e (by simp [x]; have := h1 a ha; omega)
    · exact congrArg some (hx ha hb e)
  have h128S : ∀ a ∈ S, x a ≤ 128 := by
    intro a ha
    simp only [S, mem_insert, mem_map, Function.Embedding.some_apply] at ha
    rcases ha with rfl | ⟨a, ha, rfl⟩
    · simp [x]
    · exact h128 a ha
  have hcard : #S - 1 ≤ f := by
    have := card_insert_le none (s.map Function.Embedding.some)
    rw [card_map] at this
    show #(insert none (s.map Function.Embedding.some)) - 1 ≤ f
    omega
  obtain ⟨c, hc⟩ := (deg_through (x := x) (s := S) w).mono hcard
  refine ⟨c, ?_, fun j hj => ?_⟩
  · rw [← curve_at_zero f c, ← hc 0]
    exact through_at hxS h128S w (a := none) (mem_insert_self _ _)
  · rw [← hc]
    exact (through_at hxS h128S w (a := some j) (by simp [S, hj])).symm

theorem curve_honest_card {s : Finset (Party G)} {f : ℕ} (hs : #s ≤ 2 * f) (hC : f ≤ #(s ∩ G.corrupt)) : #(s \ G.corrupt) ≤ f := by
  have := card_sdiff_add_card_inter s G.corrupt
  omega
theorem curve_honest_many {s : Finset (Party G)} {f : ℕ} (hs : 2 * f + 1 ≤ #s) (hC : #(s ∩ G.corrupt) ≤ f) : f + 1 ≤ #(s \ G.corrupt) := by
  have := card_sdiff_add_card_inter s G.corrupt
  omega

theorem fewSeats : FewSeats := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext G ρ; simp [leastF, Setup.minBatch]
  · intro G ρ h; simp only [leastF, if_true]; omega
  · intro G s f v hx hp hs hC y
    exact curve_free (hx.mono sdiff_subset) (fun j _ => (hp j).1) (fun j _ => (hp j).2) (curve_honest_card hs hC) v y
  · intro G s f hx hp hs hC c c' h
    exact curve_unique (hx.mono sdiff_subset) (fun j _ => hp j) (curve_honest_many hs hC) h 0 (Nat.zero_le _)

def curve_two : Setup := ⟨4, 1, 1, 1, 1, 1, {0, 1}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩

theorem curve_two_on (ρ : ℕ) (j : Party curve_two) : j ∈ curve_two.members ρ ↔ ρ = 0 := by
  simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and]
  show 0 = ρ ↔ ρ = 0
  exact eq_comm
theorem curve_two_on0 : curve_two.members 0 = univ := by ext j; simp [curve_two_on]

theorem tooMany : TooMany := by
  refine ⟨?_, ⟨curve_two, ?_, ?_⟩, ?_, ?_⟩
  · funext G; simp [okF, Setup.Ok]
  · refine ⟨fun j => ⟨by simp [curve_two], by simp [curve_two]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
    · intro a _ b _ h; simpa [curve_two] using h
    · simp only [if_true]
      exact (card_le_card inter_subset_right).trans (by simp [curve_two])
    · by_cases h : ρ = 0
      · subst h; right; rw [curve_two_on0, Finset.card_univ, Fintype.card_fin]; simp [curve_two, Setup.minBatch]
      · left; ext j; simp [curve_two_on, h]
  · intro h
    have := (h.2 0).2.1
    rw [curve_two_on0, univ_inter] at this
    simp [curve_two] at this
  · intro G ρ hG hC c c' h
    have hx : Set.InjOn G.point (↑(G.members ρ ∩ G.corrupt) : Set (Party G)) := ((hG.2 ρ).1.injOn).mono (coe_subset.2 inter_subset_left)
    exact curve_unique hx (fun j _ => (hG.1 j).2) hC h 0 (Nat.zero_le _)
  · intro G ρ hG
    have hx : Set.InjOn G.point (↑(G.members ρ ∩ G.corrupt) : Set (Party G)) := ((hG.2 ρ).1.injOn).mono (coe_subset.2 inter_subset_left)
    obtain ⟨c, h0, hc⟩ := curve_free hx (fun j _ => (hG.1 j).1) (fun j _ => (hG.1 j).2) (hG.2 ρ).2.1 0 (fun _ => (1, 1))
    refine ⟨c, fun e => ?_, fun j hj => (hc j hj).symm⟩
    have := congrFun (h0.symm.trans e) 0
    simp at this
end MoulinHelped.Fast.Ablation
