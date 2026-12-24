import SeedEngine.Proof.Game.MidStruct
/-! Senders of places, and what a step of a view holds. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {j : G.H} {y : G.Spot}

namespace Wholes

theorem card_corrupt (ok : G.Ok) : #G.corrupt ≤ G.f := (card_le_card ok.within).trans G.plus.2.le

theorem honest_member (ok : G.Ok) {S : Finset G.H} (h : G.f + 1 ≤ #S) : ∃ l ∈ S, l ∉ G.corrupt := by
  by_contra c
  push Not at c
  have := (card_le_card (show S ⊆ G.corrupt from c)).trans (card_corrupt ok)
  omega

theorem owner_preparer (hP : P.Shape X) (hy : P.when y ≠ 0) (ho : P.owner y = some j) : j ∈ P.preparers := by
  by_cases hp : ∃ p, y = .prog p
  · obtain ⟨p, rfl⟩ := hp
    have hf := (hP.places p).1
    unfold Program.Fitted at hf
    simp only [Program.owner] at ho
    cases e : P.role p <;> simp only [e] at ho hf <;> first | (cases ho; exact hf.2) | cases ho
  · exact (hP.dealers j (dealer_of_when hy ho fun p e => hp ⟨p, e⟩)).1

theorem senders_sub (hP : P.Shape X) (y : G.Spot) : P.senders y ⊆ P.preparers := by
  cases y with
  | prog p =>
    have hf := (hP.places p).1
    unfold Program.Fitted at hf
    simp only [Program.senders]
    cases e : P.role p <;> simp only [e] at hf ⊢
    exacts [empty_subset _, empty_subset _, empty_subset _, by split_ifs; exacts [empty_subset _, hf.2.1.1],
      by split_ifs; exacts [empty_subset _, hf.2.1.1], hf.2.1.1, hf.2.1]
  | bundle b => exact Subset.rfl
  | coin b | opened c s => exact hP.narrow.1
  | level c i m => exact hP.wide.1
  | _ => exact empty_subset _

theorem honest_sender (ok : G.Ok) (hP : P.Shape X) (hy : P.when y ≠ 0) (ho : P.owner y = none) (hs : ¬ P.IsSum y)
    (np : ¬ P.Bundled y) :
    ∃ l ∈ P.senders y, l ∉ G.corrupt := by
  refine honest_member ok ?_
  cases y with
  | prog p =>
    have hf := (hP.places p).1
    unfold Program.Fitted at hf
    simp only [Program.when] at hy
    simp only [Program.owner] at ho
    cases e : P.role p with
    | idle => simp [e] at hy
    | input _ _ | note _ _ => simp [e] at ho
    | kept _ _ => rw [Pack.senders_plain np (.inl e)]; simp only [e] at hf; exact hf.2.1.2.1
    | opened _ _ _ => rw [Pack.senders_plain np (.inr ⟨_, e⟩)]; simp only [e] at hf; exact hf.2.1.2.1
    | loose _ _ _ => simp only [Program.senders, e] at hf ⊢; exact hf.2.1.2.1
    | sum S a w c b => exact absurd ⟨p, S, a, w, c, b, rfl, e⟩ hs
  | coin b | opened c s => exact hP.narrow.2
  | level c i m => have := hP.wide.2; show _ ≤ #P.wide; omega
  | bundle b => have := hP.preparers.2; show _ ≤ #P.preparers; omega
  | nbit _ _ _ | note _ _ | kbit _ _ _ | part _ _ => cases ho

/-- An honest preparer serves each place with no owner that is no sum. -/
theorem honest_server (ok : G.Ok) (hP : P.Shape X) (hy : P.when y ≠ 0) (ho : P.owner y = none) (hs : ¬ P.IsSum y) :
    ∃ l ∈ P.preparers, l ∉ G.corrupt ∧ Serves P l y := by
  by_cases np : P.Bundled y
  · obtain ⟨l, hl, hl'⟩ := honest_member ok (S := P.preparers) (by have := hP.preparers.2; omega)
    exact ⟨l, hl, hl', .inr np⟩
  · obtain ⟨l, hl, hl'⟩ := honest_sender ok hP hy ho hs np
    exact ⟨l, senders_sub hP y hl, hl', .inl hl⟩

theorem seen_length (v : G.View) : v.seen.length = v.len := by simp [View.seen, View.len]

theorem upto_seen (v : G.View) (r : ℕ) : (v.upto r).seen = v.seen.take r := by simp [View.upto, View.seen, List.map_take]

theorem upto_upto (v : G.View) {r k : ℕ} (h : r ≤ k) : (v.upto k).upto r = v.upto r := by
  simp [View.upto, List.take_take, min_eq_left h]

theorem upto_len (v : G.View) {r : ℕ} (h : r ≤ v.len) : (v.upto r).len = r := by
  simp only [View.upto, View.len, List.length_take] at *; omega

/-- What the step of round `r` holds. -/
theorem step_at {T : Tb G} {rid : G.Dg} {v : G.View} (w : Leads X T P rid v) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ v.len) :
    (∀ b, P.Linked → r = P.when (.coin b) → ∃ a, T (.coin rid b ((v.seen.step r).e (.coin b))) = some a ∧
      (v.seen.step r).opened = P.expand b a) ∧
    ∀ j, r = P.tied + 4 → j ∈ P.dealers →
      ∃ d, Grown T (v.upto (r - 1)).now j ((v.seen.step r).e.part j) (parts (P.layers j)) d ((v.seen.step r).z j) := by
  induction w with
  | base => simp at hr; omega
  | @step v e m a o z w lt rd c k t ih =>
    have hv : v.len = v.steps.length := rfl
    by_cases h : r ≤ v.len
    · have e1 : View.seen ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ =
          v.seen ++ [⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩] := by simp [View.seen]
      have e2 := Agree.append v.seen [⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩] r (by rw [seen_length]; exact h)
      have e3 : View.upto ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ (r - 1) = v.upto (r - 1) := by
        simp only [View.upto]; rw [List.take_append_of_le_length (by omega)]
      rw [e1, e2, e3]; exact ih h
    · obtain rfl : r = v.len + 1 := by simp at hr; omega
      have e2 : Seen.step (View.seen ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩) (v.len + 1) =
          ⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩ := by simp [Seen.step, View.seen, View.len]
      have e3 : View.upto ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ (v.len + 1 - 1) = v := by
        simp [View.upto, View.len]
      rw [e2, e3]
      refine ⟨fun b hl hb => ?_, fun j h4 hj => ?_⟩
      · simp only [Program.when, if_pos hl] at hb
        cases b
        · rw [if_pos ⟨hl, by simpa using hb⟩] at k; exact k
        · rw [if_neg (fun c => by simp at hb; omega), if_pos ⟨hl, by simpa using hb⟩] at k; exact k
      · have := t j
        rwa [if_pos ⟨h4, hj⟩] at this

end Wholes
end SeedEngine.Proof.Game
