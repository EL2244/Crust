import MoulinMajority.Proof.Packed.FindAny
import MoulinMajority.Witness.Packed.Build
open Common
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair}

theorem build_reply2 {n : ℕ} (hn : 2 ≤ n) (j : Party G) :
    t.receives 1 0 ((build t r T δ n).2 j).received = t.receives 1 0 ((build t r T δ 2).2 j).received := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    show t.receives 1 0 (t.receives (n + 1 - 1) _ _) = _
    rw [Nat.add_sub_cancel, Find.hands_later hn, ih]

theorem dealSent_keys {i : Party G} {o o' : PartyState G} (h : o.streams = o'.streams) : (Find.dealSent t i).body o = (Find.dealSent t i).body o' := by
  obtain ⟨k, hd, dd⟩ := o; obtain ⟨k', hd', dd'⟩ := o'
  cases h
  simp only [Find.dealSent]
  split <;> rfl

theorem said_two (ht : Ok t) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (i : Party G) : said t γ o 2 i = (Find.dealSent t i).body (o i) := by
  simp only [said, sentAt_two, Find.dealSent, if_neg ht.packed]

def crewOf (t : Task G) (r : ℕ → Broadcast G) (T₀ : Table G) (δ : Party G → ℕ → Pair) : SessionView G :=
  ⟨t, t.plan, fun j => (⟨fun _ => none, (oOf t r T₀ δ j).received, ∅⟩, δ j)⟩
theorem crewOf_keyed (T₀ : Table G) : (crewOf t r T₀ δ).Keyed t.parties t.parties := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem keys_honest {j : Party G} (hj : j ∉ G.corrupt) (T' : Table G) :
    (own₀ T' δ j).streams = ((crewOf t r T δ).holds T' j).streams := by
  funext i
  by_cases hi : i ∈ G.corrupt <;> simp [own₀, honestT, SessionView.holds, crewOf, hi, hj]

theorem due_two (ht : Ok t) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (b : Bool) (j : Party G) :
    due t γ o 2 b j = outputs t fun i => ((Find.dealSent t i).body (o i)).deal b j := by
  simp only [due, RoundLog.gives, if_true, said_two ht]
theorem reply2_of (ht : Ok t) {T' : Table G}
    (h : ∀ i ∈ t.parties, (Find.dealSent t i).body (own₀ T δ i) = (Find.dealSent t i).body (own₀ T' δ i))
    (j : Party G) : t.receives 1 0 (oOf t r T δ j).received = t.receives 1 0 (oOf t r T' δ j).received := by
  have stage (U : Table G) : t.receives 1 0 (oOf t r U δ j).received = t.receives 1 0 fun b i =>
      if i = j then outputs t (fun i => ((Find.dealSent t i).body (own₀ U δ i)).deal b j) else 0 := by
    rw [oOf, build_reply2 (show 2 ≤ 17 by omega)]
    show t.receives 1 0 (t.receives 1 ((build t r U δ 1).2 j).received _) = _
    rw [show ((build t r U δ 1).2 j).received = 0 from Task.hands_zero t _ _, Find.hands_hands]
    congr 1; funext b i; split_ifs
    · rw [due_two ht]
      congr 1; funext i'
      rw [dealSent_keys (build_keys t r U δ 1 i')]
    · rfl
  rw [stage, stage]
  congr 1; funext b i; split_ifs
  · funext n; simp only [outputs]; exact sum_congr rfl fun i' hi' => by rw [h i' hi']
  · rfl

variable (t)
def rAud : ℕ → Broadcast G := fun n => if n = 3 then { audited := range t.audits } else {}
theorem rAud_ok : #((rAud t) 3).audited = t.audits ∧ ((rAud t) 3).audited ⊆ range t.candidates := by
  refine ⟨by simp [rAud], fun x hx => ?_⟩
  simp only [rAud, if_true, mem_range] at hx ⊢
  unfold Task.candidates; omega
end MoulinMajority.Packed.Wit
