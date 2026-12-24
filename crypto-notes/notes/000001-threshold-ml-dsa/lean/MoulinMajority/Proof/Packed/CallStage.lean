import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Proof.Packed.Plan
noncomputable section
namespace MoulinMajority.Packed.Call
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {P : Plan} {i : Party G} {γ γ' : ℕ → Broadcast G} {l : List (Broadcast G)} {n : ℕ}

def _root_.MoulinMajority.Packed.heardOf (l : List (Broadcast G)) : List (Got G) := l.map fun r => (r, r.list)
def replyOf (l : List (Broadcast G)) (n : ℕ) : Broadcast G := l.getD (n - 1) {}
theorem stage_cases (hs : Stages) (ok : Ok t) (P : Plan) (i : Party G) (l : List (Broadcast G)) : let p := (P.party t i).after (heardOf l)
    (l.length < 18 ∧ Goes t (replyOf l) l.length ∧ ∃ k, p = .send (sentAt t (replyOf l) i (l.length + 1)) k) ∨
    (18 ≤ l.length ∧ Goes t (replyOf l) 17 ∧ p = if i ∈ t.signers then .done (ended t (replyOf l)) else .fail) ∨
    (¬ Goes t (replyOf l) (min l.length 17) ∧ p = .fail) := by
  have h := hs G t ok P i ⟨t, l.reverse⟩ rfl
  have e₁ : (⟨t, l.reverse⟩ : Transcript G).gots = heardOf l := by simp [Transcript.gots, heardOf]
  have e₂ : (⟨t, l.reverse⟩ : Transcript G).reply = replyOf l := by funext n; simp [Transcript.reply, replyOf]
  simp only [e₁, e₂, List.length_reverse] at h
  by_cases go : Goes t (replyOf l) (min l.length 17)
  · rcases lt_or_ge l.length 18 with lt | ge
    · rw [min_eq_left (by omega)] at go; exact .inl ⟨lt, go, (h.1 lt go).1⟩
    · rw [min_eq_right (by omega)] at go; exact .inr (.inl ⟨ge, go, (h.2.1 ge go).1⟩)
  · exact .inr (.inr ⟨go, h.2.2 go⟩)
theorem stage_fly (hs : Stages) (ok : Ok t) {s k} (e : (P.party t i).after (heardOf l) = .send s k) :
    l.length < 18 ∧ Goes t (replyOf l) l.length ∧ s = sentAt t (replyOf l) i (l.length + 1) := by
  rcases stage_cases hs ok P i l with ⟨a, b, k', c⟩ | ⟨-, -, c⟩ | ⟨-, c⟩ <;> rw [e] at c
  · exact ⟨a, b, (PartySteps.send.inj c).1⟩
  · split_ifs at c
  · cases c
theorem sentAt_spread (h : n ≤ 18) : (sentAt t γ i n).spread = false := by interval_cases n <;> rfl
theorem goes_short (h : n ≤ 2) : Goes t γ n := fun e he => by
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  all_goals trivial
theorem replyOf_append {r : Broadcast G} (h : n ≤ l.length) (h1 : 1 ≤ l.length) : replyOf (l ++ [r]) n = replyOf l n :=
  List.getD_append _ _ _ _ (by omega)
theorem lock_done (hs : Stages) (ok : Ok t) {s k} (e : (P.party t i).after (heardOf l) = .send s k) (len : l.length = 17)
    (hi : i ∈ t.signers) (r : Broadcast G) : k r r.list = .done (ended t (replyOf l)) := by
  have a : (P.party t i).after (heardOf (l ++ [r])) = k r r.list := by
    rw [heardOf, List.map_append, PartySteps.after_append, show l.map _ = heardOf l from rfl, e]; exact PartySteps.after_nil _
  have same (m : ℕ) (h : m ≤ 17) := replyOf_append (l := l) (r := r) (len ▸ h) (by omega)
  rcases stage_cases hs ok P i (l ++ [r]) with ⟨b, -⟩ | ⟨-, -, c⟩ | ⟨b, c⟩
  · simp [len] at b
  · rw [← a, c, if_pos hi, ended_congr (same 3 (by omega)) (same 7 (by omega)) (same 11 (by omega))]
  · rw [List.length_append, len] at b
    exact (b ((goes_congr same).2 (len ▸ (stage_fly hs ok e).2.1))).elim
end MoulinMajority.Packed.Call
