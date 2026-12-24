import MoulinMajority.Witness.Runs.First2
import MoulinMajority.Witness.Runs.WalkMake
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

def ProgramSure (t : Task G) (o : Party G → PartyState G) : Prop := ∀ r : Broadcast G,
  (∀ n < t.plan.signs, (r.sum n).1 = Find.totals t o false n ^ 2 ∧ Find.totals t o false n ≠ 0) →
    Find.Sure (Find.totals t o) (t.plan.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • cell false n) (candidateOf t r))

theorem first_new (planned : Planned) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅)
    (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hgood : ProgramSure t (own' t T δ))
    (hk : t.slots = 0 := by first | rfl | assumption) : ∃ N κ, 1 < N ∧ N ≤ 30 ∧ (∀ j ∈ t.parties, after t j (L t T δ r N) = .done κ) ∧
      ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (L t T δ r n) ≠ .done κ' := by
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  have hF : t.plan.Fits t := planned G hG t ht hk
  have hdone : ∃ κ, after t i₀ (L t T δ r 30) = .done κ := by
    have hA : Find.Agree t (own' t T δ) := agree_ownOf t T (dithOf t δ)
    have hR : Find.Replies t (own' t T δ) (L t T δ r 30) := replies_true t (own' t T δ) r (N := 30) fun _ => haud
    have hlen : (L t T δ r 30).length = 30 := L_length t T δ r 30
    unfold after
    generalize L t T δ r 30 = l at hR hlen
    have hw : Find.Walks (fun _ _ => True) (t.plan.party t i₀) l := walk_new planned hG ht hn hA hR hi₀ hb hgood
    have hnf := Find.after_ne_fail _ _ hw
    have hd := Depth.after_not_fly (depth_member t i₀ t.plan hF) (l.map fun r => (r, r.list)) (by simp [hlen])
    cases h : (t.plan.party t i₀).after (l.map fun r => (r, r.list)) with
    | done κ => exact ⟨κ, rfl⟩
    | fail => exact absurd h hnf
    | send m k => exact absurd h (hd m k)
    | ask x _ => exact x.elim
  have hex : ∃ n, ∃ κ, after t i₀ (L t T δ r n) = .done κ := ⟨30, hdone⟩
  obtain ⟨κ, hκ⟩ := Nat.find_spec hex
  have hsame : ∀ n j, shape (after t j (L t T δ r n)) = shape (after t i₀ (L t T δ r n)) := by
    intro n j; simp only [after, shape_after, same_member t j i₀ t.plan]
  have h1 : 1 < Nat.find hex := by
    by_contra h
    have hd₀ := hκ
    interval_cases (Nat.find hex)
    · obtain ⟨k, hk⟩ := after_zero t T δ r i₀; rw [hk] at hd₀; cases hd₀
    · obtain ⟨k, hk⟩ := after_one t T δ r i₀; rw [hk] at hd₀; cases hd₀
  refine ⟨Nat.find hex, κ, h1, Nat.find_min' hex hdone, fun j _ => ?_, fun n hn j _ κ' h => ?_⟩
  · have := hsame (Nat.find hex) j; rw [hκ] at this; exact shape_eq_done this
  · have := hsame n j; rw [h] at this
    exact Nat.find_min hex hn ⟨κ', (shape_eq_done this.symm)⟩

theorem make_ok : (Task.keygen 0 : Task (trio 1)).Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show ((trio 1).members 0).Nonempty; rw [trio_on_zero]; exact univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩
  · show (trio 1).threshold 0 ≤ #((trio 1).members 0); rw [trio_on_zero]; exact (Finset.card_fin 3).symm.le

theorem make_early (planned : Planned) (t : Task (trio 1)) (htm : t = .keygen 0) (T : Table (trio 1)) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast (trio 1)) (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hnonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (haud : (r 2).audited = ∅)
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hgood : ProgramSure t (own' t T δ)) :
    ∃ N κ, KeyEarly T δ r N fun _ => κ := by
  have ht : t.Ok := htm ▸ make_ok
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨N, κ, h1, -, hd, hmin⟩ := first_new planned (trio_ok 1) t ht hn T δ r
    (by rw [haud, htr]; exact ⟨rfl, empty_subset _⟩) hb hgood
  subst htm
  have hu : ∀ j : Party (trio 1), j ∈ (Task.keygen 0 : Task (trio 1)).parties := fun j => by
    rw [show (Task.keygen 0 : Task (trio 1)).parties = univ from trio_on_zero]; exact mem_univ _
  exact ⟨N, κ, KeyEarly.of hδ h1 (fun j => hd j (hu j)) (fun n hn j κ' => hmin n hn j (hu j) κ') hnonce⟩
end MoulinMajority.Witness
