import MoulinHelped.Witness.Runs.CalmOf
import MoulinHelped.Witness.Runs.HandsAll
import MoulinHelped.Witness.Runs.OwnAt
open Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def Blank (m : Outgoing G (PartyState G)) : Prop := ∀ o j, (m.body o).entry j = 0

theorem every_blank_hand (P : Plan) (i : Party G) (hnew : t.receivers ≠ ∅) : Every Blank (P.party t i) := by
  unfold Plan.party
  refine Every.bind' (Every.flight fun _ _ => rfl) fun _ => ?_
  rw [if_neg (not_not.2 (Task.plain_of_new hnew))]
  refine Every.bind' (Every.flight fun _ _ => rfl) fun _ => ?_
  rw [if_neg hnew]
  exact Every.bind' (Every.flight fun _ _ => rfl) fun _ => trivial

theorem calmS_of_first (hnew : t.receivers ≠ ∅) {N : ℕ} (κ : Party G → PrepResult G)
    (hd : ∀ j ∈ t.parties ∪ t.receivers, after t j (L t T δ r N) = .done (κ j))
    (hmin : ∀ n < N, ∀ j ∈ t.parties ∪ t.receivers, ∀ κ', after t j (L t T δ r n) ≠ .done κ') :
    CalmS t T δ r (t.parties ∪ t.receivers) N := by
  have hk : t.slots = 0 := Task.plain_of_new hnew
  have hev : ∀ n i m k, after t i (L t T δ r n) = .send m k → Calm1 (t.parties ∪ t.receivers) m ∧ Blank m := by
    intro n i m k h
    have h1 := Every.after (every_member t i t.plan) ((L t T δ r n).map fun r => (r, r.list))
    have h2 := Every.after (every_blank_hand t t.plan i hnew) ((L t T δ r n).map fun r => (r, r.list))
    simp only [after] at h; rw [h] at h1 h2; exact ⟨h1.1, h2.1⟩
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hi' hj' => ?_, fun n hn i hi m k hm j => ?_⟩
  · obtain ⟨m, k, h⟩ := after_fly_of t T δ r hn (hd j hj) (hmin n hn j hj)
    exact ⟨m, k, h, (hev n j m k h).1.1, fun i hi _ => (hev n j m k h).1.2.1 hi⟩
  · have hs := congrArg shape hi'
    have hs' := congrArg shape hj'
    simp only [after, shape_after, same_member t i j t.plan] at hs
    simp only [after, shape_after] at hs'
    rw [hs'] at hs
    simp only [shape, PartySteps.send.injEq] at hs
    exact (congrArg Outgoing.echo hs.1).symm
  · rw [(hev n i m k hm).2 _ j]
    have h0 : ∀ x, (nextBody t (own' t T δ) (L t T δ r n) i).entry x = 0 := by
      simp only [nextBody, hm]; exact fun x => (hev n i m k hm).2 _ x
    simp [V, honest, formReply, h0]

theorem HandEarly.of {key : KeyInfo} {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)} {N : ℕ}
    {κ : Party (trio 2) → PrepResult (trio 2)} (dith : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (long : 1 < N) (done : ∀ j, after (th key) j (L (th key) T δ r N) = .done (κ j))
    (first : ∀ n < N, ∀ j κ', after (th key) j (L (th key) T δ r n) ≠ .done κ')
    (nonce : ∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) : HandEarly key T δ r N κ := by
  have hne : (th key).receivers ≠ ∅ := by show (trio 2).members 1 ≠ ∅; decide
  have hc := calmS_of_first (th key) T δ r hne κ (fun j _ => done j) (fun n hn j _ => first n hn j)
  have hu : (th key).parties ∪ (th key).receivers = univ := trio2_union
  rw [hu] at hc
  exact ⟨dith, long, hc, done, nonce⟩

theorem hand_after (key : KeyInfo) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (j : Party (trio 2)) :
    (∃ m k, after (th key) j (L (th key) T δ r 2) = .send m k) ∧ ∃ κ, after (th key) j (L (th key) T δ r 3) = .done κ := by
  have hne : (th key).receivers ≠ ∅ := by show (trio 2).members 1 ≠ ∅; decide
  constructor
  · simp only [after, L, replies, List.nil_append, List.singleton_append, List.cons_append, List.map_cons, List.map_nil,
      Plan.party, PartySteps.after_fly_cons, PartySteps.after_nil, exchange]
    simp only [bind, PartySteps.bind, if_neg hne]
    exact ⟨_, _, rfl⟩
  · simp only [after, L, replies, List.nil_append, List.singleton_append, List.cons_append, List.map_cons, List.map_nil,
      Plan.party, PartySteps.after_fly_cons, PartySteps.after_nil, exchange]
    simp only [bind, PartySteps.bind, if_neg hne]
    exact ⟨_, rfl⟩

theorem hand_early (key : KeyInfo) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2))
    (dith : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (nonce : ∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) :
    ∃ κ, HandEarly key T δ r 3 κ := by
  choose hfly κ hκ using fun j => hand_after key T δ r j
  refine ⟨κ, HandEarly.of dith (by omega) hκ (fun n hn j κ' h => ?_) nonce⟩
  interval_cases n
  · obtain ⟨k, hk⟩ := after_zero (th key) T δ r j; rw [hk] at h; cases h
  · obtain ⟨k, hk⟩ := after_one (th key) T δ r j; rw [hk] at h; cases h
  · obtain ⟨m, k, hk⟩ := hfly j; rw [hk] at h; cases h
end MoulinHelped.Witness
