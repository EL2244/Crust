import MoulinTables.Witness.Small
import MoulinTables.Proof.Honest.Reach
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Known
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts

/-! # Control: a reclaim with no pass -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}

/-- Two attempts and three kits. -/
def againStock : List (Memory → Call (few 0)) :=
  [fun _ => .key, fun _ => .nonce 0 0, fun _ => .nonce 1 0, fun _ => .kit 0 0, fun _ => .kit 1 0, fun _ => .kit 2 0]
/-- A list on both attempts, two asks and a reclaim on the first position. Then a list on the second attempt, with a new kit. -/
def againLists (m m' : Bytes) : List (Memory → Call (few 0)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 0), fun _ => .commit 1 (points 0), fun _ => .hold 0 (.attempt 0),
    fun _ => .hold 0 (.attempt 1), fun _ => .take 0 0 0, fun _ => .take 0 1 0, fun _ => .hold 0 (.kit 0), fun _ => .hold 0 (.kit 1),
    fun _ => .hold 0 (.kit 2), fun _ => .hold 0 (.coin 0), fun _ => .hold 0 (.coin 1)] ++ (serve 0 m 0 [(0, 0), (1, 1)] ++
    (fun _ => .ask 0) :: (fun _ => .ask 0) :: (fun _ => .reclaim 0 0 0) :: (serve 0 m' 1 [(1, 2)] ++ [fun _ => .ask 1]))

attribute [local irreducible] after
attribute [local simp] made Book.setMarks Book.note Book.leave Book.In soft fresh alone Listing.items points_sums soften_false

theorem again_lists (hc : Steady H key m c) (hc' : Steady H key m' c') (V : Vault (few 0)) :
    Ends H key (fun o V' => Alike V V' ∧ (shown key V' c ⟨0, 0, 0⟩ = none → o.1.outs = [none, shown key V' c ⟨1, 0, 1⟩, shown key V' c' ⟨1, 0, 2⟩]) ∧
      (shown key V' c ⟨0, 0, 0⟩ ≠ none → o.1.outs.length = 2)) (after false univ 2 (againLists m m') {}
      (made (.kit 2) (made (.kit 1) (made (.kit 0) (made (.attempt 1) (made (.attempt 0) { key := some key.pub, keyed := True })))))) V := by
  simp only [againLists, List.cons_append, List.nil_append]
  refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) (on_commit (by simp) ?_)
  refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) ?_)))
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_))))
  simp only [soften_false]
  refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
  obtain ⟨o, l₁, l₂, l₃⟩ := h₃.list
  have at₁ := h₃.attempts ⟨1, 0, 1⟩ (by simp)
  have k₂ := h₃.rest (.kit 2) (by simp) (by simp)
  have n₁ := h₃.rest (.coin 1) (by simp) (by simp)
  have alike {V₄} (s₄ : Same V₃ V₄) : Alike V V₄ := ⟨by rw [s₄.1, s₃.1, a₂.1, a₁.1], by rw [s₄.2.1, s₃.2.1, a₂.2, a₁.2]⟩
  simp only [alone] at l₁ at₁
  refine on_ask r ⟨0, 0, 0⟩ c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  cases z : shown key V₃ c ⟨0, 0, 0⟩ with
  | none =>
    refine on_ask _ ⟨1, 0, 1⟩ c ⟨by simp [h₃.key], by simp; rfl, by simp [r₁, r₂, r₃, r₄, s₃.number]⟩ ?_
    refine on_reclaim o (by simp [h₃.key, l₁, l₃]) ?_
    refine on_serve hc' (by simp [h₃.key, h₃.took, at₁, k₂, n₁, l₂]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    refine on_ask r' ⟨1, 0, 2⟩ c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [after_nil]
    exact ends_pure ⟨alike s₄, fun _ => by simp [o₄, o₃, s₄.shown], fun h => absurd (by rw [s₄.shown, z]) h⟩
  | some z' =>
    refine on_ask_late _ ⟨by simp [h₃.key], by simp; rfl, by simp⟩ ?_
    refine on_reclaim o (by simp [h₃.key, l₁, l₃]) ?_
    refine on_serve hc' (by simp [h₃.key, h₃.took, at₁, k₂, n₁, l₂]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    refine on_ask r' ⟨1, 0, 2⟩ c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [after_nil]
    exact ends_pure ⟨alike s₄, fun h => by simp [s₄.shown, z] at h, fun _ => by simp [o₄, o₃]⟩

theorem Steady.fit (hc : Steady H key m c) : Fit c := by have := hc.2 0; subst this; exact fit_sampleInBall _ hc.1

/-- Control: on a profile in bounds with one holder and `f = 0`, let `C⁺` have `f + 1` members, so that the honest signer reclaims with no pass. Fix the hash
and a short key that passes its test, and let two messages have the challenges `c` and `c'`. Beside the true vault, a script has one attempt tested under
both. Where the first position is refused and both tests pass, the two releases show `(c - c') s₁`, and some end of the run is of this kind. -/
theorem reclaim_shows (hk : KeyTest key.2) (h₁ : size key.2.1 ≤ 4) (h₂ : size key.2.2 ≤ 4) (hc : Steady H key m c) (hc' : Steady H key m' c') :
    (few 0).Ok ∧ #(univ : Finset (few 0).Party) = (few 0).f + 1 ∧
    let run := fixed H ((around ∅ univ 2 (script (againStock ++ againLists m m') {})).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ z z', r.1.1.outs = [none, some z, some z'] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [none, some z, some z'] := by
  refine ⟨one_ok, by simp, ?_⟩
  have e : around ∅ univ 2 (script (againStock ++ againLists m m') {}) = after false univ 2 (againStock ++ againLists m m') {} {} := by
    rw [← aroundBy_false]; unfold after; rfl
  rw [fixed_serve, e]
  simp only [againStock, List.cons_append, List.nil_append]
  constructor
  · change Ends H key (fun (o : Memory × Book (few 0)) _ => ∀ z z', o.1.outs = [none, some z, some z'] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun _ =>
      on_kit (by simp) fun V => ?_)
    simp only [soften_false]
    refine (again_lists hc hc' V).mono ?_
    rintro o V' ⟨-, h, h'⟩ z z' e
    by_cases x : shown key V' c ⟨0, 0, 0⟩ = none
    · rw [h x, List.cons.injEq, List.cons.injEq, List.cons.injEq] at e
      exact two_shown e.2.1 e.2.2.1
    · simpa [e] using h' x
  · change Reaches H key (fun (o : Memory × Book (few 0)) _ => ∃ z z', o.1.outs = [none, some z, some z']) _ _
    have n₀ := Honest.nonce_reaches key 0 0 ({} : Vault (few 0))
    have n₁ := Honest.nonce_reaches key 1 0 ({ nonces := update ({} : Vault (few 0)).nonces 0 (Honest.calm key 0) } : Vault (few 0))
    obtain ⟨e₀, K₀, k₀, no⟩ := Honest.kit_reaches (verdict coinTail knownErrors) knownErrors one_ok key hc.fit (shifts _ _ h₁ h₂ hk hc.fit)
      (Honest.calm key 0) rfl rfl 0 0 { nonces := update (update ({} : Vault (few 0)).nonces 0 (Honest.calm key 0)) 1 (Honest.calm key 0) } False
    obtain ⟨r₁, k₁, m₁, K₁, e₁, t₁⟩ := sure_kit key 1 0 _
    obtain ⟨r₂, k₂, m₂, K₂, e₂, t₂⟩ := sure_kit key 2 0 r₁.2
    refine at_key hk (at_nonce (by simp) n₀ (at_nonce (by simp) n₁ (at_kit (by simp) k₀ (at_kit (by simp) k₁ (at_kit (by simp) k₂ ?_)))))
    simp only [soften_false]
    refine ((again_lists hc hc' r₂.2).mono ?_).reaches
    rintro o V' ⟨a, h, -⟩
    have x : shown key V' c ⟨0, 0, 0⟩ = none := if_neg (by simpa [Vault.Passes, a.1, a.2, e₂, e₁, m₂, m₁] using no)
    exact ⟨_, _, by rw [h x, shown_sure (by simp [a.2, e₂, e₁, t₁]), shown_sure (by simp [a.2, e₂, t₂])]⟩

end MoulinTables.Witness
