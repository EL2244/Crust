import LargeTables.Witness.Controls.Signer

/-! # Controls: a listed attempt or kit that is freed again -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position KeyTest Row)
open MoulinTables.Witness (Steady)
open MoulinCores (Chal)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
attribute [local irreducible] after
attribute [local simp] made soften Book.setMarks Book.note soft fresh alone Listing.all MoulinTables.Listing.items points_sums

/-- The item is an attempt, or a kit. -/
def IsAttempt (y : Item) : Prop := ∃ a, y = .attempt a
def IsKit (y : Item) : Prop := ∃ κ, y = .kit κ
attribute [local simp] IsAttempt IsKit

/-- One holder lists its attempt twice, on two kits and two coins. -/
def againLists (m m' : Bytes) : List (Memory (few 0) → Call (few 0)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 0 0), fun _ => .hold 0 (.attempt 0), fun _ => .take 0 0 0, fun _ => .hold 0 (.kit 0),
    fun _ => .hold 0 (.kit 1), fun _ => .hold 0 (.coin 0), fun _ => .hold 0 (.coin 1)] ++
    (serve 0 m 0 0 0 ++ (fun _ => .ask 0) :: (serve 0 m' 1 0 1 ++ [fun _ => .ask 1]))
/-- **Control.** On a profile in bounds with one holder, let a spent attempt be free again. Fix the hash and a key that passes its test, and let two messages have
the challenges c and c'. Beside the true vault, a script has one attempt tested under both. Where both tests pass, the two releases show (c - c') s₁, and some end
of the run has both pass. Beside the true holder the same script gets one reply. -/
theorem again_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : (few 0).Ok ∧
    (let run := fixed H ((aroundBy IsAttempt 1 (script (stock₁ ++ againLists m m') {})).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ z z', r.1.1.outs = [some z, some z'] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [some z, some z']) ∧
    ∀ r ∈ (fixed H ((around ∅ 1 (script (stock₁ ++ againLists m m') {})).serve (keeper key) {})).support, r.1.1.outs.length = 1 := by
  refine ⟨one_ok, twice hk fun V => ?_, ?_⟩
  · simp only [againLists, List.cons_append, List.nil_append]
    refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
    refine on_hold (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
    refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
    obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
    have x₁ := h₃.spent (.attempt 0) (by simp)
    have x₂ := h₃.rest (.kit 1) (by simp) (by simp)
    have x₃ := h₃.rest (.coin 1) (by simp) (by simp)
    refine on_ask (a := 0) (κ := 0) r c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
    refine on_serve hc' (by simp [h₃.key, h₃.took, x₁, x₂, x₃]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    refine on_ask (a := 0) (κ := 1) r' c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [after_nil]
    exact ends_pure ⟨((a₁.trans a₂).trans s₃).trans s₄, by simp [o₄, o₃, s₄.shown]⟩
  · have e : around ∅ 1 (script (stock₁ ++ againLists m m') {}) = after (fun _ => False) 1 (stock₁ ++ againLists m m') {} {} := by
      rw [← aroundBy_false]; unfold after; rfl
    rw [fixed_serve, e]
    simp only [stock₁, againLists, List.cons_append, List.nil_append]
    change Ends H key (fun (o : Memory (few 0) × Book (few 0)) _ => o.1.outs.length = 1) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun V => ?_)
    refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
    refine on_hold (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
    refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
    obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
    have x₁ := h₃.spent (.attempt 0) (by simp)
    have l₁ := h₃.lists 1 (by simp)
    refine on_ask (a := 0) (κ := 0) r c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
    exact on_refused (.attempt 0) (by simp [h₃.key, x₁, l₁, e]) (by simp [o₃])

/-- Two attempts and one kit. One holder lists the kit twice. -/
def kitLists (m m' : Bytes) : List (Memory (few 0) → Call (few 0)) :=
  [fun _ => .key, fun _ => .nonce 0, fun _ => .nonce 1, fun _ => .kit 0, fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 0 0),
    fun _ => .commit 1 (points 0 1), fun _ => .hold 0 (.attempt 0), fun _ => .hold 0 (.attempt 1), fun _ => .take 0 0 0, fun _ => .take 0 1 0,
    fun _ => .hold 0 (.kit 0), fun _ => .hold 0 (.coin 0), fun _ => .hold 0 (.coin 1)] ++ (serve 0 m 0 0 0 ++ (serve 0 m' 1 1 0 ++ [fun _ => .ask 1]))
/-- **Control.** On a profile in bounds with one holder, let a spent kit be free again. Beside the true vault, a script sees two numbers under one mask, and so
T'(c) - T'(c') on two nonces with no mask, at each end of the run. Beside the true holder the same script sees one number. -/
theorem kit_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : (few 0).Ok ∧
    (∀ r ∈ (fixed H ((aroundBy IsKit 2 (script (kitLists m m') {})).serve (keeper key) {})).support, ∃ D D', r.1.1.all = [D, D'] ∧
      D - D' = statistic key.2 (r.2.nonces 0) c - statistic key.2 (r.2.nonces 1) c') ∧
    ∀ r ∈ (fixed H ((around ∅ 2 (script (kitLists m m') {})).serve (keeper key) {})).support, r.1.1.all.length = 1 := by
  have e (T) : aroundBy T 2 (script (kitLists m m') {}) = after T 2 (kitLists m m') {} {} := by unfold after; rfl
  refine ⟨one_ok, ?_, ?_⟩
  · rw [fixed_serve, e]
    simp only [kitLists, List.cons_append, List.nil_append]
    change Ends H key (fun (o : Memory (few 0) × Book (few 0)) V => ∃ D D', o.1.all = [D, D'] ∧
      D - D' = statistic key.2 (V.nonces 0) c - statistic key.2 (V.nonces 1) c') _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun V => ?_)
    refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) (on_commit (by simp) ?_)
    refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_))))))
    refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ _ o₃ => ?_
    have x₁ := h₃.spent (.kit 0) (by simp)
    have x₂ := h₃.rest (.attempt 1) (by simp) (by simp)
    have x₃ := h₃.rest (.coin 1) (by simp) (by simp)
    refine on_serve hc' (by simp [h₃.key, h₃.took, x₁, x₂, x₃]) fun V₄ B₄ m₄ s₄ h₄ _ o₄ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    refine on_ask (a := 1) (κ := 0) r' c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [after_nil]
    refine ends_pure ⟨_, _, by simp only [o₄, o₃]; rfl, ?_⟩
    rw [s₃.number, ← (s₃.trans s₄).number, ← (s₃.trans s₄).number]; simp only [number]; ring
  · rw [fixed_serve, ← aroundBy_false, e]
    simp only [kitLists, List.cons_append, List.nil_append]
    change Ends H key (fun (o : Memory (few 0) × Book (few 0)) _ => o.1.all.length = 1) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun V => ?_)
    refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) (on_commit (by simp) ?_)
    refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_))))))
    refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ _ o₃ => ?_
    obtain ⟨r, e, -⟩ := h₃.record
    have x₁ := h₃.spent (.kit 0) (by simp)
    have l₁ := h₃.lists 1 (by simp)
    exact on_refused (.kit 0) (by simp [h₃.key, x₁, l₁, e]) (by simp [o₃])

end LargeTables.Witness.Controls
