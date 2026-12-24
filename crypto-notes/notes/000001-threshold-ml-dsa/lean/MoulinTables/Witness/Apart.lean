import MoulinTables.Witness.Small

/-! # Control: two signer sets with no common party -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}

/-- One attempt and two kits. -/
def apartStock : List (Memory → Call (few 1)) := [fun _ => .key, fun _ => .nonce 0 0, fun _ => .kit 0 0, fun _ => .kit 1 0]
/-- Both parties take the attempt. Each signs it alone, on a kit and a coin of its own. -/
def apartLists (m m' : Bytes) : List (Memory → Call (few 1)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 1), fun _ => .hold 0 (.attempt 0), fun _ => .hold 1 (.attempt 0),
    fun _ => .take 0 0 0, fun _ => .take 1 0 0, fun _ => .hold 0 (.kit 0), fun _ => .hold 1 (.kit 1), fun _ => .hold 0 (.coin 0),
    fun _ => .hold 1 (.coin 1)] ++ (serve 0 m 0 [(0, 0)] ++ (fun _ => .ask 0) :: (serve 1 m' 1 [(0, 1)] ++ [fun _ => .ask 1]))

attribute [local irreducible] after
attribute [local simp] made soften Book.setMarks Book.note soft fresh alone Listing.items points_sums

theorem apart_lists (hc : Steady H key m c) (hc' : Steady H key m' c') (V : Vault (few 1)) :
    Ends H key (fun o V' => Alike V V' ∧ o.1.outs = [shown key V' c ⟨0, 0, 0⟩, shown key V' c' ⟨0, 0, 1⟩]) (after false ∅ 1 (apartLists m m') {}
      (soften false (made (.kit 1) (soften false (made (.kit 0) (soften false (made (.attempt 0) { key := some key.pub, keyed := True }))))))) V := by
  simp only [apartLists, List.cons_append, List.nil_append, soften_false]
  refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
  refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) ?_)))
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))
  simp only [soften_false]
  refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
  refine on_ask r ⟨0, 0, 0⟩ c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  refine on_serve hc' (by simp [h₃.key, h₃.took, h₃.others 1 _ (by decide)]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
  obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
  refine on_ask r' ⟨0, 0, 1⟩ c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
  rw [after_nil]
  exact ends_pure ⟨⟨by rw [s₄.1, s₃.1, a₂.1, a₁.1], by rw [s₄.2.1, s₃.2.1, a₂.2, a₁.2]⟩, by simp [o₄, o₃, s₄.shown]⟩

/-- Control: two holders prepare, none is corrupt, and each signs alone, so `2T - M = f`. All other bounds on a profile hold. Fix the hash and a key that
passes its test, and let two messages have the challenges `c` and `c'`. Beside the true preparers and the true vault, a script has one attempt tested
under both. Where both tests pass, the two releases show `(c - c') s₁`, and some end of the run has both pass. -/
theorem apart_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : OkButOverlap (few 1) ∧
    let run := fixed H ((around ∅ ∅ 1 (script (apartStock ++ apartLists m m') {})).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ z z', r.1.1.outs = [some z, some z'] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [some z, some z'] := by
  refine ⟨⟨_, few_ok (by norm_num)⟩, ?_⟩
  have e : around ∅ ∅ 1 (script (apartStock ++ apartLists m m') {}) = after false ∅ 1 (apartStock ++ apartLists m m') {} {} := by
    rw [← aroundBy_false]; unfold after; rfl
  rw [fixed_serve, e]
  simp only [apartStock, List.cons_append, List.nil_append]
  constructor
  · change Ends H key (fun (o : Memory × Book (few 1)) _ => ∀ z z', o.1.outs = [some z, some z'] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun V => (apart_lists hc hc' V).mono ?_)
    rintro o V' ⟨-, h⟩ z z' e
    rw [h, List.cons.injEq, List.cons.injEq] at e
    exact two_shown e.1 e.2.1
  · change Reaches H key (fun (o : Memory × Book (few 1)) _ => ∃ z z', o.1.outs = [some z, some z']) _ _
    obtain ⟨r₀, h₀⟩ := (Vault.answer key (.nonce 0 0) ({} : Vault (few 1))).support_nonempty
    obtain ⟨r₁, h₁, -, K₁, e₁, t₁⟩ := sure_kit key 0 0 r₀.2
    obtain ⟨r₂, h₂, -, K₂, e₂, t₂⟩ := sure_kit key 1 0 r₁.2
    refine at_key hk (at_nonce (by simp) h₀ (at_kit (by simp) h₁ (at_kit (by simp) h₂ ((apart_lists hc hc' r₂.2).mono ?_).reaches)))
    rintro o V' ⟨a, h⟩
    exact ⟨_, _, by rw [h, shown_sure (by simp [a.2, e₂, e₁, t₁]), shown_sure (by simp [a.2, e₂, t₂])]⟩

end MoulinTables.Witness
