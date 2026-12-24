import MoulinTables.Witness.Two.Steps

/-! # Control in two rounds: two signer sets with no common party -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}

/-- Both parties take one attempt. Each signs it alone, on a coin of its own. -/
def apartLists (m m' : Bytes) : List (Memory (few 1) → Call (few 1)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 1), fun _ => .hold 0 (.attempt 0), fun _ => .hold 1 (.attempt 0),
    fun _ => .take 0 0 0, fun _ => .take 1 0 0, fun _ => .hold 0 (.coin 0), fun _ => .hold 1 (.coin 1)] ++
    (serve 0 m 0 [0] ++ (fun _ => .ask 0) :: (serve 1 m' 1 [0] ++ [fun _ => .ask 1]))

attribute [local irreducible] after
attribute [local simp] made Book.setMarks Book.note fresh alone points_sums

theorem apart_lists (hc : Steady H key m c) (hc' : Steady H key m' c') (V : Vault (few 1)) :
    Ends H key (fun o _ => o.1.outs = [shown key V c 0, shown key V c' 0]) (after ∅ 1 (apartLists m m') {}
      (made (.attempt 0) { key := some key.pub, keyed := True })) V := by
  simp only [apartLists, List.cons_append, List.nil_append]
  refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
  refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
  refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄⟩ := h₃.record
  refine on_ask r 0 c (by simp [h₃.key, e, r₁, r₂, r₃, r₄]) ?_
  refine on_serve hc' (by simp [h₃.key, h₃.took, h₃.others 1 (by decide)]) fun V₄ B₄ m₄ s₄ h₄ o₄ => ?_
  obtain ⟨r', e', r₁', r₂', r₃', r₄'⟩ := h₄.record
  refine on_ask r' 0 c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄']) ?_
  rw [after_nil]
  have a₃ := s₃.1.trans (a₂.trans a₁)
  exact ends_pure (by simp [o₄, o₃, shown_congr a₃, shown_congr (s₄.1.trans a₃)])

/-- Control: two holders prepare, none is corrupt, and each signs alone, so `2T - M = f`. All other bounds on a profile hold. Fix the hash and a key that
passes its test, and let two messages have the challenges `c` and `c'`. Beside the true preparers and the true vault, a script has one attempt answered
under both at each end of the run. Where both verdicts pass, the two releases show `(c - c') s₁`, and some end of the run has both pass. -/
theorem apart_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : OkButOverlap (few 1) ∧
    let run := fixed H ((around ∅ ∅ 1 (script ((fun _ => .key) :: (fun _ => .attempt 0 0) :: apartLists m m') {})).serve (keeper key) {})
    (∀ r ∈ run.support, r.1.1.outs.length = 2 ∧
      ∀ v v' z z', r.1.1.outs = [(v, some z), (v', some z')] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ v v' z z', r.1.1.outs = [(v, some z), (v', some z')] := by
  refine ⟨⟨_, few_ok (by norm_num)⟩, ?_⟩
  rw [fixed_serve, around_script]
  constructor
  · change Ends H key (fun (o : Memory (few 1) × Book (few 1)) _ => o.1.outs.length = 2 ∧ ∀ v v' z z', o.1.outs = [(v, some z), (v', some z')] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) _ _
    refine on_key hk (on_attempt (by simp) fun V => (apart_lists hc hc' V).mono fun o V' h => ⟨by rw [h]; rfl, fun v v' z z' e => ?_⟩)
    rw [h, List.cons.injEq, List.cons.injEq] at e
    exact two_shown e.1 e.2.1
  · change Reaches H key (fun (o : Memory (few 1) × Book (few 1)) _ => ∃ v v' z z', o.1.outs = [(v, some z), (v', some z')]) _ _
    obtain ⟨r, h, t, e, top⟩ := sure_attempt key 0 0 ({} : Vault (few 1))
    refine at_key hk (at_attempt (by simp) h ((apart_lists hc hc' r.2).mono fun o V' h => ?_).reaches)
    exact ⟨_, _, _, _, by rw [h, shown_sure (by simp [e, top]), shown_sure (by simp [e, top])]⟩

end MoulinTables.Two.Witness
