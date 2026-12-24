import MoulinTables.Witness.Two.Steps
import MoulinTables.Witness.Reclaim
import MoulinTables.Proof.Two.Honest.Reach
import MoulinTables.Proof.Two.Verdict
import MoulinTables.Proof.Two.Errors

/-! # Control in two rounds: a reclaim with no pass -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}

/-- A list on two attempts, two asks and a reclaim on the first position. Then a list on the second attempt. -/
def againLists (m m' : Bytes) : List (Memory (few 0) → Call (few 0)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 0), fun _ => .commit 1 (points 0), fun _ => .hold 0 (.attempt 0),
    fun _ => .hold 0 (.attempt 1), fun _ => .take 0 0 0, fun _ => .take 0 1 0, fun _ => .hold 0 (.coin 0), fun _ => .hold 0 (.coin 1)] ++
    (serve 0 m 0 [0, 1] ++ (fun _ => .ask 0) :: (fun _ => .ask 0) :: (fun _ => .reclaim 0 0 0) :: (serve 0 m' 1 [1] ++ [fun _ => .ask 1]))
/-- The whole script. -/
def again (m m' : Bytes) : Adversary (few 0) (Memory (few 0)) :=
  script ((fun _ => .key) :: (fun _ => .attempt 0 0) :: (fun _ => .attempt 1 0) :: againLists m m') {}

attribute [local irreducible] after
attribute [local simp] made Book.setMarks Book.note Book.leave fresh alone points_sums

theorem again_lists (C' : Finset (few 0).Party) (hc : Steady H key m c) (hc' : Steady H key m' c') (V : Vault (few 0)) :
    Ends H key (fun o _ => if (shown key V c 0).2 = none then
        o.1.outs = [shown key V c 0, shown key V c 1] ++ if 0 ∈ C' then [shown key V c' 1] else []
      else o.1.outs = [shown key V c 0, shown key V c' 1]) (after C' 2 (againLists m m') {}
      (made (.attempt 1) (made (.attempt 0) { key := some key.pub, keyed := True }))) V := by
  simp only [againLists, List.cons_append, List.nil_append]
  refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) (on_commit (by simp) ?_)
  refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
  refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄⟩ := h₃.record
  obtain ⟨o, l₁, l₂, l₃⟩ := h₃.list
  have at₁ : B₃.mark 0 (.attempt 1) = some (.listed 0) := by simp [h₃.mark]
  have n₁ : B₃.mark 0 (.coin 1) = some .free := by simp [h₃.mark]
  have a₃ := s₃.1.trans (a₂.trans a₁)
  have last {B : Book (few 0)} {a : Memory (few 0)} {P : List _ → Prop} (h : B.key = some key.pub ∧ B.mark 0 (.coin 1) = some .free ∧
      B.mark 0 (.attempt 1) = some .free ∧ B.took 0 1 = 0) (hP : P (a.outs ++ [shown key V c' 1])) :
      Ends H key (fun o _ => P o.1.outs) (after C' 2 (serve 0 m' 1 [1] ++ [fun _ => .ask 1]) a B) V₃ := by
    refine on_serve hc' (by simp [h]) fun V₄ B₄ m₄ s₄ h₄ o₄ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄'⟩ := h₄.record
    refine on_ask r' 1 c' (by simp [h₄.key, h.1, e', r₁', r₂', r₃', r₄']) ?_
    rw [after_nil]
    exact ends_pure (by simpa only [o₄, shown_congr (s₄.1.trans a₃)] using hP)
  refine on_ask r 0 c (by simp [h₃.key, e, r₁, r₂, r₃, r₄]) ?_
  rw [shown_congr a₃]
  cases z : (shown key V c 0).2 with
  | none =>
    simp only [if_true]
    refine on_ask _ 1 c ⟨by simp [h₃.key], by simp; rfl, by simp [r₁, r₂, r₃]⟩ ?_
    rw [shown_congr a₃]
    by_cases i : 0 ∈ C'
    · refine on_reclaim o (by simp [h₃.key, l₁, l₃, i]) ?_
      exact last (P := fun x => x = _) (by simp [h₃.key, h₃.took, at₁, n₁, l₂]) (by simp [o₃, i])
    · refine on_reclaim_not o ⟨by simp [h₃.key], by simp [l₁], ?_⟩ ?_
      · have ps : B₃.passed = ∅ := h₃.passed
        clear h₃ last e l₁
        simp only [i, false_or, l₂, Book.note, ps, Option.isSome_none, Bool.false_eq_true, if_false]
        split_ifs <;> simp
      · refine on_refused 1 (by simp [h₃.key, at₁, l₁, e]) ?_
        rw [after_nil]; exact ends_pure (by simp [o₃, i])
  | some z' =>
    simp only [reduceCtorEq, if_false]
    refine on_ask_late _ ⟨by simp [h₃.key], by simp; rfl, by simp⟩ ?_
    refine on_reclaim o (by simp [h₃.key, l₁, l₂, l₃]) ?_
    exact last (P := fun x => x = _) (by simp [h₃.key, h₃.took, at₁, n₁, l₂]) (by simp [o₃])

/-- Control: on a profile in bounds with one holder and `f = 0`, let `C⁺` have `f + 1` members, so that the honest signer reclaims with no pass. Fix the hash
and a short key that passes its test, and let two messages have the challenges `c` and `c'`. Beside the true vault, a script has one attempt answered under
both. Where the first position is refused and both verdicts pass, the two releases show `(c - c') s₁`, and some end of the run is of this kind. -/
theorem reclaim_shows (hk : KeyTest key.2) (h₁ : size key.2.1 ≤ 4) (h₂ : size key.2.2 ≤ 4) (hc : Steady H key m c) (hc' : Steady H key m' c') :
    (few 0).Ok ∧ #(univ : Finset (few 0).Party) = (few 0).f + 1 ∧ let run := fixed H ((around ∅ univ 2 (again m m')).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ v₀ v v' z z', r.1.1.outs = [(v₀, none), (v, some z), (v', some z')] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ v₀ v v' z z', r.1.1.outs = [(v₀, none), (v, some z), (v', some z')] := by
  refine ⟨one_ok, by simp, ?_⟩
  rw [fixed_serve, again, around_script]
  constructor
  · change Ends H key (fun (o : Memory (few 0) × Book (few 0)) _ => ∀ v₀ v v' z z', o.1.outs = [(v₀, none), (v, some z), (v', some z')] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) _ _
    refine on_key hk (on_attempt (by simp) fun _ => on_attempt (by simp) fun V => (again_lists univ hc hc' V).mono fun o _ h v₀ v v' z z' e => ?_)
    split_ifs at h with x y
    · rw [h] at e
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      exact two_shown e.2.1 e.2.2.1
    · exact absurd (mem_univ _) y
    · simp [h] at e
  · change Reaches H key (fun (o : Memory (few 0) × Book (few 0)) _ => ∃ v₀ v v' z z', o.1.outs = [(v₀, none), (v, some z), (v', some z')]) _ _
    obtain ⟨e₀, t₀, k₀, -, no⟩ := Honest.attempt_reaches (verdict coinTail) knownErrors one_ok key hc.fit (shifts _ _ h₁ h₂ hk hc.fit) 0 0 {} False
    obtain ⟨r₁, k₁, t₁, e₁, top⟩ := sure_attempt key 1 0 ({ attempts := update ({} : Vault (few 0)).attempts 0 t₀ } : Vault (few 0))
    refine at_key hk (at_attempt (by simp) k₀ (at_attempt (by simp) k₁ ((again_lists univ hc hc' r₁.2).mono fun o _ h => ?_).reaches))
    have x : (shown key r₁.2 c 0).2 = none := if_neg (by simpa [Vault.Passes, e₁] using no)
    rw [if_pos x, if_pos (mem_univ _), shown_sure (a := 1) (by simp [e₁, top]), shown_sure (a := 1) (by simp [e₁, top])] at h
    exact ⟨(shown key r₁.2 c 0).1, _, _, _, _, by rw [h, ← x]; rfl⟩
/-- With `C⁺` empty, as `f = 0` asks, the same script never gets a third reply. -/
theorem reclaim_holds (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') :
    ∀ r ∈ (fixed H ((around ∅ ∅ 2 (again m m')).serve (keeper key) {})).support, r.1.1.outs.length = 2 := by
  rw [fixed_serve, again, around_script]
  change Ends H key (fun (o : Memory (few 0) × Book (few 0)) _ => o.1.outs.length = 2) _ _
  refine on_key hk (on_attempt (by simp) fun _ => on_attempt (by simp) fun V => (again_lists ∅ hc hc' V).mono fun o _ h => ?_)
  split_ifs at h with x y
  · simp at y
  all_goals simp [h]

end MoulinTables.Two.Witness
