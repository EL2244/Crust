import MoulinTables.Witness.Reclaim
import MoulinTables.Witness.Remask

/-! # The scripts of two controls, under the true rules -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {H : Bytes → Out} {key : Key} {m m' m'' : Bytes} {c c' : Chal}

attribute [local irreducible] after
attribute [local simp] made Book.setMarks Book.note Book.leave Book.In soft fresh alone Listing.items points_sums soften_false

/-- With `C⁺` empty, as `f = 0` asks, the script of `reclaim_shows` never gets a third reply. -/
theorem reclaim_holds (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') :
    ∀ r ∈ (fixed H ((around ∅ ∅ 2 (script (againStock ++ againLists m m') {})).serve (keeper key) {})).support, r.1.1.outs.length = 2 := by
  have e : around ∅ ∅ 2 (script (againStock ++ againLists m m') {}) = after false ∅ 2 (againStock ++ againLists m m') {} {} := by
    rw [← aroundBy_false]; unfold after; rfl
  rw [fixed_serve, e]
  simp only [againStock, againLists, List.cons_append, List.nil_append]
  change Ends H key (fun (o : Memory × Book (few 0)) _ => o.1.outs.length = 2) _ _
  refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun _ =>
    on_kit (by simp) fun V => ?_)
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
  have l₄ := h₃.lists 1 (by simp)
  simp only [alone] at l₁ at₁
  refine on_ask r ⟨0, 0, 0⟩ c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  cases shown key V₃ c ⟨0, 0, 0⟩ with
  | none =>
    refine on_ask _ ⟨1, 0, 1⟩ c ⟨by simp [h₃.key], by simp; rfl, by simp [r₁, r₂, r₃, r₄, s₃.number]⟩ ?_
    refine on_reclaim_not o (by simp [h₃.key, l₁, r₄]) ?_
    simp only [soften_false]
    refine (on_refused (.attempt 1) (by simp [h₃.key, at₁, l₄, e]) ?_).1
    refine (on_refused (j := 0) (msg := m') (xs := [(1, 2)]) (.attempt 1) (by simp [h₃.key, at₁, l₄, e]) ?_).2
    rw [after_nil]; exact ends_pure (by simp [o₃])
  | some z' =>
    refine on_ask_late _ ⟨by simp [h₃.key], by simp; rfl, by simp⟩ ?_
    refine on_reclaim o (by simp [h₃.key, l₁, l₂, l₃, r₁, r₄]) ?_
    refine on_serve hc' (by simp [h₃.key, h₃.took, at₁, k₂, n₁, l₂]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    refine on_ask r' ⟨1, 0, 2⟩ c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [after_nil]; exact ends_pure (by simp [o₄, o₃])

theorem remask_kept (hc : Steady H key m c) {V : Vault (few 0)} {B : Book (few 0)} (h : Stocked key B) (hl : B.lists = fun _ _ => none)
    (hr : B.records = fun _ => none) : Ends H key (fun o _ => o.1.all.length = 2)
      (after false ∅ 3 (serve 0 m 0 [(0, 0), (2, 2)] ++ (fun _ => .ask 0) :: (fun _ => .reclaim 0 0 0) ::
        (serve 0 m' 1 [(1, 1), (2, 2)] ++ (fun _ => .ask 1) :: (fun _ => .reclaim 0 1 0) :: (serve 0 m'' 2 [(2, 2)] ++ []))) {} B) V := by
  obtain ⟨a₀, b₀, c₀⟩ := h.free 0 (by norm_num)
  obtain ⟨a₂, b₂, c₂⟩ := h.free 2 (by norm_num)
  refine on_serve hc (by simp [h.key, h.took, a₀, b₀, c₀, a₂, b₂]) fun V₃ B₃ m₃ s₃ h₃ o₃ t₃ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
  obtain ⟨o, l₁, l₂, l₃⟩ := h₃.list
  have x₂ := h₃.kits ⟨2, 0, 2⟩ (by simp)
  have l₄ := h₃.lists 1 (by simp)
  have l₅ := h₃.lists 2 (by simp)
  simp only [alone] at l₁ x₂
  have tail {a : Memory} {B : Book (few 0)} (ha : a.all.length = 2) (h : B.key = some key.pub ∧ B.mark 0 (.kit 2) ≠ some .free ∧ B.lists 0 1 = none ∧
      B.lists 0 2 = none ∧ B.records 1 = none ∧ B.records 2 = none) : Ends H key (fun o _ => o.1.all.length = 2) (after false ∅ 3
        (serve 0 m' 1 [(1, 1), (2, 2)] ++ (fun _ => .ask 1) :: (fun _ => .reclaim 0 1 0) :: (serve 0 m'' 2 [(2, 2)] ++ [])) a B) V₃ := by
    refine (on_refused (.kit 2) (by simp [h]) ?_).1
    refine (on_refused (j := 0) (msg := m') (xs := [(1, 1), (2, 2)]) (.kit 2) (by simp [h]) ?_).2
    rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.1, soften_false]
    refine ends_bind (ends_pure (on_refused (.kit 2) (by simp [h]) ?_).1)
    rw [after_nil]; exact ends_pure ha
  refine on_ask r ⟨0, 0, 0⟩ c (by simp [h₃.key, h.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  cases shown key V₃ c ⟨0, 0, 0⟩ with
  | none => exact on_reclaim_not o (by simp [h₃.key, h.key, l₁]) (tail (by simp [t₃]) (by simp [h₃.key, h.key, x₂, l₄, l₅, hl, e, hr]))
  | some z' =>
    exact on_reclaim o (by simp [h₃.key, h.key, l₁, l₂, l₃, r₁, r₄]) (tail (by simp [t₃]) (by simp [h₃.key, h.key, x₂, l₄, l₅, hl, e, hr]))

/-- Beside the true preparers, the script of `remask_shows` sees the two numbers of its first list and no other. -/
theorem remask_holds (hk : KeyTest key.2) (hc : Steady H key m c) :
    ∀ r ∈ (fixed H ((around ∅ ∅ 3 (script (remaskStock ++ remaskLists m m' m'') {})).serve (keeper key) {})).support, r.1.1.all.length = 2 := by
  have e : around ∅ ∅ 3 (script (remaskStock ++ remaskLists m m' m'') {}) = after false ∅ 3 (remaskStock ++ remaskLists m m' m'') {} {} := by
    rw [← aroundBy_false]; unfold after; rfl
  rw [fixed_serve, e]
  simp only [remaskStock, remaskLists, List.cons_append, List.nil_append]
  change Ends H key (fun (o : Memory × Book (few 0)) _ => o.1.all.length = 2) _ _
  refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun _ =>
    on_kit (by simp) fun _ => on_kit (by simp) fun V => ?_)
  refine on_coin (by simp) fun V₀ a₀ => on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => ?_
  refine on_commit (by simp) (on_commit (by simp) (on_commit (by simp) ?_))
  simp only [soften_false]
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_take (by simp) ?_)))))
  simp only [soften_false]
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
  simp only [soften_false]
  refine remask_kept hc ⟨by simp, fun a => by simp, fun a ha => ?_⟩ rfl rfl
  interval_cases a <;> simp

end MoulinTables.Witness
