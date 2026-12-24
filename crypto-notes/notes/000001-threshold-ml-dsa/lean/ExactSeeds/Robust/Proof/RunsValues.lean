import ExactSeeds.Robust.Proof.RunsStart
import ExactSeeds.Robust.Proof.RunsClaims
import ExactSeeds.Proof.RunsValues
/-! # The output of a run is that of the steps on true values -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes Turns
open ExactSeeds.Proof.Loop (chal LowClear AllClear)
open ExactSeeds.Proof (lowTest abs_shift)
open ExactSeeds.Proof.Runs (Laid Wired part_clear leakW_spots leak_kept leak_fresh onSlots_eq_zero lift_cast low_form bandPasses_congr
  honest_clear)
open Protocol (Hold Item Batch Val partsOf newOf topsIn Marks)
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {r : Request E.Γ} {h : Held E.ρ} {a g : ℕ}
theorem markV_shiftV (side : Bool) : E.markV r h side a (E.shiftV r h side a) = 0 ↔ ∀ P, OnSide side P → ∀ j < E.Γ.σ.count P,
    (h.slots (r.name a) P j).mark ((h.slots (r.name a) P j).shift P
      (shiftsOf E.s (E.chal r [.tops (E.top0 r h)] a).2 P) 0) = 0 := by
  rw [Scene.markV, onSlots_eq_zero]
  refine forall₄_congr fun P c j d => ?_
  rw [Scene.shiftV, onSlots, if_pos ⟨c, d⟩]
theorem chal_true (ha : a < r.attempts.length) (u) : E.chal r (.tops (E.top0 r h) :: u) a =
    (take 48 (E.H (E.mu r.msg ++ w1Encode (tops (E.a.2.app (modq (h.nonce (r.name a))))))),
      chal E.H E.a.2 (E.mu r.msg) (h.nonce (r.name a))) := by
  simp only [Scene.chal, Scene.top0, if_pos ha, Scene.chalOf]
theorem φ0_iff (M : Marks) (ha : a < r.attempts.length) (w : Wired E.Γ.σ E.a.2 h (r.name a)) :
    E.φ0 r h a = 0 ↔ LowClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (r.name a)) := by
  rw [Scene.φ0, Scene.s0, if_pos ha, if_pos ha, markV_shiftV, chal_true ha]
  have := part_clear M (n := 6) .low (by simp [Part.width, Part.height]) w.low
    (scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (r.name a))) E.s.2) (leakW_spots _ _)
  rw [LowClear, ← this]
  refine ⟨fun x => ?_, fun x P c => ?_⟩
  · simpa only [shiftsOf, Slots.count, Part.width] using x .low (by simp [OnSide])
  · obtain rfl : P = .low := c.2 rfl
    simpa only [shiftsOf, Slots.count, Part.width] using x
theorem unmarked_iff (M : Marks) (ha : a < r.attempts.length) (w : Wired E.Γ.σ E.a.2 h (r.name a)) :
    (∀ x ∈ [E.φ0 r h, E.φ1 r h], x a = 0) ↔ AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (r.name a)) := by
  rw [List.forall_mem_cons, List.forall_mem_singleton, AllClear, ← φ0_iff M ha w]
  refine and_congr_right fun c => ?_
  rw [Scene.φ1, Scene.s1, if_pos ha, if_pos ha, if_pos c, if_pos c, markV_shiftV, chal_true ha]
  set e := scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (r.name a))) E.s.1
  have h1 := part_clear M (n := 3) .kept (by simp [Part.width, Part.height]) w.kept (keptOf e) (leak_kept _ _)
  have h2 := part_clear M (n := 2) .fresh (by simp [Part.width, Part.height]) w.fresh (freshOf e) (leak_fresh _ _)
  rw [Slots.ClearY, ← h1, ← h2]
  refine ⟨fun x => ⟨?_, ?_⟩, fun x P c => ?_⟩
  · simpa only [shiftsOf, Slots.count, Part.width] using x .kept (by simp [OnSide])
  · simpa only [shiftsOf, Slots.count, Part.width] using x .fresh (by simp [OnSide])
  · cases P
    · exact absurd (c.1 rfl) (by simp)
    · simpa only [shiftsOf, Slots.count, Part.width] using x.1
    · simpa only [shiftsOf, Slots.count, Part.width] using x.2

/-- One attempt with no mark, under one gate. -/
theorem honest_eq (ha : a < r.attempts.length) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127)
    (hg : ∀ p, 0 ≤ h.gate (r.gates.getD g default) p ∧ h.gate (r.gates.getD g default) p ≤ E.Γ.setting.B)
    (c : AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (r.name a))) :
    let b := E.five r h
    let V := lift (E.lowAt r h b a g)
    honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (h.nonce (r.name a)) (h.gate (r.gates.getD g default)) =
      pure (if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
        (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) then some (E.sigAt r h b a) else none) := by
  intro b V
  have hB : (E.Γ.setting.B : ℤ) ≤ 128 * 1023 := by
    simp only [Profile.setting, Online.Setting.B]; push_cast; omega
  have e1 : topsIn b a = tops (E.a.2.app (modq (h.nonce (r.name a)))) := if_pos ha
  have e2 : E.chal r b a = _ := chal_true (h := h) ha _
  have eV : V = fun k => kappa (E.a.2.app (modq (h.nonce (r.name a))) k) +
      scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (r.name a))) E.s.2 k + h.gate (r.gates.getD g default) k := by
    funext k
    have t := ((lowTest _ _ (abs_shift _ key k)).2 (c.1.2 k)).2.2.2
    have := hg k
    simp only [V, lift, Scene.lowAt, e1, e2, tops, ExactSeeds.Proof.Runs.low_form, chal, G] at t ⊢
    rw [← Int.cast_add, ← Int.cast_add]
    exact lift_cast (by omega) (by omega)
  have eR : Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
      (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) ↔
      Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V (h.gate (r.gates.getD g default)) :=
    and_congr_right' (or_congr_right (bandPasses_congr fun k hk => by
      have := hg k
      rw [lift, Scene.bandAt, if_pos hk]
      exact lift_cast this.1 (by omega)))
  rw [if_congr eR rfl rfl, eV, Scene.sigAt, Scene.zAt, Scene.eps, e1, e2, honest_clear c]

theorem pick_eq (free : List ℕ) :
    free.find? (fun g => @decide (r.gateSlot g = r.slot a) (propDecidable _)) = pick r a free := by
  exact congrArg (List.find? · free) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem result_eq (M : Marks) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (w : ∀ x ∈ r.attempts, Wired E.Γ.σ E.a.2 h x)
    {y : ℕ → Vec 5 ℤ} {m : ℕ → Vec 6 ℤ} (hy : ∀ a < r.attempts.length, y a = h.nonce (r.name a))
    (gates : ∀ g p, 0 ≤ m g p ∧ m g p ≤ E.Γ.setting.B) : ∀ (l free : List ℕ), (∀ a ∈ l, a < r.attempts.length) →
    (∀ g ∈ free, m g = h.gate (r.gates.getD g default)) →
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) y m r.slot r.gateSlot l free =
    pure (result r h (E.five r h) (l.filter fun a => ∀ x ∈ [E.φ0 r h, E.φ1 r h], x a = 0) free)
  | [], _, _, _ => inTurn_nil ..
  | a :: l, free, hl, hm => by
    have ha := hl a List.mem_cons_self
    have hl' := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [inTurn_cons, List.filter_cons, if_congr (decide_eq_true_iff.trans (unmarked_iff M ha (w _ (name_mem ha)))) rfl rfl, hy a ha,
      pick_eq]
    split_ifs with c
    · rw [result]
      rcases hg : pick r a free with _ | g
      · rfl
      have eg := hm g (List.mem_of_find?_eq_some hg)
      rw [Option.elim_some, Option.bind_some, eg, honest_eq ha key small (eg ▸ gates g) c, pure_bind]
      dsimp only
      split_ifs
      exacts [rfl, result_eq M key small w hy gates l _ hl' fun x hx => hm x (List.mem_of_mem_erase hx)]
    · exact result_eq M key small w hy gates l free hl' hm
/-- The output of a run on wired attempts and gates in range. -/
theorem output_eq (M : Marks) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (w : ∀ x ∈ r.attempts, Wired E.Γ.σ E.a.2 h x)
    {y : ℕ → Vec 5 ℤ} {m : ℕ → Vec 6 ℤ} (hy : ∀ a < r.attempts.length, y a = h.nonce (r.name a))
    (hm : ∀ g < r.gates.length, m g = h.gate (r.gates.getD g default)) (gates : ∀ g p, 0 ≤ m g p ∧ m g p ≤ E.Γ.setting.B) :
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) y m r.slot r.gateSlot (List.range r.attempts.length)
      (List.range r.gates.length) = pure (output r h) :=
  result_eq M key small w hy gates _ _ (fun _ => List.mem_range.1) fun g hg => hm g (List.mem_range.1 hg)
end ExactSeeds.Robust.Proof.Runs
