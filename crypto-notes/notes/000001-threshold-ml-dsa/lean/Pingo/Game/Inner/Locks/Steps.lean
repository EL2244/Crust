import Pingo.Game.Inner.Locks.Defs

/-! # Pingo: stages 8 and 9 on the calls part and tryKey -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ} {vw pid : Dig}
  {x : Scene Γ} {b : Serial} {L : Layout Γ} {j : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F}

theorem law_abs {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Inv : σ → Prop} (abs : σ → τ) (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (q : Common.Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h q s).map (fun r => (r.1, abs r.2)) = lawWith h' q (abs s) := by
  induction q generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, fun b => ih b hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)

theorem found_some : found l vw = some (x, pid, b, L) ↔ l.scene vw = some x ∧ l.place x.ct = some (pid, b, L) := by
  rw [found]; rcases l.scene vw with _ | y <;> simp
  aesop
theorem found_layout (h : found l vw = some (x, pid, b, L)) : ((l.scene vw).bind (l.place ·.ct)).map (·.2.2) = some L := by
  simp [(found_some.1 h).1, (found_some.1 h).2]
theorem found_none (h : found l vw = none) : (l.scene vw).bind (l.place ·.ct) = none := by
  rw [found] at h; rcases e : l.scene vw with _ | y <;> simpa [e] using h

theorem eight_part (h : found l vw = some (x, pid, b, L)) :
    stage C key part 8 l (.part vw j p) s = pure (x.partAt (s.at C L) L vw (Γ.seat j b p) j, s) := by
  have h' := h; rw [found] at h'
  simp only [stage, base, truth, layoutFor, found_layout h, h', Nat.reduceLT, if_true, Option.elim_some, map_pure]
theorem eight_try {q : Place Γ} (h : found l vw = some (x, pid, b, L)) (hq : L.S q ∉ C) (hk : q ∈ Γ.keepers b) :
    stage C key part 8 l (.tryKey vw (L.S q) ξ) s = pure (if keyAt (s.at C L) L vw q ≠ ξ then (none, s) else
      if Released C l (s.at C L) L b x vw q then (s.lock vw q, s) else (none, { s with bad := True })) := by
  have h' := h; rw [found] at h'
  simp only [stage, base, truth, layoutFor, found_layout h, h', Nat.reduceLT, if_true, Option.elim_some, map_pure]
  by_cases e : ∃ p, L.S p = L.S q ∧ L.S q ∉ C ∧ p ∈ Γ.keepers b ∧ keyAt (s.at C L) L vw p = ξ
  · have c : e.choose = q := L.S.injective e.choose_spec.1
    rw [dif_pos e, if_neg (not_not.2 (c ▸ e.choose_spec.2.2.2)), c]
    by_cases r : Released C l (s.at C L) L b x vw q
    · rw [if_pos r]; rw [Released] at r; rw [if_pos r]
    · rw [if_neg r]; rw [Released] at r; rw [if_neg r]; simp only [Truth.flag, or_true]
  · rw [dif_neg e, if_pos fun c => e ⟨q, rfl, hq, hk, c⟩]
theorem eight_try_miss (h : found l vw = some (x, pid, b, L)) (e : ¬ ∃ q, L.S q = i ∧ i ∉ C ∧ q ∈ Γ.keepers b) :
    stage C key part 8 l (.tryKey vw i ξ) s = pure (none, s) := by
  have h' := h; rw [found] at h'
  simp only [stage, base, truth, layoutFor, found_layout h, h', Nat.reduceLT, if_true, Option.elim_some, map_pure]
  rw [dif_neg fun ⟨q, a, b, c, _⟩ => e ⟨q, a, b, c⟩]
theorem eight_try_none (h : found l vw = none) : stage C key part 8 l (.tryKey vw i ξ) s = pure (none, s) := by
  have h' := h; rw [found] at h'
  simp only [stage, base, truth, h', Nat.reduceLT, if_true, Option.elim_none, map_pure]
theorem nine_part (h : found l vw = some (x, pid, b, L)) (t : Fips) : lawWith fipsRo (stage C key part 9 l (.part vw j p) s) t =
    if l.Closes C L vw j p ∧ x.Clears s.tapes L C then
      (if L.S (Γ.seat j b p) ∈ C then .pure (keyAt s.tapes L vw (Γ.seat j b p)) else Common.unif F).map
        fun ξ => ((ξ - before C l s L x vw (Γ.seat j b p) p, closed C s vw (L.S (Γ.seat j b p)) ξ), t)
    else (Common.unif F).map fun a => ((a, s), t) := by
  have h' := h; rw [found] at h'
  simp only [stage, parts, h', Nat.reduceLT, if_true, if_false, Option.elim_some, pure_bind]
  by_cases c : l.Closes C L vw j p ∧ x.Clears s.tapes L C
  · rw [if_pos c, if_pos c]
    by_cases k : L.S (Γ.seat j b p) ∈ C
    · simp only [if_pos k, closed, before, pure_bind, PMF.pure_map, lawWith_pure]
    · simp only [if_neg k, closed, before, lawWith_sample_seq, lawWith_pure]; rfl
  · rw [if_neg c, if_neg c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem nine_try : stage C key part 9 l (.tryKey vw i ξ) s = pure (if s.key vw i = some ξ then ((l.scene vw).bind (l.place ·.ct)).bind fun y =>
    (s.locks vw).bind fun u => if e : ∃ p, y.2.2.S p = i then some (u e.choose) else none else none, s) := by
  simp only [stage, Nat.reduceLT, if_false]
end Pingo.Game.Locks
