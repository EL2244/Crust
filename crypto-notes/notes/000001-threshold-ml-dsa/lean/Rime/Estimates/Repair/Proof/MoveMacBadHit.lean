import Rime.Estimates.Repair.Proof.MoveMacBadPath
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Estimates.Repair.Still.Keygen (Cell Below)
variable {G : Setting} {T : Signer G} {α : Type}

theorem macPt_inj {i i' : Input} (h : macPt (G := G) i = macPt i') : i = i' := by
  obtain ⟨k, gid, j, sec⟩ := i; obtain ⟨k', gid', j', sec'⟩ := i'
  simp only [macPt, Spot.fresh.injEq, Still.Keygen.SeedUse.mac.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
theorem macPath_nonmac {P : Option (Input × Dig) → α → Prop} {z : Spot G} (hz : isMac z = false)
    {k : Spot.Ans z → Mid T α} (h : MacPath P (.ask (.inr z) k)) : ∀ v, MacPath P (k v) := by
  rcases z with _ | ⟨k', _ | _ | _ | _⟩ | _ | _ | _ | _ <;> first | exact h | simp [isMac] at hz
theorem macPath_mac {P : Option (Input × Dig) → α → Prop} {i : Input} {k : Spot.Ans (macPt (G := G) i) → Mid T α}
    (h : MacPath P (.ask (.inr (macPt i)) k)) : ∀ v : Dig, Law.Calls cM (k v) 0 ∧ Leaves (P (some (i, v))) (k v) := h
theorem macPath_step {P : Option (Input × Dig) → α → Prop} {p : Mid T α} (h : MacPath P p) (t : Still.State T)
    (U : Tab (V3 T)) : ∀ r ∈ (lazyT law3 (p.serve down t) U).support, (SameMacs U r.2 ∧ P none r.1.1) ∨
      ∃ i v, r.2 (.inl (macPt i)) = some v ∧ (∀ i', i' ≠ i → r.2 (.inl (macPt i')) = U (.inl (macPt i'))) ∧
        P (some (i, v)) r.1.1 := by
  have tr {U U' : Tab (V3 T)} (e : SameMacs U U') {r : (α × Still.State T) × Tab (V3 T)}
      (h : (SameMacs U' r.2 ∧ P none r.1.1) ∨ ∃ i v, r.2 (.inl (macPt i)) = some v ∧
        (∀ i', i' ≠ i → r.2 (.inl (macPt i')) = U' (.inl (macPt i'))) ∧ P (some (i, v)) r.1.1) :
      (SameMacs U r.2 ∧ P none r.1.1) ∨ ∃ i v, r.2 (.inl (macPt i)) = some v ∧
        (∀ i', i' ≠ i → r.2 (.inl (macPt i')) = U (.inl (macPt i'))) ∧ P (some (i, v)) r.1.1 := by
    rcases h with ⟨a, b⟩ | ⟨i, v, a, b, c⟩
    · exact .inl ⟨e.trans a, b⟩
    · exact .inr ⟨i, v, a, fun i' n => (b i' n).trans (e i'), c⟩
  induction p generalizing t U with
  | ret a =>
    intro r hr; simp only [Prog.serve, lazyT_ret, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
    exact .inl ⟨fun _ => rfl, h⟩
  | draw q k ih =>
    intro r hr
    simp only [Prog.serve, lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b (h b hb) t U r hr
  | ask y k ih =>
    intro r hr
    rcases y with x | z
    · rw [serve_below, lazyT_bind] at hr
      obtain ⟨r₁, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact tr (fun _ => second_spot _ U r₁ h₁ _) (ih r₁.1.1 (h _) r₁.1.2 r₁.2 r hr)
    · change r ∈ (lazyT law3 (.ask (.inl z) fun v => (k v).serve down t) U).support at hr
      cases hz : isMac z with
      | false =>
        have h' := macPath_nonmac hz h
        cases e : U (.inl z) with
        | some v => rw [lazyT_ask_some _ e] at hr; exact ih v (h' v) t U r hr
        | none =>
          rw [lazyT_ask_none _ e] at hr
          obtain ⟨v, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          exact tr (sameMacs_update (ne_macPt hz) v) (ih v (h' v) t _ r hr)
      | true =>
        obtain ⟨i, rfl⟩ := isMac_eq hz
        have h' := macPath_mac h
        cases e : U (.inl (macPt i)) with
        | some v =>
          rw [lazyT_ask_some _ e] at hr
          have s := nomac_serve (h' v).1 t U r hr
          exact .inr ⟨i, v, (s i).trans e, fun i' _ => s i', leaves_serve (h' v).2 t U r hr⟩
        | none =>
          rw [lazyT_ask_none _ e] at hr
          obtain ⟨v, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          have s := nomac_serve (h' v).1 t _ r hr
          refine .inr ⟨i, v, (s i).trans (upd_self U _ _), fun i' n => (s i').trans (upd_ne U _ ?_),
            leaves_serve (h' v).2 t _ r hr⟩
          intro q; exact n (macPt_inj (Sum.inl.inj q))
end Rime.Estimates.Repair.Moves.MacHop
