import LargeTables.Proof.Engine.Plan
import LargeTables.Proof.Engine.Peeks.Proof

/-! All runs of the public program go through states and logs of Reach. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}

theorem Reach.ends {s : Pub G} {τ : Log G} (h : Reach C C' X s τ) (c : G.Call) : Ends (fun r τ' => Reach C C' X r.2 τ') (whole C C' X c s) τ :=
  ends_iff_all.2 fun _ _ n => h.step c n
theorem asks_ask {J : Log G → Peek G → Prop} (z : G.Hash) (s : Pub G) (τ : Log G) : Asks J (ask X z s) τ := asks_map.2 asks_sample
theorem asks_code {J : Log G → Peek G → Prop} {α : Type} (p : G.Code α) (s : Pub G) (τ : Log G) : Asks J (p.serve (ask X) s) τ := by
  induction p generalizing s τ with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b s τ
  | ask z k ih => exact asks_bind.2 ⟨asks_ask _ _ _, (ends_true _ _).mono fun r τ' _ => ih r.1 r.2 τ'⟩
theorem asks_sends {i n p} {s : Pub G} {τ : Log G} (e : Ends (fun r τ' => Reach C C' X r.2 τ') (sends i n p s) τ)
    (h : s.runs i n = some (p, .live)) : Asks (Stands C C' X) (sends i n p s) τ :=
  asks_map.2 (asks_call.2 fun r => ⟨_, n, ends_call.1 (ends_map.1 e) r, h, rfl⟩)
theorem asks_passes (i n p) (s : Pub G) (τ : Log G) : Asks (Stands C C' X) (passes i n p s) τ := by
  refine asks_bind.2 ⟨?_, (ends_true _ _).mono fun _ _ _ => asks_bind.2 ⟨asks_call.2 trivial, (ends_true _ _).mono fun _ _ _ => trivial⟩⟩
  split_ifs
  exacts [asks_map.2 (asks_call.2 trivial), trivial]
theorem put_same {β : Type} (s : G.H → ℕ → β) (i n) (b : β) : Setting.put s i n b i n = b := by simp [Setting.put]

theorem Reach.asks {s : Pub G} {τ : Log G} (h : Reach C C' X s τ) (c : G.Call) : Asks (Stands C C' X) (whole C C' X c s) τ := by
  have e := h.ends c
  cases c with
  | hash z => exact asks_ask _ _ _
  | fix k => trivial
  | store ρ l y => trivial
  | result i n => trivial
  | draw i => simp only [whole]; split_ifs; exacts [asks_map.2 asks_sample, trivial]
  | start i x priv =>
    simp only [whole] at e ⊢
    split at e
    · trivial
    · split_ifs at e ⊢
      · refine asks_bind.2 ⟨asks_ask _ _ _, (ends_bind.1 e).mono fun r τ' e => asks_bind.2 ⟨asks_sends ((ends_bind.1 e).mono fun _ _ e => e) ?_,
          (ends_true _ _).mono fun _ _ _ => trivial⟩⟩
        exact put_same _ _ _ _
      · trivial
  | reply i n a =>
    simp only [whole] at e ⊢
    split at e
    · rename_i p hp
      split_ifs at e ⊢ with due
      · refine asks_bind.2 ⟨asks_call.2 ⟨s, n, h, hp, rfl, due⟩, (ends_bind.1 e).mono fun b τ' e => ?_⟩
        split_ifs at e ⊢
        · refine asks_bind.2 ⟨asks_code _ _ _, (ends_bind.1 e).mono fun ⟨o, s'⟩ τ'' e => ?_⟩
          cases o with
          | none => trivial
          | some L =>
            simp only at e ⊢
            by_cases hL : L.taken = L.levels + 4
            · rw [if_pos hL]; exact asks_map.2 (asks_passes _ _ _ _ _)
            · rw [if_neg hL] at e ⊢; exact asks_sends e (put_same _ _ _ _)
        · trivial
      · trivial
    · trivial

theorem Reach.serve {α : Type} (A : Prog G.Call (Call.Ans G) α) {s : Pub G} {τ : Log G} (h : Reach C C' X s τ) :
    Ends (fun a τ => Reach C C' X a.2 τ) (A.serve (whole C C' X) s) τ ∧ Asks (Stands C C' X) (A.serve (whole C C' X) s) τ := by
  induction A generalizing s τ with
  | ret a => exact ⟨h, trivial⟩
  | draw p k ih => exact ⟨fun b _ => (ih b h).1, fun b _ => (ih b h).2⟩
  | ask c k ih =>
    exact ⟨ends_bind.2 ((h.ends c).mono fun r _ h => (ih r.1 h).1), asks_bind.2 ⟨h.asks c, (h.ends c).mono fun r _ h => (ih r.1 h).2⟩⟩

theorem stepReach : StepReach := fun _ _ _ _ _ A => Reach.serve A .start

end LargeTables.Engine
