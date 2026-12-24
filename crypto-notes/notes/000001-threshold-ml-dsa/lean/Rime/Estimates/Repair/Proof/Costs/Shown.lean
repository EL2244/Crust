import Rime.Estimates.Proof.Costs.Shown
import Rime.Estimates.Proof.Costs.StepBase
import Rime.Estimates.Repair.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.ShownShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Tool Rime.Estimates.Repair.Shown
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Costs (kept owing rank_le set_le after_le reply_spends)
theorem shownAided : ShownAided := fun ρ W C' => by
  refine ⟨fun s : Above ρ W => Few kept s.links, owing, fun i => ⟨(few_start rfl).1, ?_⟩, fun x (s : Above ρ W) hx i => ?_,
    fun _ _ _ => trivial⟩
  · show owing _ ≤ 1; simp [owing, (few_start (rank := kept) (v := (⟨none, none⟩ : Keep ρ W)) rfl).2]
  have hb (x : Rest.Dealt.Call (Low ρ W)) (hx : ¬ isOra' x) : Law.Calls (every Rest.Dealt.Call.isOra) (Shown.below x) 0 :=
    calls_call _ (congrArg Bool.toNat (eq_false_of_ne_true hx)).le
  have up {β : Type} : ∀ (b : β × Above ρ W) j j', (Few kept b.2.links ∧ owing b.2 ≤ j) → j ≤ j' → Few kept b.2.links ∧ owing b.2 ≤ j' :=
    fun _ _ _ u v => ⟨u.1, u.2.trans v⟩
  show Earns _ _ (host C' x s) _ _
  cases x with
  | s | f => exact absurd rfl hx
  | tries => exact ⟨Nat.zero_le _, fun r => by cases r <;> exact ⟨i, le_rfl⟩⟩
  | deal => exact ⟨Nat.zero_le _, fun r => by cases r <;> exact ⟨i, le_rfl⟩⟩
  | load j E k =>
    show _ ∧ _; split
    · split_ifs <;> exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | name gid sid vs =>
    refine earns_of_spends up ?_ le_rfl
    rw [host]; split_ifs with h
    · have e : owing s = 1 + Costs.load kept s.links := by simp [owing, h.2.1]
      refine Law.spends_bind.2 (Law.spends_of_calls (k := 1) (calls_one _) (by omega) fun _ n₁ l₁ => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) (calls_sample _) (Nat.zero_le _) fun _ n₂ l₂ => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_loads (b := 0) hb ..) (by omega) fun _ n₃ l₃ => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (hb _ nofun) (by omega) fun _ n₄ l₄ => ⟨i, ?_⟩)
      show 0 + Costs.load kept s.links ≤ n₄
      omega
    · exact ⟨i, le_rfl⟩
  | request j l free y =>
    have u := set_le i (j, l)
    have fw (x : Rest.Masked.Req ρ W) : Earns (every Rest.Dealt.Call.isOra) signed
        ((fun r => (r.1, { s with links := update s.links (j, l) r.2 })) <$> forward j l free x (s.links (j, l))) (owing s)
        fun y r => Few kept y.2.links ∧ owing y.2 ≤ r :=
      ⟨Nat.zero_le _, fun r => ⟨(u _).1, by
        have := after_le j l free x r.1 r.2 (s.links (j, l)); have := (u (after x r.1 r.2 (s.links (j, l)))).2
        show (if s.hints = none then 1 else 0) + Costs.load kept (update s.links (j, l) (after x r.1 r.2 (s.links (j, l)))) ≤ owing s - 0 + signed (.request j l free x) (r.1, r.2)
        unfold owing; omega⟩⟩
    cases y with
    | offer => exact fw .offer
    | commit => exact fw (.commit ..)
    | reveal => exact fw (.reveal ..)
    | sign => exact fw (.sign ..)
    | answer a want =>
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le ((rank_le i (j, l)).trans (show Costs.load kept s.links ≤ owing s from Nat.le_add_left ..))
      refine earns_of_spends up (Law.spends_map.2 (Law.spends_map.2 ((spends_via (c := fun _ => true) (fun _ => calls_one _)
        (reply_spends _ a want (s.links (j, l)) d) e.ge).imp fun z _ ⟨_, v, w⟩ => ⟨(u _).1, ?_⟩))) le_rfl
      have := (u z.2).2
      show (if s.hints = none then 1 else 0) + Costs.load kept (update s.links (j, l) z.2) ≤ _
      unfold owing at e; omega
end Rime.Estimates.Repair.Costs
