import Rime.Mldsa87.Proof.EndFlipStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)

theorem noDraw_accepted (k : PK) (mu : Dig) (y : Bytes) :
    NoDraw (accepted (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) k mu y) := by
  unfold accepted
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_probe (s : Slots ρ T) (y : Bytes) : NoDraw (probe O s y) := by
  unfold probe
  split_ifs
  · refine noDraw_bind (noDraw_call _) fun a => ?_
    split
    · exact noDraw_bind (noDraw_view O _ _ _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
        noDraw_bind (noDraw_each fun _ => by rw [read_plain]; exact noDraw_pick _) fun _ => trivial
    · trivial
  · trivial
theorem noDraw_claim (s : Slots ρ T) (y : Bytes) : NoDraw (claim (Cn := Cn) O .plain s y) := by
  unfold claim
  split_ifs
  · refine noDraw_bind (noDraw_call _) fun a => ?_
    split
    · exact noDraw_bind (noDraw_view O _ _ _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
        noDraw_bind (noDraw_call _) fun _ => trivial
    · trivial
  · trivial
theorem noDraw_close (o : Dig × Bytes) (s : State ρ T) : NoDraw (close O o s) := by
  unfold close
  refine noDraw_map _ ?_
  cases s.dealt with
  | none => trivial
  | some t =>
    refine noDraw_bind (by rw [read_plain]; exact noDraw_accepted _ _ _) fun r => ?_
    cases r with
    | none => trivial
    | some y => exact noDraw_map _ (noDraw_probe O _ _)
theorem noDraw_ending (w : Win) (o : Dig × Bytes) (s : State ρ T) : NoDraw (ending O .plain w o s) := by
  unfold ending
  cases s.dealt with
  | none => trivial
  | some t =>
    refine noDraw_bind (by rw [read_plain]; exact noDraw_accepted _ _ _) fun r => ?_
    cases r with
    | none => trivial
    | some y => cases w with
      | given => trivial
      | unset => exact noDraw_map _ (noDraw_claim O _ _)
theorem probe_some (s : Slots ρ T) (y : Bytes) (e : Info ρ T) (h : Hop.eval g (probe O s y) = some e) :
    s e.tk = some e.d ∧ e.v = vw O g e.d e.tk e.mu ∧ e.β = g (.coins (some e.d, e.tk, e.mu)) ∧
      e.p = fun k => pk g (e.v.x k) := by
  unfold probe at h
  split_ifs at h with hl
  · simp only [eval_bind, eval_call] at h
    split at h
    · rename_i c
      simp only [eval_bind, eval_call, eval_each, eval_pure, Option.some.injEq] at h
      subst h
      refine ⟨c.choose_spec.2, rfl, rfl, ?_⟩
      funext k; simp only [pk, read_plain]
    · simp at h
  · simp at h
theorem claim_none (s : Slots ρ T) (y : Bytes) : Hop.eval g (claim (Cn := Cn) O .plain s y) = none ↔
    ¬ ∃ e ∈ Hop.eval g (probe O s y), ∃ k, e.d.All e.β k ∧ e.v.Lone k ∧ e.v.x k = y := by
  unfold claim probe
  split_ifs with hl
  · simp only [eval_bind, eval_call]
    split
    · simp only [eval_bind, eval_call, eval_each, eval_pure, Option.mem_def, Option.some.injEq, exists_eq_left', addr_plain]
      split_ifs with c
      · exact ⟨fun h => (by cases h), fun h => (h c).elim⟩
      · exact ⟨fun _ => c, fun _ => rfl⟩
    · simp
  · simp
end Rime.Mldsa87.Ideal.Flipping
