import Seed.Proof.LazyPhaseDigests
/-! # The IND-CCA terms of the phase with real digests belong to two brief lazy reductions, one over the other -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Lazy
open Classical Common Function Seed.Lz Seed.Phase Seed.Phase.Real

section
variable {D Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {cells : Cells D} {o : Q' → Bool}
theorem keeps_calls {Z : Type} {V : Z → Type} [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z))
    (t : Prog (Q' ⊕ Z) (Two R' V) β) (T) {n : ℕ} (h : ∀ U, (onTab (fill T U) t).Calls o n) :
    (t.serve (keeps ν) T).Calls o n := by
  induction t generalizing T n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b T fun U => h U b
  | ask x k ih =>
    rcases x with y | z
    · exact ⟨(h (Classical.arbitrary _)).1, fun r => ih r T fun U => (h U).2 r⟩
    · cases hT : T z with
      | some v =>
        simp only [Prog.serve, keeps, hT]
        refine ih v T fun U => ?_
        have := h U
        rwa [show onTab (fill T U) (.ask (.inr z) k) = onTab (fill T U) (k (fill T U z)) from rfl,
          show fill T U z = v by simp [fill, hT]] at this
      | none =>
        simp only [Prog.serve, keeps, hT]
        refine fun v => ih v (update T z (some v)) fun U => ?_
        have := h (update U z v)
        have e : fill T (update U z v) = fill (update T z (some v)) U := funext fun w => by
          by_cases c : w = z
          · subst c; simp [fill, hT]
          · simp [fill, update_of_ne c]
        rwa [show onTab (fill T (update U z v)) (.ask (.inr z) k) =
          onTab (fill T (update U z v)) (k (fill T (update U z v) z)) from rfl,
          show fill T (update U z v) z = v by simp [fill, hT], e] at this
/-- The lazy form makes no more calls of a kind than the reduction. -/
theorem run_calls [Fintype D] [Nonempty D] (t : Reader cells Q' R' β) {n : ℕ}
    (h : (whole D >>= fun d => onTable cells d t).Calls o n) : (aside cells.law t).Calls o n :=
  Prog.Calls.map (keeps_calls _ t _ fun U => by
    have := h (cells.get.symm U)
    rw [show fill (fun _ => none) U = cells.get (cells.get.symm U) from (cells.get.apply_symm_apply U).symm]
    exact (congrArg (fun g => (t.via g).Calls o n) (funext fun x => by cases x <;> rfl)).mp this)
end

variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} {Hs : Type} [Fintype Hs] [Nonempty Hs]
/-- The term of each link belongs to M over L, and the calls and reads of both are linear in rounds and calls. -/
theorem phase_term (kem : Kem Sd Cn EK DK Ct K) (c : Code w.toCore Hs) (l : Link F f) :
    ∃ (L : Lazy (hashCells w Hs) (DCall w.toCore Hs) (DCall.Reply Sd Cn) (KCall w.toCore) (KCall.Reply Sd Cn) α α)
      (M : EK → Ct × K → Lazy (kemCells Sd Cn w) (KCall w.toCore) (KCall.Reply Sd Cn) Ct (fun _ => K) α Bool),
      L.Brief (cost (· matches .act (.round ..)) (40 * (Fintype.card F + 1) ^ 2) 2) 2 ∧
      (∀ ek y, (M ek y).Brief (cost (· matches .act (.round ..)) (112 * (Fintype.card F + 1) ^ 2) 2) 0) ∧
      ∀ 𝒜, (∀ b, kem.cca (toCca kem l (toObjects c 𝒜)) b = kem.cca (fun ek y => (M ek y).run (L.run 𝒜)) b) ∧
        ∀ n q, 𝒜.Calls (· matches .act (.round ..)) n → 𝒜.Calls (fun _ => true) q →
          (L.reader 𝒜).Calls (fun _ => true) (40 * (Fintype.card F + 1) ^ 2 * n + 2 * q + 2 * 2) ∧
          ∀ ek y, ((M ek y).reader (L.run 𝒜)).Calls (fun _ => true)
            (112 * (Fintype.card F + 1) ^ 2 * n + 2 * q + 2 * 0) := by
  obtain ⟨L, hL, eL⟩ := lazily (Ph.phaseDigests c kem α).1
  choose M hM eM using fun ek y => lazily (Ph.phaseKem (w := w) kem α l ek y).1
  refine ⟨L, M, hL, hM, fun 𝒜 => ⟨fun b => ?_, fun n q hn hq => ⟨reader_calls _ hL hn hq, fun ek y => ?_⟩⟩⟩
  · simp only [Seed.Kem.cca, odds, fun ek y => ((same_run (.refl _) (eM ek y (toObjects c 𝒜))).trans
      (run_same (M ek y) (same_run (.refl _) (eL 𝒜)))) Unit]
  · obtain ⟨a, b, -⟩ := (Ph.phaseDigests c kem α).2 𝒜 n q hn hq
    rw [eL 𝒜] at a b
    exact reader_calls _ (hM ek y) (run_calls _ a) (run_calls _ b)
/-- At 3,329 points both reductions together read fewer than 2^31 cells a round. -/
theorem phase_count (hF : Fintype.card F = 3329) :
    40 * (Fintype.card F + 1) ^ 2 + 112 * (Fintype.card F + 1) ^ 2 < 2 ^ 31 := by rw [hF]; norm_num
end Seed.Witness.Lazy
