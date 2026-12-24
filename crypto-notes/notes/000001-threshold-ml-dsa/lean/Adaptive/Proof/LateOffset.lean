import Adaptive.Proof.ZeroSum

set_option linter.unusedSectionVars false

namespace Adaptive.ZeroSum

open Finset

variable {N : ℕ} {L Γ : Type} [DecidableEq L] [AddCommGroup Γ] (S : L → Finset (Fin N))

theorem replay_of_outputs {Act Out Tape Tape' : Type} (s : System Act Out Tape)
    (s' : System Act Out Tape') (t : Tape) (t' : Tape') (as : List Act)
    (h : (replay s t as).map Prod.snd = (replay s' t' as).map Prod.snd) :
    replay s t as = replay s' t' as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay, List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨by rw [h.1], ih h.2⟩

theorem realLate_outputs (h : Fin N) (δ : L → Γ) (t : Tape N L Γ) (as : List (Late N L Γ))
    (hs : Settled S δ as) :
    (replay (realLate S h) t as).map Prod.snd =
      (replay (real S fun ℓ i => if i = h then δ ℓ else 0) t (as.map Prod.fst)).map Prod.snd := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay, List.map_cons, ih hs.2]
    congr 1
    obtain ⟨a, d⟩ := a
    cases a with
    | send i ℓ v =>
      simp only [realLate, real]
      split
      · rename_i hm
        rw [show d ℓ = δ ℓ from hs.1 ℓ i (by simp [send_sent S _ v hm])]
      · rfl
    | corrupt i => rfl

theorem leak_congr (d δ : L → Γ) (as : List (Act N L Γ)) (a : Act N L Γ) (hA : Alive S (a :: as))
    (h : ∀ ℓ i, ((book S (a :: as)).sent ℓ i).isSome = true → d ℓ = δ ℓ) :
    leak S d as a = leak S δ as a := by
  have key : ∀ ℓ, (book S (a :: as)).Closed S ℓ → d ℓ = δ ℓ := by
    intro ℓ hc
    obtain ⟨j, hj, hn⟩ := hA ℓ
    exact h ℓ j (hc j (mem_sdiff.mpr ⟨hj, hn⟩))
  cases a with
  | send i ℓ v =>
    simp only [leak]
    split
    · split
      · rename_i hc; rw [key ℓ hc]
      · rfl
    · rfl
  | corrupt i =>
    simp only [leak]
    split
    · rfl
    · congr 1
      funext ℓ
      split
      · rename_i hc; rw [key ℓ hc.2]
      · rfl

theorem leaksLate_eq (δ : L → Γ) (as : List (Late N L Γ)) (hs : Settled S δ as)
    (hA : Alive S (as.map Prod.fst)) : leaksLate S as = leaks S δ (as.map Prod.fst) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [leaksLate, List.map_cons, leaks]
    rw [ih hs.2 (Alive.tail S hA), leak_congr S a.2 δ _ a.1 hA hs.1]

theorem idealLate_outputs (δ : L → Γ) (t : Tape N L Γ) (as : List (Late N L Γ))
    (hs : Settled S δ as) (hA : Alive S (as.map Prod.fst)) :
    (replay (idealLate S) t as).map Prod.snd =
      (replay (ideal S δ) t (as.map Prod.fst)).map Prod.snd := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay, List.map_cons, ih hs.2 (Alive.tail S hA)]
    congr 1
    simp only [idealLate, ideal]
    rw [leaksLate_eq S δ as hs.2 (Alive.tail S hA), leak_congr S a.2 δ _ a.1 hA hs.1]

theorem lateOffsetClaim : LateOffsetClaim := by
  intro N L Γ _ _ _ _ S h env n W hW
  refine chance_eq _ _ (fun as => (∃ δ : L → Γ, (∀ ℓ, δ ℓ ≠ 0 → h ∈ S ℓ) ∧ Settled S δ as) ∧
    h ∉ (book S (as.map Prod.fst)).corrupt ∧ Alive S (as.map Prod.fst)) rfl ?_ env n W hW
  rintro as ⟨⟨δ, hδ, hs⟩, hh, hA⟩
  obtain ⟨φ, hφ⟩ := shift S δ (fun ℓ i => if i = h then δ ℓ else 0) (as.map Prod.fst) hA
    (fun ℓ i hi => by rw [if_neg]; rintro rfl; exact hh hi)
    (fun ℓ => by by_cases e : δ ℓ = 0 <;> simp [e, hδ ℓ])
  refine ⟨φ, fun t => replay_of_outputs _ _ _ _ as ?_⟩
  rw [realLate_outputs S h δ t as hs, idealLate_outputs S δ _ as hs hA, hφ]

end Adaptive.ZeroSum
