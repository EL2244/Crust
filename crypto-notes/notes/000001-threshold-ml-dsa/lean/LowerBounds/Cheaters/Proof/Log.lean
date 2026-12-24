import LowerBounds.Cheaters.Statement.Log
/-! # Proofs on the log with no bound on delay -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common
open scoped ENNReal

variable {ι E : Type}

theorem ledger_length (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) :
    ∀ h, (ledger post delay h).blocks.length = h
  | 0 => rfl
  | h + 1 => by simp [ledger, Ledger.step, ledger_length post delay h]

theorem blocks_succ (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) (h : ℕ) :
    (ledger post delay (h + 1)).blocks = (ledger post delay h).blocks ++ [(ledger post delay (h + 1)).due h] := by
  simp only [ledger, Ledger.step, ledger_length]

theorem slowLooksSilent_holds : SlowLooksSilent := by
  intro ι E post delay i stop H
  let delay' : ι → List (Block ι E) → ℕ := slow delay i stop H
  have key : ∀ h, h ≤ H → (ledger post delay' h).blocks = (ledger (stopping post i stop) delay h).blocks ∧
      ∀ k < H, (ledger post delay' h).due k = (ledger (stopping post i stop) delay h).due k := by
    intro h
    induction h with
    | zero => intro _; exact ⟨rfl, fun _ _ => rfl⟩
    | succ h ih =>
      intro hh
      obtain ⟨hb, hd⟩ := ih (by omega)
      have hlen : (ledger post delay' h).blocks.length = h := ledger_length _ _ h
      have hdue : ∀ k < H, (ledger post delay' (h + 1)).due k = (ledger (stopping post i stop) delay (h + 1)).due k := by
        intro k hk
        simp only [ledger, Ledger.step]
        rw [hd k hk, hb]
        congr 1
        ext ⟨j, e⟩
        simp only [Set.mem_ofPred_eq, stopping, delay', slow]
        rw [← hb, hlen]
        by_cases hj : j = i ∧ stop (ledger post delay' h).blocks
        · simp only [hj, and_self, if_true, reduceCtorEq, false_and, iff_false, not_and]; intro _; omega
        · simp [hj]
      refine ⟨?_, hdue⟩
      rw [blocks_succ, blocks_succ, hb, hdue h (by omega)]
  exact (key H le_rfl).1

theorem due_mono (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) (k : ℕ) {h m : ℕ}
    (hm : h ≤ m) : (ledger post delay h).due k ⊆ (ledger post delay m).due k := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun x hx => by simp only [ledger, Ledger.step]; exact Or.inl hx

theorem postsEnter_holds : PostsEnter := by
  intro ι E post delay h j e hp
  set δ := delay j (ledger post delay h).blocks
  rw [blocks_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ledger_length]),
    ledger_length, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  refine due_mono post delay (h + δ) (by omega : h + 1 ≤ h + δ + 1) ?_
  simp only [ledger, Ledger.step]
  exact Or.inr ⟨hp, by rw [ledger_length]⟩

end LowerBounds.Cheaters
