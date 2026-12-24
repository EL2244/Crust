import Nunatak.Engine.Proof.Facts.Restrict
/-! # A signer's coins of the dealer's proof are the dealer's -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

section Answer
variable {Q : Type} {R : Q → Type} (o : (x : Q) → R x)

theorem answerOf_pure {α : Type} (a : α) : answerOf o (pure a : Prog Q R α) = some a := rfl

theorem answerOf_call (x : Q) : answerOf o (call x : Prog Q R (R x)) = some (o x) := rfl

theorem answerOf_bind {α β : Type} (p : Prog Q R α) (f : α → Prog Q R β) :
    answerOf o (p >>= f) = (answerOf o p).bind fun a => answerOf o (f a) := by
  show answerOf o (Prog.bind p f) = _
  induction p with
  | ret a => rfl
  | draw p k _ => rfl
  | ask x k ih => exact ih (o x)
end Answer

section Coins
variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem answerOf_ask' (x : Call F M) : answerOf o (ask' x) = some (o x) := rfl

theorem proveFS_answer (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    ∃ r, answerOf o (proveFS pr u v l₁ l₂ st₁ pv salt s g0) = some r := by
  simp only [proveFS, answerOf_bind, answerOf_pure, answerOf_ask', Option.bind_some]
  exact ⟨_, rfl⟩

theorem dealerCoins_of_proveFS (I : Inputs F M) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ : Stream F) (pv : F.E)
    (salt : B32) (g0 : B64) (lv : Fin 5 → LevelVals F) (gs : Fin 6 → B64) (pts : Fin 5 → F.E) (wt : ℕ → F.E)
    (h : answerOf o (proveFS pr u v l₁ l₂ st₁ pv salt I.sid g0) = some (lv, gs, pts, wt)) :
    answerOf o (I.dealerCoins gs) = some (wt, pts) := by
  simp only [proveFS, answerOf_bind, answerOf_pure, ask', call, answerOf, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, hgs, hpts, hwt⟩ := h
  subst hgs hpts hwt
  simp only [Inputs.dealerCoins, answerOf_bind, answerOf_pure, ask', call, answerOf, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, List.take_succ_cons,
    List.take_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨trivial, ?_⟩
  funext i
  fin_cases i <;> rfl

theorem field_level_reads (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E)
    (q q' : Fin 5 → F.E) (i : Fin 5) (h : ∀ k : Fin 5, k < i → q k = q' k) :
    Check.Field.level F pr u v l₁ l₂ w st₁ pv q i = Check.Field.level F pr u v l₁ l₂ w st₁ pv q' i := by
  funext p
  simp only [Check.Field.level]
  rw [Engine.Check.levelReads _ _ pr u v l₁ l₂ w _ pv q q' i h]

theorem proveFS_digests (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid)
    (g0 : B64) (lv : Fin 5 → LevelVals F) (gs : Fin 6 → B64) (pts : Fin 5 → F.E) (wt : ℕ → F.E)
    (h : answerOf o (proveFS pr u v l₁ l₂ st₁ pv salt s g0) = some (lv, gs, pts, wt)) :
    gs 0 = g0 ∧ (∀ i : Fin 5, gs i.succ = o (.digest salt s (.level i (lv i)))) ∧
      (∀ i, lv i = Check.Field.level F pr u v l₁ l₂ wt st₁ pv pts i) := by
  simp only [proveFS, answerOf_bind, answerOf_pure, ask', call, answerOf, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨hlv, hgs, hpts, hwt⟩ := h
  subst hlv hgs hpts hwt
  refine ⟨rfl, fun i => by fin_cases i <;> rfl, fun i => ?_⟩
  fin_cases i <;> exact field_level_reads _ _ _ _ _ _ _ _ _ _ _ _ (fun k hk => by
    fin_cases k <;> simp_all [Function.update, Fin.lt_def])

theorem digests_one (I : Inputs F M) (p : PartOne F M) : answerOf o (I.digests (.inl p)) = some p.1 := rfl

theorem digests_two (I : Inputs F M) (p : PartTwo F M) :
    ∃ gs : Fin 6 → B64, answerOf o (I.digests (.inr p)) = some gs ∧
      gs 0 = o (.digest (I.seedD I.sid).salt I.sid (.dealt p.1)) ∧
      ∀ i : Fin 5, gs i.succ = o (.digest (I.seedD I.sid).salt I.sid (.level i (p.2.1 i))) := by
  simp only [Inputs.digests, answerOf_bind, answerOf_pure, ask', call, answerOf, Option.bind_some]
  exact ⟨_, rfl, rfl, fun i => by fin_cases i <;> rfl⟩
end Coins

theorem sameCoins : SameCoins :=
  ⟨fun F M o I pr u v l₁ l₂ st₁ pv salt g0 lv gs pts wt h => dealerCoins_of_proveFS o I pr u v l₁ l₂ st₁ pv salt g0 lv gs pts wt h,
    fun F M o pr u v l₁ l₂ st₁ pv salt s g0 lv gs pts wt h => proveFS_digests o pr u v l₁ l₂ st₁ pv salt s g0 lv gs pts wt h,
    fun F M o I p => digests_one o I p, fun F M o I p => digests_two o I p⟩
end Nunatak.Engine.Facts
