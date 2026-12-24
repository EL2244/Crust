import Gyre.Async.Quantum.Proof.Hashed.DoomTwin
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Hiding Classical
open Gyre.Async.Coupling.Luck (EnvU badOn badM mK mM)
open Gyre.Async.Base.Luck (callM)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {c c' : Ctx Fq (V L) ℕ} {s : Sd L} {st : Step} {j : ℕ}
  {ts v : List (V L)} {a : V L}

theorem badOn_twin {E : EnvU L} {τ τ' dg dg' last} (h : Twin c c' s [dg.deal] [dg'.deal]) (hw : c'.digestW dg' = c.digestW dg)
    (hr : ∀ b, 2 * b + 2 < v.length → τ' (.check s st j false ⟨some dg', [], ts, v.take (2 * b + 2)⟩) =
      τ (.check s st j false ⟨some dg, [], ts, v.take (2 * b + 2)⟩))
    (ha : drop (degree s.committee) a ∈ badOn E c τ (.check s st j last ⟨some dg, [], ts, v⟩)) :
    a ∈ badOn E c' τ' (.check s st j last ⟨some dg', [], ts, v⟩) := by
  have e2 : Chk.η c' s dg' = Chk.η c s dg := h.shape
  have e : roundsIn (degree s.committee) τ' (fun w => .check s st j false ⟨some dg', [], ts, w⟩) v =
      roundsIn _ τ (fun w => .check s st j false ⟨some dg, [], ts, w⟩) v := by
    funext m b
    unfold roundsIn
    split_ifs with hb
    · rw [hr _ hb]
    · rfl
  simp only [badOn, Set.mem_ofPred_eq, zetaIn, down_drop] at ha ⊢
  rw [e2, e]
  refine ⟨ha.1, ?_⟩
  have := ha.2
  split_ifs at this ⊢
  exacts [h.end hw this, this.imp fun _ k => ⟨k.1, h.round hw k.2⟩]
theorem badM_twin {p : Game.Setup L} {υ υ' Ds Ds' hs hs' e n} (h : Twin c c' s Ds Ds') (hne : Ds ≠ []) (h0 : n ≠ 0)
    (e0 : υ' (callM s Ds' st j hs' [] [] 0) = υ (callM s Ds st j hs [] [] 0))
    (e1 : n ≠ 1 → υ' (callM s Ds' st j hs' ts [] 1) = υ (callM s Ds st j hs ts [] 1))
    (hr : ∀ b, 2 * b + 2 < v.length → υ' (callM s Ds' st j hs' ts (v.take (2 * b + 2)) 2) =
      υ (callM s Ds st j hs ts (v.take (2 * b + 2)) 2))
    (ha : drop (degree s.committee) a ∈ badM p c υ e (callM s Ds st j hs ts v n)) :
    a ∈ badM p c' υ' e (callM s Ds' st j hs' ts v n) := by
  have e2 : roundsIn (degree s.committee) υ' (callM s Ds' st j hs' ts · 2) v = roundsIn _ υ (callM s Ds st j hs ts · 2) v := by
    funext m b
    unfold roundsIn
    split_ifs with hb
    · rw [hr _ hb]
    · rfl
  simp only [badM, Set.mem_ofPred_eq, thetaIn, zetaIn, down_drop, if_neg h0] at ha ⊢
  rw [h.shapes, e0, e2]
  refine ⟨ha.1, ?_⟩
  have := ha.2
  by_cases h1 : n = 1
  · rw [if_pos h1] at this ⊢
    exact ⟨this.1, h.omega hne this.2⟩
  rw [if_neg h1] at this ⊢
  rw [e1 h1]
  split_ifs at this ⊢
  exacts [this.imp fun _ k => ⟨k.1, h.roundM hne k.2⟩, h.endM hne this]
theorem badM_zero {p : Game.Setup L} {υ υ' Ds Ds' hs e} (h : Twin c c' s Ds Ds') (hne : Ds ≠ [])
    (ha : drop (degree s.committee) a ∈ badM p c υ e (callM s Ds st j hs [] [] 0)) :
    ∃ k ∈ s.members, ∃ y, hs[k - 1]? = some y ∧ y.1 ≠ [] ∧
      a ∈ badM p c' υ' e (callM s Ds' st j (List.replicate (k - 1) ([], 0) ++ [y]) [] [] 0) := by
  simp only [badM, Set.mem_ofPred_eq, thetaIn, down_drop, if_true] at ha ⊢
  obtain ⟨vals, t1, t2, k, hk, xs, salt, e1, e2, t3⟩ := h.king hne ha.2
  refine ⟨k, hk, _, e1, fun e => ?_, ha.1, vals, t1, t2, k, hk, xs, salt, by simp, e2, t3⟩
  obtain rfl : xs = [] := e
  simp [Ctx.vecFor] at e2
omit [Fintype L] in
theorem ans_of {es : List (In (V L) × Ans L)} {i y} (h : es[i]?.map (·.2) = some y) :
    ans s es i = drop (degree s.committee) y.2 := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [ans, List.getD_eq_getElem?_getD, List.getElem?_map, hz, Option.map_some, Option.getD_some]
end Gyre.Async.Hashed.Doom
