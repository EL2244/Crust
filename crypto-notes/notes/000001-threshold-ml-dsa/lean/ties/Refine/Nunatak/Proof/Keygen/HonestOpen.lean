import Refine.Nunatak.Proof.Keygen.HonestModel
/-! # The pieces and openings of an honest run -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest.Session
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

theorem xor_turn (f : Party → Rho) (p : Party) : xor (xor (f p) (f (p + 1))) (f (p + 2)) = xor (xor (f 0) (f 1)) (f 2) := by
  funext i
  refine Fin.ext ?_
  simp only [Nunatak.Engine.Keygen.xor, Fin.xor_val_of_two_pow (w := 8)]
  rcases three_cases p with rfl | rfl | rfl
  · rfl
  · show (f 1 i).val ^^^ (f 2 i).val ^^^ (f 0 i).val = _; ac_rfl
  · show (f 2 i).val ^^^ (f 0 i).val ^^^ (f 1 i).val = _; ac_rfl
theorem add_turn (f : Party → Vec 6 Fq) (p : Party) : f p + f (p + 1) + f (p + 2) = f 0 + f 1 + f 2 := by
  rcases three_cases p with rfl | rfl | rfl
  · rfl
  · show f 1 + f 2 + f 0 = _; abel
  · show f 2 + f 0 + f 1 = _; abel
theorem near : ∀ p : Party, p + 1 ≠ p ∧ p + 2 ≠ p ∧ p + 2 ≠ p + 1 := by decide
theorem other_end : ∀ i j : Party, j ≠ i → i ≠ j + 1 → j + 1 ≠ i := fun _ _ _ h => h.symm
theorem third_facts : ∀ i j : Party, i ≠ j → third i j ≠ i ∧ third i j ≠ j := by decide

variable {H : Hashes} {W : Session} {b : Role} {k : ℕ} {st : State H} {own : Bytes} (h : W.Knows H b k st)
include h
theorem Knows.piece (l : 3 < k) {p : Party} (e : p ≠ W.ρ b) : run H own (st.piece p) = some (W.piece H p) := by
  obtain ⟨a, rfl⟩ := W.ρ.surjective p
  replace e : a ≠ b := fun x => e (congrArg _ x)
  unfold PState.piece PState.letter Session.piece
  rw [h.roles, Equiv.symm_apply_apply]
  rcases three_cases a with rfl | rfl | rfl
  · rw [if_pos (by decide)]
    unfold PState.pieceCAt
    rw [h.role]
    rcases three_cases b with rfl | rfl | rfl
    · exact absurd rfl e
    · simp only [if_true, PState.dOneAtE₁, PState.dTwoAtE₁, run_bind, run_body, h.dealtOne (by decide),
        h.digits (K := 2) (by decide), h.seedPiece (K := 0) (by decide), h.gotAt (r := 3) (a := 2) l rfl, Option.bind_some, run_pure]
      rfl
    · simp only [Fin.reduceEq, if_false, PState.dOneAtE₂, PState.dTwoAtE₂, run_bind, run_body, h.dealtTwoAtE₂ (by omega),
        h.digits (K := 2) (by decide), h.seedPiece (K := 1) (by decide), h.gotAt (r := 2) (a := 1) (by omega) rfl,
        Option.bind_some, run_pure]
      rfl
  · rw [if_neg (by decide)]; exact h.seedPiece (K := 1) e
  · rw [if_neg (by decide)]; exact h.seedPiece (K := 0) e
theorem Knows.rhoPiece {p : Party} (e : p ≠ W.ρ b) : run H own (st.rhoPiece noExt p) = some (W.recAt H p).rho := by
  simp [PState.rhoPiece, h.valuesAt e]
theorem Knows.tPiece (l : 3 < k) {p : Party} (e : p ≠ W.ρ b) :
    run H own (st.tPiece noExt (expandA (W.rho H)) p) = some (W.tp H p) := by
  simp [PState.tPiece, h.piece l e, tp]
theorem Knows.rhoOpening {j : Party} (e : j ≠ W.ρ b) : run H own (st.rhoOpening noExt j) = some (W.rhoOp H (W.ρ b) j) := by
  unfold PState.rhoOpening rhoOp
  rw [run_bind, h.rhoPiece e, Option.bind_some, h.me]
  split
  · rfl
  · rename_i x; simp [h.valuesAt (Ne.symm x)]
theorem Knows.tOpening (l : 3 < k) {j : Party} (e : j ≠ W.ρ b) :
    run H own (st.tOpening noExt (expandA (W.rho H)) j) = some (W.tOp H (W.ρ b) j) := by
  unfold PState.tOpening tOp
  rw [run_bind, h.tPiece l e, Option.bind_some, h.me]
  split
  · rfl
  · rename_i x; simp [h.valuesAt (Ne.symm x)]
theorem Knows.rhoSent (l : (if b = 0 then 5 else 6) < k) {j : Party} (e : j ≠ W.ρ b) : ∃ x,
    st.got (if W.ρ.symm j = 0 then 6 else 5) j = some x ∧ (x = .rho (W.rhoOp H j (W.ρ b)) ∨ ∃ y, x = .rhoT (W.rhoOp H j (W.ρ b)) y) := by
  obtain ⟨a, rfl⟩ := W.ρ.surjective j
  replace e : a ≠ b := fun x => e (congrArg _ x)
  rw [Equiv.symm_apply_apply]
  by_cases z : a = 0
  · subst z
    rw [if_neg e.symm] at l
    exact ⟨.rhoT (W.rhoOp H (W.ρ 0) (W.ρ b)) (W.tOp H (W.ρ 0) (W.ρ b)), h.got 6 l 0 _ (by simp [body, e]), .inr ⟨_, rfl⟩⟩
  · rw [if_neg z]
    exact ⟨_, h.got 5 (by split at l <;> omega) a _ (by simp [body, e, z]), .inl rfl⟩
theorem Knows.rhoNow (l : (if b = 0 then 5 else 6) < k) : run H own (st.rhoNow noExt) = some (W.rho H) := by
  obtain ⟨n₁, n₂, n₃⟩ := near (W.ρ b)
  obtain ⟨x₁, e₁, c₁⟩ := h.rhoSent l n₁
  obtain ⟨x₂, e₂, c₂⟩ := h.rhoSent l n₂
  have : run H own st.rhoReceived = some (W.rhoOp H (W.ρ b + 1) (W.ρ b), W.rhoOp H (W.ρ b + 2) (W.ρ b)) := by
    unfold PState.rhoReceived
    simp only [run_bind, run_body, h.roles, h.me, e₁, e₂, Option.bind_some]
    rcases c₁ with rfl | ⟨_, rfl⟩ <;> rcases c₂ with rfl | ⟨_, rfl⟩ <;> simp
  unfold PState.rhoNow
  rw [run_bind, this, Option.bind_some, rhoOp, rhoOp, if_pos rfl, if_neg n₃]
  unfold PState.takeRho
  rw [h.me]
  simp only [run_bind, run_valuesAt, h.valuesAt n₁, h.rhoPiece n₁, h.rhoPiece n₂, Option.bind_some, run_macRho, run_need,
    run_pure, if_true]
  exact congrArg some (xor_turn (fun p => (W.recAt H p).rho) _)
theorem Knows.tSent (l : 7 < k) {j : Party} (e : j ≠ W.ρ b) : ∃ x,
    st.got (if W.ρ.symm j = 0 then 6 else 7) j = some x ∧ (x = .t (W.tOp H j (W.ρ b)) ∨ ∃ y, x = .rhoT y (W.tOp H j (W.ρ b))) := by
  obtain ⟨a, rfl⟩ := W.ρ.surjective j
  replace e : a ≠ b := fun x => e (congrArg _ x)
  rw [Equiv.symm_apply_apply]
  by_cases z : a = 0
  · subst z
    exact ⟨.rhoT (W.rhoOp H (W.ρ 0) (W.ρ b)) (W.tOp H (W.ρ 0) (W.ρ b)), h.got 6 (by omega) 0 _ (by simp [body, e]), .inr ⟨_, rfl⟩⟩
  · rw [if_neg z]
    exact ⟨_, h.got 7 l a _ (by simp [body, e, z]), .inl rfl⟩
theorem Knows.tReceived (l : 7 < k) :
    run H own st.tReceived = some (W.tOp H (W.ρ b + 1) (W.ρ b), W.tOp H (W.ρ b + 2) (W.ρ b)) := by
  obtain ⟨n₁, n₂, -⟩ := near (W.ρ b)
  obtain ⟨x₁, e₁, c₁⟩ := h.tSent l n₁
  obtain ⟨x₂, e₂, c₂⟩ := h.tSent l n₂
  unfold PState.tReceived
  simp only [run_bind, run_body, h.roles, h.me, e₁, e₂, Option.bind_some]
  rcases c₁ with rfl | ⟨_, rfl⟩ <;> rcases c₂ with rfl | ⟨_, rfl⟩ <;> simp
theorem Knows.takeT (l : 3 < k) : run H own (st.takeT noExt (expandA (W.rho H)) (W.tOp H (W.ρ b + 1) (W.ρ b))
    (W.tOp H (W.ρ b + 2) (W.ρ b))) = some (W.t H) := by
  obtain ⟨n₁, n₂, n₃⟩ := near (W.ρ b)
  simp only [PState.takeT, run_bind, h.me, run_valuesAt, h.valuesAt n₁, h.tPiece l n₁, h.tPiece l n₂, Option.bind_some,
    tOp, if_true, if_neg n₃, run_macT, run_need, run_pure]
  rw [if_pos (by rw [h.me])]
  exact congrArg some (add_turn (W.tp H) _)
theorem Knows.echoTo (l : 3 < k) {i j : Party} (e : third i j ≠ W.ρ b) :
    run H own (st.echoTo (W.rho H) (W.t H) i j) = some (W.echo H i j) := by
  unfold PState.echoTo
  rw [run_bind, run_valuesAt, Option.bind_some, h.valuesAt e, run_bind, h.piece l e, h.sid]; rfl
theorem Knows.pieceHashOf (l : 3 < k) {j : Party} (e : j ≠ W.ρ b) : run H own (st.pieceHashOf j) = some (W.hash H j) := by
  simp [PState.pieceHashOf, h.valuesAt e, h.piece l e, hash]

end Refine.Nunatak.Keygen.Honest.Session
