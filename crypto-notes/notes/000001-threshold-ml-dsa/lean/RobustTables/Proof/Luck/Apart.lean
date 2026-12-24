import RobustTables.Proof.Luck.ApartRules

/-! # A list touches no batch, and a batch touches no other one -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p}

namespace Parted
set_option maxRecDepth 8000
/-- The order touches no batch. -/
abbrev Idle (x : Bytes ⊕ X.Order) : Prop := ∀ a b, Touches x a b → False
theorem idle_hash (z : Bytes) : Idle (X := X) (.inl z) := fun a _ h => by cases a <;> exact h
theorem hashes (z : Bytes) : Only (Idle (X := X)) (hashed z) := Only.hashed (idle_hash z)
theorem digests (pk : PK) (m : Bytes) : Only (Idle (X := X)) (digest hashed pk m) := Prog.Calls.digest (k := 0) hashes pk m
theorem accepted (pk : PK) (m : Bytes) (σ : Sig) : Only (Idle (X := X)) (accepts hashed 55 pk m σ) := Prog.Calls.accepts (k := 0) hashes 55 pk m σ
theorem challenged (mu : Bytes) (w) : Only (Idle (X := X)) (challengeOf hashed mu w) := Prog.Calls.challengeOf (k := 0) hashes mu w

theorem disputes (W : X.Walk) : Only Idle (dispute W).run := by
  unfold dispute
  refine Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun ψ => ?_
  have acc (c) : Only (Idle (X := X)) (accounts W.view.list.signers c).run := Only.run_accounts fun a _ h => by cases a <;> exact h
  dsimp only
  split
  · refine Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun _ => ?_
    refine Only.run_bind (Only.run_orders fun a _ h => by cases a <;> exact h) fun _ => ?_
    refine Only.run_bind (Only.run_does (Only.map (Only.mapM fun _ _ => Only.map (Only.order fun a _ h => by cases a <;> exact h)))) fun _ => ?_
    refine Only.run_bind (Only.run_orders fun a _ h => by cases a <;> exact h) fun _ => ?_
    exact Only.run_bind (Only.run_raise _) fun _ => acc _
  · exact acc _
theorem lanes (v i c k S t) : Only Idle (laneTest (X := X) v i c k S t) := by
  unfold laneTest
  refine Only.bind (Only.sample _) fun _ => Only.bind (Only.order fun a _ h => by cases a <;> exact h) fun _ =>
    Only.bind (Only.order fun a _ h => by cases a <;> exact h) fun _ => ?_
  dsimp only
  split
  · exact Only.bind (Only.pure _) fun _ => Only.pure _
  · exact Only.bind (Only.verdicts fun a _ h => by cases a <;> exact h) fun _ => Only.pure _
theorem rescues (v i c k Z) : Only Idle (rescue (X := X) v i c k Z) := by
  unfold rescue
  refine Only.bind (lanes _ _ _ _ _ _) fun e => Only.ite (Only.pure _) (Only.bind (Only.order fun a _ h => by cases a <;> exact h) fun _ => ?_)
  refine Only.ite ?_ ?_
  · refine Only.bind (Only.pure _) fun _ => ?_
    exact Only.pure _
  · refine Only.bind (lanes _ _ _ _ _ _) fun _ => ?_
    exact Only.pure _
variable (k : Public) (e : Name → Vec 5 Fq)
theorem candidate (l toss i) : Only Idle (candidates (X := X) k l toss i) :=
  Only.bind (Only.order fun a _ h => by cases a <;> exact h) fun _ => Only.bind (digests _ _) fun _ =>
    Only.bind (Only.each fun _ => challenged _ _) fun _ => Only.pure _
theorem assembles (v i z) : Only Idle (assembled (X := X) k e v i z) := Only.bind (candidate _ _ _ _) fun _ => Only.pure _
theorem meets (v i key t) : Only Idle (met (X := X) v i key t) :=
  Only.bind (Only.each fun _ => Only.order fun a _ h => by cases a <;> exact h) fun _ => Only.pure _
theorem releases (m) (l : List ℕ) (W : X.Walk) : Only Idle (release k e m l W).run := by
  induction l generalizing W with
  | nil => exact Only.run_pure _
  | cons n rest ih =>
    unfold release
    refine Only.run_bind (Only.run_does (Only.each fun _ => Only.order fun a _ h => by cases a <;> exact h)) fun _ => ?_
    refine Only.run_bind (Only.run_does (meets _ _ _ _)) fun _ => Only.run_bind (Only.run_does (meets _ _ _ _)) fun _ => ?_
    refine Only.run_ite (ih _) (Only.run_ite ?_ ?_)
    · refine Only.run_bind (Only.run_does (Only.each fun _ => Only.order fun a _ h => by cases a <;> exact h)) fun _ => ?_
      refine Only.run_bind (Only.run_does (assembles _ _ _ _ _)) fun _ => Only.run_bind (Only.run_does (accepted _ _ _)) fun _ => Only.run_ite ?_ ?_
      · exact Only.run_bind (Only.run_orders fun a _ h => by cases a <;> exact h) fun _ => Only.run_pure _
      · refine Only.run_bind (Only.run_does (rescues _ _ _ _ _)) fun r => ?_
        rcases r with _ | ⟨_, _⟩
        · exact Only.run_pure _
        · exact Only.run_bind (Only.run_does (assembles _ _ _ _ _)) fun _ => Only.run_pure _
    · exact Only.run_bind (disputes _) fun _ => Only.run_bind (Only.run_raise _) fun _ => Only.run_pure _
theorem requests (toss) (plan : List ℕ) (D) (W : X.Walk) : Only Idle (rounds k e toss plan D W).run := by
  induction plan generalizing D W with
  | nil => exact Only.run_pure _
  | cons more plan ih =>
    unfold Firm.rounds
    refine Only.run_bind (Only.run_does (Only.mapM fun _ _ => Only.map (candidate _ _ _ _))) fun picks => ?_
    dsimp only
    split
    · exact Only.run_bind (disputes _) fun _ => Only.run_pure _
    · refine Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun m => ?_
      split
      all_goals
        refine Only.run_bind (by first | exact Only.run_does (meets _ _ _ _) | exact Only.run_pure _) fun fit => Only.run_ite ?_ ?_
        · refine Only.run_bind (releases _ _ _ _ _) fun r => ?_
          cases r
          · exact ih _ _
          · exact Only.run_pure _
        · exact Only.run_bind (disputes _) fun _ => Only.run_bind (Only.run_raise _) fun _ => Only.run_pure _
theorem serves (l plan) : Only Idle (serve (X := X) k e l plan) := by
  unfold serve
  refine Only.bind ?_ fun _ => Only.bind (Only.order fun a _ h => by cases a <;> exact h) fun _ => Only.pure _
  refine Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun _ => ?_
  refine Only.run_ite ?_ ?_
  · exact requests _ _ _ _ _ _
  · exact Only.run_bind (disputes _) fun _ => Only.run_pure _

/-! ## The parts of a batch -/
theorem befores (b : Name) : Only (fun x => ∀ a b', Touches x a b' → (a = .names ∨ a = .locks) ∧ b' = b) (before (X := X) b).run := by
  unfold before
  refine Only.run_bind (Only.run_orders fun a _ h => ?_) fun _ => Only.run_bind (Only.run_settle fun a _ h => ?_) fun _ =>
    Only.run_bind (Only.run_round fun a _ h => ?_) fun _ => Only.run_bind (Only.run_orders fun a _ h => ?_) fun _ => Only.run_pure _
  all_goals cases a <;> first | exact h.elim | exact ⟨.inl rfl, h⟩ | exact ⟨.inr rfl, h⟩
theorem betweens (b : Name) (K) : Only (fun x => ∀ a b', Touches x a b' → a = .chooses ∧ b' = b) (between (X := X) b K).run := by
  unfold between
  refine Only.run_bind (Only.run_settle fun a _ h => ?_) fun _ => Only.run_round fun a _ h => ?_
  all_goals cases a <;> first | exact h.elim | exact ⟨rfl, h⟩
theorem examines (S K s a slot c y) : Only Idle (examine (X := X) S K s a slot c y).run := by
  have acc (c) : Only (Idle (X := X)) (accounts S c).run := Only.run_accounts fun a _ h => by cases a <;> exact h
  unfold examine
  refine Only.run_bind (Only.run_orders fun a _ h => by cases a <;> first | exact h | exact absurd h.1 (by simp)) fun w => ?_
  dsimp only
  split
  all_goals
    first | refine Only.run_bind (acc _) fun _ => ?_ | skip
    refine Only.run_bind (Only.run_raise _) fun _ => Only.run_ite ?_ (Only.run_pure _)
    refine Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun _ => ?_
    exact Only.run_ite (Only.run_bind (acc _) fun _ => Only.run_raise _) (Only.run_raise _)
theorem testings (b K slot o s) : Only Idle (testing (X := X) b K slot o s).run :=
  Only.run_bind (Only.run_round fun a _ h => by cases a <;> exact h) fun _ => Only.run_forM fun _ _ => examines _ _ _ _ _ _ _
theorem batch_of {ε : ℝ} (ok : X.Ok ε) {a b : Name} (h : a ∈ X.attempts b) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  cases y <;> simp at e
  subst e; exact ((ok.items b).2 _).1 hy
theorem closings {ε : ℝ} (ok : X.Ok ε) (A b K roots o) :
    Only (fun x => ∀ a b', Touches x a b' → a = .forms ∧ b' = b) (closing (X := X) A b K roots o).run := by
  unfold closing
  refine Only.run_bind (Only.run_does (Only.each fun j => ?_)) fun _ => Only.run_bind (Only.run_raise _) fun _ =>
    Only.run_mapM fun _ _ => Only.run_bind (Only.run_orders fun a _ h => by cases a <;> exact h.elim) fun _ => Only.run_pure _
  unfold rootOf
  refine Only.bind (Only.mapM fun a ha => ?_) fun _ => Only.order fun a _ h => by cases a <;> first | exact h.elim | exact ⟨rfl, h.2⟩
  have e := batch_of ok (List.mem_filter.1 ha).1
  have leaf (s m) : Only (fun x => ∀ a b', Touches x a b' → a = .forms ∧ b' = b) (order (X := X) (.early (.leaf a j s m))) :=
    Only.order fun a _ h => by cases a <;> first | exact h.elim | exact ⟨rfl, h.2.trans e⟩
  refine Only.ite (Only.bind ?_ fun _ => leaf _ _) (leaf _ _)
  unfold remake
  refine Only.bind (Only.order fun a _ h => ?_) fun _ => Only.bind (Only.each fun _ => Only.ite (Only.order fun a _ h => ?_) (Only.pure _)) fun _ => Only.pure _
  all_goals cases a <;> first | exact h.elim | exact absurd h.1 (by simp)
end Parted
open Parted

theorem apart : Apart := fun p X ε ok => ⟨serves, fun b K => ⟨fun A size => by
  rw [split]
  exact Only.run_bind ((befores b).mono fun _ h a b' t => (h a b' t).2) fun _ => Only.run_bind (Only.run_does (Only.sample _)) fun K =>
    Only.run_bind ((betweens b K).mono fun _ h a b' t => (h a b' t).2) fun _ => Only.run_bind (Only.run_does (Only.sample _)) fun _ =>
      Only.run_bind ((testings _ _ _ _ _).mono fun _ h a b' t => (h a b' t).elim) fun _ => (closings ok _ _ _ _ _).mono fun _ h a b' t => (h a b' t).2,
  befores b, betweens b K, testings b K, fun A => closings ok A b K⟩⟩

end RobustTables.Luck
