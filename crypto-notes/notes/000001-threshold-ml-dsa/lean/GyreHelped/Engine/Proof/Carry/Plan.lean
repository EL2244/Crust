import GyreHelped.Engine.Proof.Carry.Link
/-! # The steps of carrying a cell, as statements, and their join

`Carries` follows from a bijection that gives the link (`ThetaExists`) and from the steps, one statement for each kind of move:
the moves that read no secret (`StepQuiet`), the moves of processes (`StepProc`), the hand-off (`StepHandoff`), the take of a
label (`StepAccept`) and the three rounds (`StepRound`). This file states them and joins them (`carries`); the start and the end
are proved here. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The middle game's host on the draws `x`. -/
abbrev midHost {n : ℕ} (gp : ℕ) (x : Draws p L n) :=
  midAnswer H expandA sl gp n (x.2.1, expandA x.2.1) x.2.2.1.secret x.2.2.2.1 (fun k => toBareDraw (x.2.2.2.2 k)) x.1
/-- One move, on linked tables and related states, while the game can still end in the cell: the game's host with shifted streams
and the middle game's host are twins that keep the relation. -/
def StepOK {n : ℕ} (gp : ℕ) (π : State p L) (ω₁ : Table p L) (x : Draws p L n) (mv : Move p L) : Prop :=
  ∀ s w, Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → Beside expandA sl gp x s w →
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ mv s) (midHost H expandA sl gp x mv w)
end Step

/-- Every move of the kind that `kind` marks is a step of `StepOK` on linked tables. -/
def StepsFor (kind : ∀ {p : Setup} {L : Layer.LockField}, Move p L → Prop) : Prop :=
  ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (gp n : ℕ) (π : State p L)
    (ω₁ : Table p L) (x : Draws p L n), p.Ok → Linked H expandA sl gp n π ω₁ x →
    ∀ mv : Move p L, kind mv → StepOK H expandA sl gp π ω₁ x mv
/-- The moves that read no secret: the coin hash, `G`, starts, nonces and a holder's read of the last messages. -/
def Move.Quiet : Move p L → Prop
  | .coin _ | .oracle _ | .start .. | .keygen .. | .join .. | .nonce _ | .receive .. => True
  | _ => False
/-- A round of signing. -/
def Move.Round : Move p L → Prop
  | .round1 .. | .round2 .. | .round3 .. => True
  | _ => False
/-- **Quiet moves.** -/
def StepQuiet : Prop := StepsFor fun mv => mv.Quiet
/-- **Moves of processes.** -/
def StepProc : Prop := StepsFor fun mv => mv.proc.isSome
/-- **The hand-off.** -/
def StepHandoff : Prop := StepsFor fun mv => mv matches .handoff ..
/-- **The take of a label.** -/
def StepAccept : Prop := StepsFor fun mv => mv matches .accept ..
/-- **The rounds.** -/
def StepRound : Prop := StepsFor fun mv => mv.Round
/-- The coins of key generation agree: two honest helpers that read a coin of one run's key generation after the same inputs read
the same coin. A run of the game keeps this, since the coin hash is a random oracle of the inputs. -/
def KeyCoinsAgree (s : State p L) : Prop := ∀ (r : Run p) (a b : Fin p.M) (x y : Proc p 1) (W : List (Input 1)) (c c' : Ext Fq),
  a ∉ p.Ch → b ∉ p.Ch → s.keyProc (.inl a) r = some x → s.keyProc (.inl b) r = some y → W ++ [.coin c] <+: x.view →
    W ++ [.coin c'] <+: y.view → c = c'
/-- **The bijection of a cell** that gives the link, for every table that reaches the cell with a win. -/
def ThetaExists : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L), p.Ok → L.ℓ * sl.d ≤ 3124 →
    (∃ ω, Reached H expandA sl ω π ∧ ∃ b, WonAt H expandA sl gp n ω (b, π)) → KeyCoinsAgree π →
  ∃ Θ : Draws p L n ≃ Draws p L n, ∀ x, Reached H expandA sl (Θ x).1 π → (∃ b, WonAt H expandA sl gp n (Θ x).1 (b, π)) →
    Linked H expandA sl gp n π (Θ x).1 x

/-! ## The start and the end -/

section Ends
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
theorem beside_start {n : ℕ} (gp : ℕ) (x : Draws p L n) : Beside expandA sl gp x State.empty MidState.start := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MidState.start, Bare.State.empty, State.empty]
  · intro K r hK; simp [MidState.start, Bare.State.empty] at hK
  · simp [MidState.start, Bare.State.empty, State.empty]
  · intro a; simp [MidState.start, Bare.State.empty, State.empty]
  · intro a rec j h; simp [MidState.start, Bare.State.empty] at h

/-- A signed message of the bare layer is signed under the planted run in the game. -/
theorem signed_of_bare {n : ℕ} (gp : ℕ) (x : Draws p L n) (s : State p L) (w : MidState p L)
    (hb : Beside expandA sl gp x s w) (r : Run p) (hr : s.born[gp]? = some r) (m : Bytes)
    (hne : ∀ a ∈ s.lanes r, (a.1.req.signers \ p.Cs).Nonempty) (hs : w.2.Signed p.Cs m) : s.Signed r m := by
  obtain ⟨a, rec, ha, hm⟩ := hs
  have e := hb.recs a
  rw [ha, hr] at e
  simp only [Option.bind_some] at e
  obtain ⟨k, hk, e⟩ := Option.bind_eq_some_iff.1 e.symm
  obtain ⟨K, -, hrec⟩ := Option.map_eq_some_iff.1 e
  rw [← hrec] at hm
  simp only [bareRec] at hm
  obtain ⟨hk1, hk2, -⟩ := List.idxOf?_eq_some_iff.1 hk
  have hmem : a ∈ s.lanes r := List.mem_of_mem_take (hk2 ▸ List.getElem_mem hk1)
  refine ⟨a, ?_, hne a hmem, fun j hj => hm j hj⟩
  unfold State.lanes at hmem
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at hmem
  obtain ⟨lab, ⟨-, hl⟩, g, -, l, -, rfl⟩ := hmem
  simpa using hl
end Ends
end GyreHelped.Engine
