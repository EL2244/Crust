import Gyre.Records.Late.Proof.StepRel
import Gyre.Records.Late.Proof.StepBlank
/-! # The code of one move, unfolded in both games -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ : Type} {R : Q → Type}

/-- A move of a process in the game of `Gyre.Reshare`, other than a deal. -/
def engineStep (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (mv : Reshare.Move p) (s : Reshare.State p) (z : σ) :
    Prog (Q ⊕ Ask p) (Two R Ask.Reply) (List Fq × Reshare.State p × σ) := match s.procs[n]? with
  | none => pure ([], s, z)
  | some x => x.members.elim (pure ([], s, z)) fun M => Reshare.step Γ H E hook ω n x (x.task, M) mv s z
theorem engine_vouch (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.vouch n) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.vouch n) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_step_vouch (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p) (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.vouch n) s z = if x.halted then pure ([], s, z) else
      match (Reshare.node Γ H E ω s sid x.party x.view).1 with
      | .echo _ => pure ([], { s with said := (x.party, sid, .vouch x.view) :: s.said }, z)
      | _ => pure ([], s, z) := by
  unfold Reshare.step
  dsimp only
  rcases hn : Reshare.node Γ H E ω s sid x.party x.view with ⟨c, lk⟩
  cases c <;> cases hh : x.halted <;> simp

/-- The late game's state after a vouch. -/
def lateVouch (s : State κ) (n : ℕ) : State κ := match s.procs[n]? with
  | some x => match x.batch, x.halted, x.seen, (place Γ H E s x).1 with
    | some _, false, some V, .echo _ => { s with procs := s.procs.set n { x with said := (.vouch V.V, V.rest) :: x.said } }
    | _, _, _, _ => s
  | none => s
theorem late_vouch (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ)) :
    (drive F Γ H E hook ω (.vouch n) s z).serve (resolveT F T) l = pure (([], lateVouch (Γ := Γ) (H := H) (E := E) s n, z), l) := by
  unfold lateVouch
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp [drive, Move.proc, hx, hb, step, hp, hh, hV]

theorem echo_iff (G : Γ.Good) (s : State κ) (x : Proc κ) :
    (∃ k, (place Γ H E s.blank x.blank).1 = .echo k) ↔ (∃ k, (place Γ H E s x).1 = .echo k) := by
  have h := place_blank (H := H) (E := E) G s x
  constructor
  · rintro ⟨k, hk⟩; exact (shape_cases h.1).2.2.1 k hk
  · rintro ⟨k, hk⟩; exact (shape_cases h.1.symm).2.2.1 k hk
theorem set_blank (s : State κ) (n : ℕ) (x₁ : Proc κ) :
    ({ s with procs := s.procs.set n x₁ } : State κ).blank = { s.blank with procs := s.blank.procs.set n x₁.blank } := by
  simp [State.blank, List.map_set]
theorem vouch_blank (G : Γ.Good) (s : State κ) (n : ℕ) :
    lateVouch (Γ := Γ) (H := H) (E := E) s.blank n = (lateVouch (Γ := Γ) (H := H) (E := E) s n).blank := by
  unfold lateVouch
  cases hx : s.procs[n]? with
  | none => simp [hx]
  | some x =>
    have hxb : s.blank.procs[n]? = some x.blank := by simp [hx]
    rw [hxb]
    simp only [blank_batch, blank_halted, blank_seen]
    have e := echo_iff (H := H) (E := E) G s x
    cases x.batch <;> cases x.halted <;> cases x.seen <;> try rfl
    rename_i b V
    rcases hc : (place Γ H E s x).1 with _ | _ | k | _ | _ | _ | _ | _ | _ <;>
      rcases hc' : (place Γ H E s.blank x.blank).1 with _ | _ | k' | _ | _ | _ | _ | _ | _ <;>
      simp_all [set_blank] <;> rfl

/-- The faces that a shadow shows. -/
theorem faces_blank (G : Γ.Good) (t : State κ) (n : ℕ) :
    ((t.blank.procs[n]?).map fun x => (x.toFace, kind (place Γ H E t.blank x).1, (place Γ H E t.blank x).2)) =
      (t.procs[n]?).map fun x => (x.toFace, kind (place Γ H E t x).1, (place Γ H E t x).2) := by
  cases h : t.procs[n]? with
  | none => simp [h]
  | some x => simp only [blank_getElem, h, Option.map_some]; exact congrArg some (face_blank G t x)
theorem log_blank (t : State κ) (l : List (Entry κ)) : ({ t with log := l } : State κ).blank = { t.blank with log := l } := rfl
end Gyre.Records.Late
