import MoulinMajority.Proof.RealXHost
import MoulinMajority.Proof.RealXRows
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Moulin.Engine (nth)
open Common (Layer Game Nothing)
open Common.Hop (Tools Lasts tools lasts Weigh)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

abbrev kemLayer (k : Kit G) (last : α → State G → X Bool) (n : ℕ) (h : Party G) :=
  (above k last).comp ((safe k false).comp (toKem k n h))
def SafeSteps : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool) n h, k.Ok →
  (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) → ∃ Inv : (kemLayer k last n h).σ → Prop,
    (kemLayer k last n h).Steps isOra (Sum.elim (fun _ => false) fun _ => true) Inv (2 ^ 40)

section
variable (k : Kit G) (last : α → State G → X Bool) (n : ℕ) (h : Party G)
abbrev KP (β : Type) := Prog (Option Bytes ⊕ (kemLayer k last n h).Z) (Two CcaReply (kemLayer k last n h).V) β
def oraK (z : Ora) : (kemLayer k last n h).Z := .inl (.inr (.inr z))
def funK (f : Fun) : (kemLayer k last n h).Z := .inr (.inl f)
def gK (s y : Bytes) : KP k last n h Stream :=
  .ask (.inr (funK k last n h (.g s y))) fun z =>
    if e : Tie s y then
      let x := e.2.choose; .ask (.inr (oraK k last n h (.tie x.1 x.2.1))) fun g => .ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else .ret z
def ansK (_ : Unit) : (x : ByteMove G) → KP k last n h x.Reply
  | .ora z => .ask (.inr (oraK k last n h z)) .ret
  | .fn (.g s y) => gK k last n h s y
  | .fn f => .ask (.inr (funK k last n h f)) .ret
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => .ret none
end

theorem reads_kem (k : Kit G) (last : α → State G → X Bool) (n : ℕ) (h : Party G) :
    (kemLayer k last n h).Reads isOra (fun _ => false) (fun _ => ()) (ansK k last n h) (fun _ => 2) := by
  refine ⟨fun s x hx => ?_, fun t x m hx => ?_⟩
  · cases x with
    | ora z => rfl
    | fn f =>
      cases f with
      | hash y => rfl
      | prf a b y => rfl
      | g a y =>
        show Prog.ask _ _ = Prog.ask _ _
        congr 1
        funext z
        by_cases e : Tie a y
        · have e' := e
          unfold Tie at e'
          simp only [dif_pos e', dif_pos e]
          rfl
        · have e' := e
          unfold Tie at e'
          simp only [dif_neg e', dif_neg e]
          rfl
    | _ => exact absurd hx (by simp [isOra])
  · cases x with
    | ora z => exact ⟨by omega, fun _ => trivial⟩
    | fn f =>
      cases f with
      | hash y => exact ⟨by omega, fun _ => trivial⟩
      | prf a b y => exact ⟨by omega, fun _ => trivial⟩
      | g a y =>
        refine ⟨by omega, fun z => ?_⟩
        dsimp only [ansK, gK]
        split
        · exact ⟨by omega, fun _ => trivial⟩
        · trivial
    | _ => exact absurd hx (by simp [isOra])

theorem rows_kem (steps : SafeSteps) {k : Kit G} (hk : k.Ok) (last : α → State G → X Bool)
    (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) 1024) (n : ℕ) (h : Party G) :
    Solver (kemLayer k last n h) isOra (fun _ => false)
      (fun A => (toKem k n h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) 2 (2 ^ 40) False := by
  obtain ⟨Inv, s⟩ := steps G k α last n h hk hl
  have made : Shaped (kemLayer k last n h) isOra (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 2) (2 ^ 40) 2 False :=
    ⟨ansK k last n h, Inv, reads_kem k last n h, s, fun _ _ => trivial, fun e => e.elim⟩
  refine made.solver''' tools lasts (fun A => ?_) rfl (fun e => e.elim) fun e => e.elim
  simp only [kemLayer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]

theorem rows_of (steps : ReducerSteps) (safeSteps : SafeSteps) : SolverCalls := fun G k κ hk =>
  ⟨rows_key steps G k κ hk, rows_sis steps G k κ hk, fun A hA => rows_silent G k κ A hA,
    fun _ last n h hl => rows_kem safeSteps hk last hl n h⟩
end MoulinMajority.ByteMove
