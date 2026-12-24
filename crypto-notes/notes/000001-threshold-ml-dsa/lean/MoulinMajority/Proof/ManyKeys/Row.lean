import MoulinMajority.Model.Bytes.ManyKeys
import MoulinMajority.Proof.RealXAboveMarks
noncomputable section
namespace MoulinMajority.ManyKeys
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking
open Moulin.Engine (nth)
open Common (Layer Game Nothing)
open Common.Hop (Tools Lasts tools lasts Weigh)
open Shared.Gauss.Tool
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

abbrev manyLayer (k : Kit G) (last : α → State G → X Bool) := (above k last).comp ((safe k false).comp (toMany k))

section
variable (k : Kit G) (last : α → State G → X Bool)
abbrev KP (β : Type) := Prog (Ask (Hosts k) ⊕ (manyLayer k last).Z) (Two Ask.Reply (manyLayer k last).V) β
def oraK (z : Ora) : (manyLayer k last).Z := .inl (.inr (.inr z))
def funK (f : Fun) : (manyLayer k last).Z := .inr (.inl f)
def gK (s y : Bytes) : KP k last Stream :=
  .ask (.inr (funK k last (.g s y))) fun z =>
    if e : ByteMove.Tie s y then
      let x := e.2.choose; .ask (.inr (oraK k last (.tie x.1 x.2.1))) fun g => .ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else .ret z
def ansK (_ : Unit) : (x : ByteMove G) → KP k last x.Reply
  | .ora z => .ask (.inr (oraK k last z)) .ret
  | .fn (.g s y) => gK k last s y
  | .fn f => .ask (.inr (funK k last f)) .ret
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => .ret none
end

theorem reads_kem (k : Kit G) (last : α → State G → X Bool) :
    (manyLayer k last).Reads ByteMove.isOra (fun _ => false) (fun _ => ()) (ansK k last) (fun _ => 2) := by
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
        by_cases e : ByteMove.Tie a y
        · have e' := e
          unfold ByteMove.Tie at e'
          simp only [dif_pos e', dif_pos e]
          rfl
        · have e' := e
          unfold ByteMove.Tie at e'
          simp only [dif_neg e', dif_neg e]
          rfl
    | _ => exact absurd hx (by simp [ByteMove.isOra])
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
    | _ => exact absurd hx (by simp [ByteMove.isOra])

variable (k : Kit G)
theorem many_profile : (toMany k).Profile (fun _ => false) (fun _ => false) (fun _ => 1) := fun _ _ hx => absurd hx (by simp)
theorem many_steps : (toMany k).Steps (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) 0 :=
  ⟨fun _ => Law.calls_iff.1 (ByteMove.calls_none _), fun _ _ _ _ => Law.calls_iff.1 (ByteMove.calls_none _), fun _ _ _ => ByteMove.calls_none _⟩
theorem safeMany_profile : ((safe k false).comp (toMany k)).Profile Sec.isOra (fun _ => false) (fun _ => 1) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (ByteMove.safe_profile1 k)).2.2 _ _ _ _ _ _ _ (many_profile k)
theorem safeMany_steps : ((safe k false).comp (toMany k)).Steps Sec.isOra
    (Sum.elim (fun _ => false) fun _ => true) (fun _ => True ∧ True) 8 :=
  ByteMove.steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (safe k false) (toMany k) Sec.isOra (fun _ => false) (fun _ => false)
    (fun _ => 1) (fun _ => True) (fun _ => True) 8 1 0 (many_profile k) (ByteMove.safe_steps8 k) (ByteMove.safe_moves k) (many_steps k))
    (by norm_num)

theorem row : KemSolverCalls := by
  intro G k α last hk hl
  obtain ⟨Inv, s1, s2⟩ := ByteMove.above_steps G k α last hk hl
  have s := ByteMove.steps_mono (w' := 2 ^ 40) (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k last) ((safe k false).comp (toMany k))
    ByteMove.isOra Sec.isOra (fun _ => false) (fun _ => 1) Inv (fun _ => True ∧ True) (2 ^ 39) (2 ^ 30) 8 (safeMany_profile k) s1 s2
    (safeMany_steps k)) (by norm_num)
  have made : Hop.Shaped (manyLayer k last) ByteMove.isOra (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 2) (2 ^ 40) 2 False :=
    ⟨ansK k last, _, reads_kem k last, s, fun _ _ => trivial, fun e => e.elim⟩
  refine made.solver''' tools lasts (fun A => ?_) rfl (fun e => e.elim) fun e => e.elim
  simp only [manyLayer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
end MoulinMajority.ManyKeys
