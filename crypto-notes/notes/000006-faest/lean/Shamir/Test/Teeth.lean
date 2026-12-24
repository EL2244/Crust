import Lean
import Shamir.Protocol.SanityBroken
import Shamir.Spec.Polynomials
/-! Tests of the protocol for three members: it loses if two products share a double sharing. -/
namespace Faest.Shamir.Teeth
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Prog hiding pure bind
open Broken Games

/-- Closes a goal b = true by evaluation in the kernel. -/
elab "evaluate" : tactic => do (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

def committee (seeded : Bool) : Committee 3 := ⟨shamir 3, seeded, ⟨fun a _ => a, fun a _ => a⟩, fun m => (m.headD 0, 0)⟩

/-! ## A double sharing that is used twice -/

def secretTimesOne : Product := { name := [0], field := .F2, x := (·.val (.input 0 0)), y := fun _ => 1 }
def zeroTimesZero : Product := { name := [1], field := .F2, x := fun _ => 0, y := fun _ => 0 }

def twoProducts : Listing := .step (.layer [secretTimesOne, zeroTimesZero]) fun _ => .step .check fun _ => .step (.opening []) fun _ => .done

/-- After the inputs, every value is read from one place. -/
def reuse : Choice 3 := ⟨twoProducts, { plainSettings (shamir 3) 1 false false 2 64 with
  first := ⟨fun _ _ _ p => consecutive p, 0, fun _ _ => [], .plain 0⟩
  supply := fun _ _ => ⟨fun _ _ _ _ => consecutive 2, 0, fun _ _ => [], .plain 0⟩ }⟩

def E : Setting 3 := ⟨fun i => i = 1, fun _ _ => (0, 0), fun _ _ _ => false⟩

def acts (b : Bool) : List (Action 3) := [.join 0 [] fun _ => [b], .join 2 [] fun _ => [],
  .send 1 0 [], .send 1 2 [], .deliver 0 2, .deliver 2 0, .send 1 0 [], .send 1 2 [], .deliver 0 2]

/-- The sum of the four words, and the term of the corrupt member. -/
def leak (m : Fin 3 → Fin 3 → List Msg) : Bool :=
  let share := (m 0 1).getD 2 []
  K.bit (total ((m 0 1).getD 3 [] ++ (m 2 1).getD 2 []) id + sum fun p => times ((shamir 3).unit 1 p) (share.getD p 0))

def spy : Env 3 := .unif 1 fun i => script (fun v => leak v.messages == (i = 1)) (acts (i = 1)) (.deliver 2 0)

def fix (a b c d : Bool) (τ : Streams 3) : Streams 3 := fun s k =>
  if s = .share 0 2 ∧ k = 0 then a else if s = .share 0 2 ∧ k = 1 then b else if s = .pad 0 2 ∧ k = 2 then c
  else if s = .group 5 ∧ k = 2 then d else τ s k

def leaks (x : Bool) (τ : Streams 3) : Bool :=
  leak (E.real (protocol (committee true) secretProgram.inputs fun _ => reuse) (committee true).ids τ
    ([] ++ acts x ++ [.deliver 2 0])).messages == x

theorem leaks_fix (x a b c d τ) : leaks x (fix a b c d τ) = true := by
  cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> evaluate

theorem always_leaks (x τ) : leaks x τ = true := by
  rw [show τ = fix (τ (.share 0 2) 0) (τ (.share 0 2) 1) (τ (.pad 0 2) 2) (τ (.group 5) 2) τ from
    funext fun s => funext fun k => by unfold fix; grind]
  exact leaks_fix ..

theorem reuseLoses (B sim) (ε : Rat) (nc : NoCollisions ((committee true).frame B) sim)
    (re : ((committee true).frame B).Realises (protocol (committee true) secretProgram.inputs fun _ => reuse) secretProgram sim ε) :
    1 / 2 ≤ ε := by
  have h := (re.close E spy (by show E.corrupt.size ≤ 1; decide)).1
  rw [no_collision nc, real_eq, Frame.idealProb, ideal_eq] at h
  simp only [spy, val, val_script] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ?_, avg_const,
    avg_congr (g := fun _ => 1 / 2) fun σ => (avg_congr (g := fun _ => 1 / 2) fun c => ?_).trans (avg_const _), avg_const] at h
  · grind
  · have e : ([] ++ acts false ++ [Action.deliver 2 0]).map Action.hide = ([] ++ acts true ++ [Action.deliver 2 0]).map Action.hide := rfl
    have b := box_hide (corrupt := E.corrupt) (R := ((committee true).frame B).roles) (P := secretProgram) (coins := c)
      (S := sim E (cut ((committee true).frame B).ids ((committee true).frame B).length σ)) (fun _ => rfl) e
    rw [avg_two]
    simp only [show decide ((0 : Fin 2) = 1) = false from rfl, decide_true, ideal, e, b]
    generalize leak _ = x
    cases x <;> simp [ind] <;> decide +kernel
  · exact (avg_congr fun i => ind_true (always_leaks _ _)).trans (avg_const _)

/-- Only the use of the streams is at fault. -/
theorem twoProducts_valid : twoProducts.Valid secretProgram where
  wellFormed b h := by
    have e : b = [.layer [secretTimesOne, zeroTimesZero], .check, .opening []] := by
      cases h with | step _ _ h => cases h with | step _ _ h => cases h with | step _ _ h => cases h; rfl
    subst e
    have const (c : K) (before) : Lin.Available (fun _ => c) secretProgram.inputs before := ⟨fun _ _ _ => by grind, fun _ _ _ _ => rfl⟩
    refine ⟨fun before i after e => ?_, by decide, ⟨_, rfl, rfl⟩, fun before p after e m => ?_⟩
    · match before, e with
      | [], e =>
        cases (List.cons.inj e).1
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> refine ⟨fun l hl => ?_, nofun⟩ <;>
          simp only [Product.operands, List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl | rfl
        · exact ⟨fun _ _ _ => (K.add_zero _).symm, fun _ _ e _ => e (.input 0 0) (show 0 < 1 by decide)⟩
        all_goals exact const _ _
      | [_], e => cases (List.cons.inj (List.cons.inj e).2).1; trivial
      | [_, _], e =>
        cases (List.cons.inj e).1
        cases (List.cons.inj (List.cons.inj e).2).1
        cases (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
        exact ⟨rfl, nofun⟩
      | _ :: _ :: _ :: _, e => simp at e
    · have : p ∈ products _ := e ▸ List.mem_append_right before (.head after)
      simp only [products, Instr.products, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> cases m
  computes _ _ _ := rfl

/-- With separate places, the same test fails on some streams. -/
theorem apartHides : (leak (E.real (protocol (committee true) secretProgram.inputs fun _ => ⟨twoProducts,
    { reuse.settings with supply := fun _ _ => ⟨fun _ t _ _ => consecutive (2 + t), 0, fun _ _ => [], .plain 0⟩ }⟩)
    (committee true).ids (fun s k => s = .group 5 ∧ k = 2) ([] ++ acts false ++ [.deliver 2 0])).messages) = true := by evaluate

end Faest.Shamir.Teeth
