import MoulinMajority.Sealed.OnBytes.Chosen.Proof.FlowingShape
/-! # Run keys of key runs and seeds of wide integers as names of a box -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev Name (G : Setup) := (Option (Handle G) × Dig × Pr G) ⊕ Party G × Source × Dig
abbrev Rest (G : Setup) := Pr G ⊕ Unit
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two (fun _ => PairStreams) fun _ => Dig
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws (fun _ => unif _) fun _ => unif _
abbrev BoxAt (G : Setup) := Hop.Keyed.Cell Dig (Name G) (Rest G) ⊕ At G
abbrev Boxed (G : Setup) : BoxAt G → Type := Many.Low Dig (Name G) (Rest.Ans G) (Below G)
/-- The reads over the cells of the box. -/
def mixed (late : Bool) : (a : Read G) → Prog (BoxAt G) (Boxed G) a.Ans
  | .cell (.inl (.inl (.base (.streams rk a b)))) => .ask (.inl (.base rk (.inl (a, b)))) .ret
  | .cell (.inl (.inr (.base (.source y)))) => .ask (.inl (.base y (.inr ()))) .ret
  | .cell z => .ask (.inr z) .ret
  | .run h rid p _ => .ask (.inr (.inl (.inr (.run h rid p)))) .ret
  | .seeds i u th => .ask (.inr (.inl (.inl (.seeds i u th)))) .ret
  | .flow h rid a b _ => Many.low (N := Dig) (K := Name G) (Y := Rest.Ans G) (V := Below G) late (.inl (.eval (.inl (h, rid, pairOf a b)) (.inl (a, b)))) >>= fun f : PairStreams =>
      .ask (.inr (.inl (.inr (.pad h rid a b)))) fun p : Pad => .ret (update f .online p)
  | .wide i u th => Many.low (N := Dig) (K := Name G) (Y := Rest.Ans G) (V := Below G) late (.inl (.eval (.inr (i, u, th)) (.inr ()))) >>= fun y : Dig =>
      .ask (.inr (.inl (.inr (.base (.wide y))))) .ret
/-- The same, where the private stream holds the late pad. -/
def merged : (a : Read G) → Prog (BoxAt G) (Boxed G) a.Ans
  | .flow h rid a b _ => .ask (.inl (.own (.inl (h, rid, pairOf a b)) (.inl (a, b)))) .ret
  | a => mixed true a
theorem cell_cases (z : At G) : (∃ rk a b, z = .inl (.inl (.base (.streams rk a b)))) ∨ (∃ y, z = .inl (.inr (.base (.source y)))) ∨
    boxed z = false ∧ ∀ late, mixed late (.cell z) = .ask (.inr z) .ret := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x with
      | streams rk a b => exact .inl ⟨rk, a, b, rfl⟩
      | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
    | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
  · cases c with
    | base x => cases x with
      | source y => exact .inr (.inl ⟨y, rfl⟩)
      | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
    | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
  · exact .inr (.inr ⟨rfl, fun _ => rfl⟩)

inductive First (G : Setup)
  | side (z : At G) | streams (rk : Dig) (a b : Party G) | wide (y : Dig) | run (h : Option (Handle G)) (rid : Dig) (p : Pr G)
  | seed (i : Party G) (u : Source) (th : Dig)
/-- The value by which a cell serves one kind of run. -/
def tagOf : At G → Option Dig | .inl (.inr (.run _ rid _)) => some rid | .inl (.inl (.seeds _ _ th)) => some th | _ => none
theorem head_law : (unif (Fin 64 → Dig)).map (· 0) = unif Dig := by
  ext y
  have := avg_unif_set (X := Fin 64 → Dig) (Y := Dig) (· 0) (fun x y => update x 0 y) (fun _ _ => update_self ..) (fun _ _ => by simp)
    fun x => PMF.pure (x 0) y
  have e (p : PMF Dig) : avg p (fun v => PMF.pure v y) = p y := (PMF.bind_apply ..).symm.trans (by rw [PMF.bind_pure])
  rw [← e, avg_map]
  refine this.trans ?_
  simp only [update_self, e]; exact avg_const ..
theorem tag_none {z : At G} (h : ¬ Special z) : tagOf z = none := by
  rcases z with (c | c) | z
  · cases c <;> first | rfl | exact absurd trivial h
  · cases c <;> first | rfl | exact absurd trivial h
  · rfl
end MoulinMajority.Sealed.OnBytes.Chosen.Flow
