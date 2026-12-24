import Graupel.Keygen.Quantum.Joins.Proof.Plan
import Graupel.Keygen.Quantum.Joins.Proof.Many.Named
import Graupel.Keygen.Quantum.Proof.Late.HopCounts
/-! # The run with its log, for a program with a second line to the oracles of signing

Calls on the second line are classical, and they are not counted. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Second
open Classical Function Common Whole _root_.Graupel.Keygen.Joins
open Links (Tools Steps Seat)
open Links.Counts (Weighs Rates weighs_oracles)
open Graupel.Proof.Whole (costs_le costs_map costs_then costs_ite costs_via sided)
open Links.Joins (upper closing weighs_free)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α β : Type} {F : After Λ.Hist α}

variable (Λ F) in
abbrev Line := (Links.Joins.Call Λ F ⊕ Names) ⊕ Oracle
variable (Λ F) in
abbrev Line.Ans : Line Λ F → Type := Two (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) Oracle.Ans
/-- The calls of oracles, streams and G on the first line. -/
def direct : Links.Joins.Call Λ F ⊕ Names → Bool | .inl (.inr (.inl _)) | .inl (.inr (.inr (.inl _))) => true | _ => false
/-- Both lines as one. -/
def joined : (x : Line Λ F) → Prog (Links.Joins.Call Λ F ⊕ Names) (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) (Line.Ans Λ F x)
  | .inl x => .ask x .ret | .inr z => .ask (.inl (.inr (.inl (.inl z)))) .ret
theorem calls_joined {c : Links.Joins.Call Λ F ⊕ Names → Bool} {p : Prog (Line Λ F) (Line.Ans Λ F) β} {n} (h : Law.Calls c (p.via joined) n) :
    Law.Calls (onBelow c) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨Nat.zero_le _, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le ..)⟩
def swap : (y : (Oracle ⊕ Stream) ⊕ Links.Prim Λ) → Prog (Links.Prim Λ ⊕ Oracle ⊕ Stream) (Two (Links.Prim.Ans Λ) (Two Oracle.Ans Stream.Ans))
    (Two (Two Oracle.Ans Stream.Ans) (Links.Prim.Ans Λ) y)
  | .inl z => .ask (.inr z) .ret | .inr x => .ask (.inl x) .ret
theorem quiet_eq (Z : Steps Λ β) : quiet Z = aside dist (Z.via swap) := by
  refine congrArg (fun g => aside dist (Z.via g)) (funext fun y => ?_)
  cases y <;> rfl
variable (T N C loads F) in
@[reducible] def recorder : Layer Unit (Line.Ans Λ F) α Unit (Links.Prim.Ans Λ) (Prop × Late.Log) where
  σ := (Bool × Links.Joins.Floor Λ F) × Late.Log
  Z := Oracle ⊕ Stream
  V := Two Oracle.Ans Stream.Ans
  ν := dist
  first _ := pure ((), (false, Seat.blank, fun _ => none, F.init), [])
  host x s := ((joined x).serve (logging T N C loads F) s).via swap
  last a s := ((·, s.2) <$> closing Λ F a s.1.2).via swap
theorem run_recorder (B : Unit → Prog (Line Λ F) (Line.Ans Λ F) α) :
    (recorder T N C loads F).run B () = quiet (logged (T := T) (N := N) (C := C) (loads := loads) fun _ => (B ()).via joined) := by
  rw [quiet_eq, logged, Layer.run, via_bind]
  erw [serve_via, via_serve]
  rfl
theorem weighs_logging (x : Links.Joins.Call Λ F ⊕ Names) (hx : ¬ direct x) (u) :
    Weighs (Rates.weight ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩) (logging T N C loads F x u) (256 * (orders x).toNat) := by
  obtain ⟨⟨b, s, f, g⟩, l⟩ := u
  have step (i o) : Weighs (Rates.weight ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩)
      (upper Λ T N C loads F (.inl (.inr (.inr (.inr (i, o))))) (b, s, f, g)) 128 :=
    costs_map (costs_ite (fun _ => trivial) (costs_map ((Rates.rated ..).step (k := 0) (by simp [Rates.Fits]) o)))
  rcases x with (x | z | x | ⟨i, _ | _⟩) | σ
  · exact costs_map (costs_map (costs_map (weighs_oracles (fun _ => le_rfl) (weighs_free _))))
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact costs_then (step ..) (show 128 ≤ 256 * 1 by decide)
  · exact costs_le (Late.weighs_watch (a := 1) (fun _ => le_rfl) ..) (fun _ => costs_map (step ..)) (show 128 * 1 + 128 ≤ 256 * 1 by decide)
  · exact costs_map (costs_ite (fun _ => trivial) fun _ _ => trivial)
theorem calls_swap {p : Steps Λ β} {n} (h : Weighs (Rates.weight ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩) p n) : Law.Calls (onBelow onG) (p.via swap) n := by
  refine (costs_via (w' := fun y => (onBelow onG y).toNat) (fun y => ?_) h).calls fun _ => le_rfl
  rcases y with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem acts_recorder {B : Unit → Prog (Line Λ F) (Line.Ans Λ F) α} {q d h M : ℕ} (u : Acts (onBelow direct) q d h B)
    (s : Law.Calls orders ((B ()).via joined) M) :
    Acts onG q d (h + 256 * M) fun _ : Unit => quiet (logged (T := T) (N := N) (C := C) (loads := loads) fun _ => (B ()).via joined) := by
  have ne : ∀ x, Nonempty (Line.Ans Λ F x) := fun | .inl x => some_wire x | .inr z => some_call (.inl z)
  have a := u.run (o' := onG) (recorder T N C loads F) (k := 1) (w₁ := 0) (w := 256) (w₃ := 0) (B := fun _ => True) (c := onBelow orders)
    ?_ (fun _ => calls_joined s) (fun _ => trivial) (fun x t hx _ => Law.calls_iff.1 ?_) fun a t _ => calls_swap (costs_map (costs_map
      (weighs_oracles (fun _ => le_rfl) (weighs_free _))))
  · exact a.same fun _ => Prog.Same.of_eq (run_recorder B).symm
  · rintro (((x | z | x | _) | _) | _) ⟨⟨b, s, f, g⟩, l⟩ hx <;> try cases hx
    · exact ⟨.ask (.inr z) .ret, ⟨one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inl (.G x)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · refine calls_swap ?_
    rcases x with x | z
    · exact costs_le (m := 0) (weighs_logging x hx t) (fun _ => trivial) le_rfl
    · obtain ⟨⟨b, s, f, g⟩, l⟩ := t
      exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Joins.Second
