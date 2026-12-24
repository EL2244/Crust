import Graupel.Proof.Top.OutHash
import Graupel.Turns.Crew.Proof.FollowPlan
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: Graupel's game around the wrapper, as one run on the cells -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

abbrev Beneath := Low F Z × List (HashInput E)
/-- Graupel's cells among the cells. -/
def up (c : Cell) : Here c.Ans := call (R := Cells.Ans) (Sum.inl c)
/-- Graupel's game on random functions, with the last step l. -/
def lowGame (l : β → Beneath F Z → Prog Cell Cell.Ans Bool) : Game (Given E) (Graupel.Moves F.toPrimitives (Z.f + 1) Z.N) β :=
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> Graupel.opening F.toPrimitives (Z.f + 1) Z.N C Out.cell)
    (Graupel.hosting F.toPrimitives (Z.f + 1) Z.N Out.cell (listing F.toPrimitives C Out.cell Out.tabled)) l
/-- The wrapper's first state. -/
def copyStart (y : Given E) : Config (scheme F Z) × Side E := (⟨⟨y.1, C.toList.map .corrupt⟩, fun i => ⟨⟨i, Z.f + 1, Z.N, y.1,
    F.hash (.sharing y.1.toPublished (Z.f + 1) Z.N), 0, fun j => ((y.2 j).map (·.secrets.keys i)).getD 0⟩,
    fun _ => .idle, fun _ => none⟩, ()⟩, .start)
def rightFirst : Here (Given E × Right F Z) :=
  (fun y => (y.1, copyStart F Z C y.1, y.2, [])) <$> Graupel.opening F.toPrimitives (Z.f + 1) Z.N C oraCell
def rightLast (last : α → Table → Side E → Below F Z β) (l : β → Beneath F Z → Prog Cell Cell.Ans Bool) (a : α) (t : Right F Z) :
    Here Bool := (last a t.1.1.log.pub t.1.2).serve (lowHost F Z C) t.2 >>= fun y => (l y.1 y.2).via up

def place : Private ⊕ Cell → Cells | .inl z => .inr (.inl z) | .inr c => .inl c
def back : (z : Private ⊕ Cell) → (place z).Ans → Two Private.Ans Cell.Ans z | .inl _, v => v | .inr _, v => v
def route (z : Private ⊕ Cell) : Here (Two Private.Ans Cell.Ans z) := back z <$> call (R := Cells.Ans) (place z)
theorem route_keeps (p : Prog (Private ⊕ Cell) (Two Private.Ans Cell.Ans) Bool) :
    lazy Cells.dist (p.via route) (fun _ => none) = lazy (laws Private.dist Cell.dist) p fun _ => none :=
  Moment.tables.1 _ _ _ _ Cells.Ans _ Cells.dist place back p
    (by rintro (a | a) (b | b) h <;> first | (cases h; rfl) | cases h) fun | .inl _ | .inr _ => PMF.map_id _
theorem second_route {γ : Type} (p : Prog Cell Cell.Ans γ) : (second (V₀ := Private.Ans) p).via route = p.via up :=
  via_twice ..
theorem under_route : (fun y t => (under Private.Ans (Graupel.hosting F.toPrimitives (Z.f + 1) Z.N Out.cell
    (listing F.toPrimitives C Out.cell Out.tabled)) y t).via route) = lowHost F Z C := by
  funext y t
  rcases y with m | z
  · refine (second_route _).trans ((Out.hosting_via ..).trans ?_)
    simp only [Out.listing_via]
    rfl
  · rfl
theorem play_congr {I Q Y σ γ : Type} {R : Q → Type} {V : Y → Type} {f f' : Prog Y V (I × σ)} {h h' : (x : Q) → σ → Prog Y V (R x × σ)}
    {k k' : α → σ → Prog Y V γ} (a : f = f') (b : h = h') (c : k = k') (A) : play f h k A = play f' h' k' A := by rw [a, b, c]
theorem around (last : α → Table → Side E → Below F Z β) (l : β → Beneath F Z → Prog Cell Cell.Ans Bool) (A) :
    (lowGame F Z C l).chance ((wrapping F Z C last).run A) = (lazy Cells.dist
      (play (rightFirst F Z C) (rightHost F Z C) (rightLast F Z C last l) A) (fun _ => none) true).toReal := by
  refine (comp_on ..).trans ((chance_on ..).trans (congrArg (fun p : PMF Bool => (p true).toReal) ((route_keeps _).symm.trans
    (congrArg (lazy Cells.dist · fun _ => none) ((via_play ..).trans ?_)))))
  refine play_congr ?_ (funext fun x => funext fun s => ?_) (funext fun a => funext fun s => ?_) A
  · refine (Hop.via_bind ..).trans ((congrArg (· >>= _) ((second_route _).trans ((Hop.via_map ..).trans
      (congrArg _ (Out.opening_via ..))))).trans ((map_then ..).trans rfl))
  · exact (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) (under_route F Z C))))
  · refine (Hop.via_bind ..).trans (congrArg₂ _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) (under_route F Z C))) ?_)
    funext r
    exact second_route _

/-- The chance in the PRF's game on random functions. -/
theorem random_eq (B : Graupel.Adversary F.toPrimitives (Z.f + 1) Z.N) :
    (prf F.toPrimitives false).chance (fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run B ()) =
      (lowGame F Z C fun f s => Graupel.verdict F.toPrimitives (Z.f + 1) Z.N .answered Out.cell f s.1).chance B := by
  rw [Out.prf_false, Out.routed_stage]
  refine Eq.trans ?_ (chance_on ..).symm
  exact congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) (Out.run_stage _ _ _ _ _
    (fun f s => Graupel.verdict F.toPrimitives (Z.f + 1) Z.N .answered Out.cell f s.1) B).symm
/-- The pair is a collision of the hash. -/
def hit (o : Option (HashInput E × HashInput E)) : Bool := decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)
theorem collision_eq (B) : collision F.toPrimitives ((random F Z C _).run B ()) =
    (lowGame F Z C fun o _ => pure (hit F o)).chance B := by
  rw [collision, odds, fixed_map, Layer.run, fixed_aside, ← lazy_map, lowGame, chance_on]
  refine congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) ?_
  refine Eq.trans ?_ (play_map _ _ (fun o _ => pure o) (hit F) B).symm
  refine congrArg _ ((via_play ..).trans (play_congr ((Hop.via_map ..).trans (congrArg _ (Out.opening_via ..))) ?_ rfl _))
  funext x s
  exact (Out.hosting_via ..).trans (congrArg (Graupel.hosting _ _ _ _ · x s)
    (funext fun p => funext fun y => funext fun l => Out.listing_via ..))
end Graupel.Turns.Crew.Follow
