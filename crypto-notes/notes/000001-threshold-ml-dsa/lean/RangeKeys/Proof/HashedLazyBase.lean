import RangeKeys.Proof.HashedSim
import Common.Tools.Same
import Quantum.Proof.BuiltTableOwn
/-! # Tables drawn first or on demand, and steps that do not read the list of a name -/
noncomputable section
namespace RangeKeys.Hashed.Lazy
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function

section Tables
variable {I I' Q Q' Z₁ Z α α' T : Type} {R : Q → Type} {R' : Q' → Type} {V₁ : Z₁ → Type} {V : Z → Type}
/-- Answers the calls of the last family from the table `g`. -/
def plug (g : (z : Z) → V z) : (y : Q ⊕ Z₁ ⊕ Z) → Prog (Q ⊕ Z₁) (Two R V₁) (Two R (Two V₁ V) y)
  | .inl y => call (Sum.inl y) | .inr (.inl z) => call (Sum.inr z) | .inr (.inr z) => pure (g z)
theorem fix_aside (ν : (z : Z₁) → PMF (V₁ z)) (g : (z : Z) → V z) (p : Prog (Q ⊕ Z₁ ⊕ Z) (Two R (Two V₁ V)) α) (U) :
    Quantum.fixSide g (Prod.fst <$> (Quantum.thru Quantum.toInner p).serve (keeps ν) U) =
      Prod.fst <$> (p.via (plug g)).serve (keeps ν) U := by
  induction p generalizing U with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b U)
  | ask y k ih =>
    rcases y with y | z | z
    · exact congrArg (Prog.ask y) (funext fun r => ih r U)
    · change Quantum.fixSide g (Prod.fst <$> (keeps (V := Two R V) ν (.inr z) U).bind fun r =>
        (Quantum.thru Quantum.toInner (k r.1)).serve (keeps ν) r.2) =
        Prod.fst <$> (keeps (V := R) ν (.inr z) U).bind fun r => ((k r.1).via (plug g)).serve (keeps ν) r.2
      cases e : U z with
      | some v => simp only [keeps, e]; exact ih v U
      | none => simp only [keeps, e]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _)
    · exact ih (g z) U
/-- A finite family of uniform private oracles may be drawn whole at the start. -/
theorem whole [Fintype Z] [i : DecidableEq Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ν : (z : Z₁) → PMF (V₁ z))
    (p : Prog (Q ⊕ Z₁ ⊕ Z) (Two R (Two V₁ V)) α) : (aside (Quantum.both ν fun z => unif (V z)) p).Same
      (sample (unif ((z : Z) → V z)) >>= fun g => aside ν (p.via (plug g))) :=
  (Prog.Same.of_alike (Quantum.aside_inner ν _ p)).symm.trans (Prog.Same.trans
    (Prog.Same.symm (Quantum.same_whole (i := i) (aside ν (Quantum.thru Quantum.toInner p))))
    (.of_eq (congrArg (Prog.draw _) (funext fun g => fix_aside ν g p _))))
/-- A draw at the adversary's start is a draw at the start of the layer that runs it. -/
theorem run_draw (L : Layer I R α I' R' α') (l : PMF T) {A : I → Prog Q R α} {A' : T → I → Prog Q R α}
    (h : ∀ i, (A i).Same (sample l >>= fun t => A' t i)) (i : I') : (L.run A i).Same (sample l >>= fun t => L.run (A' t) i) := by
  refine Prog.Same.trans (Prog.Same.map (Prog.Same.serve (Prog.Same.trans (Prog.Same.right _ fun y => ?_)
    (Prog.Same.sample_comm l (L.first i) fun t y => (A' t y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).symm) _ _) _) (.refl _)
  exact ((h y.1).serve L.host y.2).left _
end Tables

section Named
variable {G : Setting} {X : Full.Dealing G} {n most : ℕ} (named named' : _) {str : _} (L : Listing (G := G) ⟨n, most, named, str⟩)
theorem mine_named : mine (Y := ⟨n, most, named, str⟩) (X := X) L = mine (Y := ⟨n, most, named', str⟩) L :=
  funext fun z => by cases z <;> with_unfolding_all rfl
theorem onHold_named (s κ l v p) :
    onHold (Y := ⟨n, most, named, str⟩) (X := X) L s κ l v p = onHold (Y := ⟨n, most, named', str⟩) L s κ l v p := by
  unfold onHold
  cases (s.proc κ l).plan <;> cases (s.proc κ l).req v <;> with_unfolding_all rfl
theorem forward_named (a s κ l u x) :
    forward (Y := ⟨n, most, named, str⟩) (X := X) L a s κ l u x = forward (Y := ⟨n, most, named', str⟩) L a s κ l u x := by
  cases x
  case «open» | answer => simp only [forward]; rw [onHold_named named named']; with_unfolding_all rfl
  case take => simp only [forward, ownCode]; rw [mine_named named named']; with_unfolding_all rfl
  all_goals with_unfolding_all rfl
theorem meet_named (E a) : meet (Y := ⟨n, most, named, str⟩) (X := X) L E a = meet (Y := ⟨n, most, named', str⟩) L E a := by
  funext u y x
  cases x <;> simp only [meet, filledShares, ownCode] <;> rw [mine_named named named'] <;> with_unfolding_all rfl
theorem playTurn_named (E a κ s u) (t : Turn L.on (dealing X L)) :
    playTurn (Y := ⟨n, most, named, str⟩) L E a κ s u t = playTurn (Y := ⟨n, most, named', str⟩) L E a κ s u t := by
  cases t with
  | ask l x => simp only [playTurn]; rw [forward_named named named', meet_named named named']; with_unfolding_all rfl
  | points | scores => simp only [playTurn]; rw [mine_named named named']; with_unfolding_all rfl
  | seeds l =>
    have e : ∀ p p' : Party G → Prop, p = p' → ∃ o, firstWith p = o ∧ firstWith p' = o := fun _ _ e => ⟨_, rfl, e ▸ rfl⟩
    obtain ⟨o, e, e'⟩ := e (fun j => ¬ L.Filled j ∧ (s.1.proc κ j).deal = (s.1.proc κ l).deal)
      (fun j => ¬ Listing.Filled (Y := ⟨n, most, named', str⟩) L j ∧ (s.1.proc κ j).deal = (s.1.proc κ l).deal) (by with_unfolding_all rfl)
    simp only [playTurn]; rw [mine_named named named']
    erw [e, e']
    cases o <;> cases (s.1.proc κ l).deal <;> with_unfolding_all rfl
end Named
/-- A request keeps the invariant of the steps, on any answers from below. -/
theorem playTurn_inv {G : Setting} {Y : Pool G} {X : Full.Dealing G} (L : Listing Y) (E a κ u) {s : Full.State L.on}
    (h : Inv (G := L.on) a s.1) (t : Turn L.on (dealing X L)) :
    Leaves (fun r => Inv (G := L.on) a r.1.2.1) (playTurn L E a κ s u t) := by
  cases t with
  | ask l x =>
    simp only [playTurn]; split
    · exact h
    · rename_i hl
      exact leaves_any _ fun y => RangeKeys.leaves_bind (leaves_via (act_next a s.1 κ l x) _) fun r hr => h.next hl hr
  | points i =>
    simp only [playTurn]; split
    · exact RangeKeys.leaves_map _ fun _ => h
    · exact RangeKeys.leaves_bind (leaves_via (full_step a _ _ h) _) fun r hr => hr.1
  | seeds l =>
    simp only [playTurn]; split
    · split
      · exact leaves_any _ fun _ => leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => h
      · exact h
    · exact h
  | scores i φ =>
    simp only [playTurn]; split
    · exact RangeKeys.leaves_map _ fun _ => h
    · exact RangeKeys.leaves_bind (leaves_via (full_step a _ _ h) _) fun r hr => hr.1
end RangeKeys.Hashed.Lazy
