import Refine.SeedEngineFirm.Proof.Sheet.Run.Tests
/-! # Rows give a result -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Book)
variable {α β : Type}

/-- The step gives a result from each state. -/
def Total (m : Rowing α) : Prop := ∀ w, (m w).isSome
namespace Total
theorem bind {m : Rowing α} {f : α → Rowing β} (h : Total m) (hf : ∀ a, Total (f a)) : Total (m >>= f) := fun w => by
  obtain ⟨⟨a | a, w'⟩, e⟩ := Option.isSome_iff_exists.1 (h w)
  · show (m w >>= _).isSome; rw [e]; rfl
  · show (m w >>= _).isSome; rw [e]; exact hf a w'
theorem pure (a : α) : Total (pure a : Rowing α) := fun _ => rfl
theorem throw (e : Abort) : Total (throw e : Rowing α) := fun _ => rfl
theorem modify (f : Making → Making) : Total (modify f : Rowing Unit) := fun _ => rfl
theorem set (w : Making) : Total (set w : Rowing Unit) := fun _ => rfl
theorem get : Total (get : Rowing Making) := fun _ => rfl
theorem except (x : Except Abort α) : Total (liftM x : Rowing α) := fun _ => by cases x <;> rfl
theorem option {x : Option α} (h : x.isSome) : Total (liftM x : Rowing α) := fun _ => by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; rfl
theorem map {m : Rowing α} (f : α → β) (h : Total m) : Total (f <$> m) := by rw [map_eq_pure_bind]; exact bind h fun _ => pure _
theorem forM {l : List α} {f : α → Rowing Unit} (h : ∀ a, Total (f a)) : Total (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact bind (h a) fun _ => ih
theorem mapM {l : List α} {f : α → Rowing β} (h : ∀ a, Total (f a)) : Total (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => pure _
theorem ite {c : Prop} [Decidable c] {a b : Rowing α} (h : Total a) (h' : Total b) : Total (if c then a else b) := by split <;> assumption
end Total

variable (c : Scene)
theorem bytesIn_total (r a b : ℕ) : Total (c.bytesIn r a b) := .ite (.pure _) (.throw _)
theorem inputs_total (d : Dot) : Total (c.inputs d) := fun _ => rfl
theorem vector_total (r i : ℕ) : Total (c.vector r i) := by
  refine .bind ?_ fun v => ?_
  · unfold Scene.other
    dsimp only
    split
    exacts [.pure _, .bind (bytesIn_total _ _ _ _) fun _ => .map _ (.except _)]
  dsimp only
  split
  case h_3 =>
    refine .bind (.mapM fun a => .ite (.bind (inputs_total _ _) fun _ => .pure _) (.bind ?_ fun _ => .bind (.modify _) fun _ => .pure _)) fun _ => .modify _
    cases (step c.P a.1.1).inner
    exacts [.pure _, .bind (inputs_total _ _) fun _ => .pure _]
  case h_5 => exact .ite (.modify _) (.throw _)
  all_goals exact .modify _
theorem ends_total (r : ℕ) : Total (c.ends r) := by
  refine .ite ?_ (.pure _)
  dsimp only
  split
  exacts [.bind (.pure _) fun _ => .modify _, .bind (bytesIn_total _ _ _ _) fun _ => .bind (.map _ (.except _)) fun _ => .modify _]
theorem toldIn_some {R T : Type} [CommRing R] {C : Field R T} (h : ∀ label x n i, (C.draw (oracle label x) n i).isSome) (t n rest o y) :
    (c.toldIn C t n rest o y).isSome := by
  have after (l) : (Slots.after C c.P t c.x c.views n true l).isSome := by
    induction l with
    | zero => simpa [Slots.after, Slots.first, Slots.weights, Slots.coins, coinsOf] using h ..
    | succ l ih =>
      obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 ih
      simpa [Slots.after, e, Slots.fold, Slots.coins, coinsOf] using h ..
  have all (l : List ℕ) : (l.mapM (Slots.after C c.P t c.x c.views n true)).isSome := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (after a)
      obtain ⟨_, e'⟩ := Option.isSome_iff_exists.1 ih
      simp [e, e']
  simp only [Scene.toldIn, Option.bind_eq_bind]
  generalize List.range (_ + 1) = l
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 (all l)
  rw [e, Option.bind_some]
  split <;> rfl
theorem told_total (h : Coined) (n v i) : Total (c.told n v i) := by
  refine .bind .get fun w => ?_
  have rest : Total (do
      let y ← (liftM (inBook c c.tests[i]! n ((nats c.tests[i]!.levels.val ++ c.tests[i]!.lasts.val.map (·.place.val)).map w.rest ++ [w.ends[i]!])
        (v.drop ((c.tests.take i).map (·.lasts.val.length)).sum) w.book) : Rowing (Bool × Book))
      set { w with book := y.2 }
      if y.1 = false then throw Abort.Test else Pure.pure ()) := by
    refine .bind (.option ?_) fun _ => .bind (.set _) fun _ => .ite (.throw _) (.pure _)
    unfold inBook
    split <;> rw [Option.isSome_map] <;> refine toldIn_some c (fun label x n i => ?_) ..
    exacts [rfl, (h label x n i).1, (h label x n i).2.1, rfl]
  exact .ite (.bind (.throw _) fun _ => rest) rest
theorem rowsTotal : RowsTotal := by
  intro h aes u p lines check ready
  unfold Reading.rows
  dsimp only
  split
  · split
    · rfl
    · rw [Option.isSome_map]
      exact Total.bind (.forM fun r => .bind (.forM (vector_total _ r)) fun _ => ends_total _ r)
        (fun _ => .forM fun n => .bind (.except _) fun _ => .forM (told_total _ h n _)) _
  · rfl

end Refine.SeedEngineFirm.Proof.Sheet.Run
