import Refine.SeedEngineFirm.Proof.Honest.Rows.Books
import Refine.SeedEngineFirm.Proof.Honest.Rows.Track
/-! # Steps on rows that end well, and scenes on the plan of the run -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
variable {α β : Type} {w w' v v' : Making}

/-- The step m gives a from w and leaves w'. -/
def Gets (m : Rowing α) (w : Making) (a : α) (w' : Making) : Prop := m w = some (.ok a, w')
theorem gets_bind {m : Rowing α} {f : α → Rowing β} {b} (e : Gets (m >>= f) w b w') : ∃ a u, Gets m w a u ∧ Gets (f a) u b w' := by
  change (m w >>= fun y => (ExceptT.bindCont f y.1) y.2) = _ at e
  obtain ⟨⟨_ | a, u⟩, q, e⟩ := Option.bind_eq_some_iff.1 e
  · cases e
  · exact ⟨a, u, q, e⟩
theorem gets_pure {a b : α} (e : Gets (pure a) w b w') : b = a ∧ w' = w := by cases e; exact ⟨rfl, rfl⟩
theorem gets_map {m : Rowing α} {f : α → β} {b} (e : Gets (f <$> m) w b w') : ∃ a, Gets m w a w' ∧ b = f a := by
  rw [map_eq_pure_bind] at e
  obtain ⟨a, u, q, e⟩ := gets_bind e
  obtain ⟨rfl, rfl⟩ := gets_pure e
  exact ⟨a, q, rfl⟩
theorem gets_throw {err} {b : α} (e : Gets (throw err) w b w') : False := by cases e
theorem gets_modify {f u} (e : Gets (modify f : Rowing Unit) w u w') : w' = f w := by cases e; rfl
theorem gets_get {u} (e : Gets (get : Rowing Making) w u w') : u = w ∧ w' = w := by cases e; exact ⟨rfl, rfl⟩
theorem gets_set {y u} (e : Gets (set y : Rowing Unit) w u w') : w' = y := by cases e; rfl
theorem gets_except {o : Option α} {err a} (e : Gets (liftM (orElse err o : Except Abort α)) w a w') : o = some a ∧ w' = w := by
  cases o <;> cases e
  exact ⟨rfl, rfl⟩
theorem gets_option {o : Option α} {a} (e : Gets (liftM o : Rowing α) w a w') : o = some a ∧ w' = w := by
  cases o <;> cases e
  exact ⟨rfl, rfl⟩
/-- Two loops side by side keep I, and each step settles the facts Q b that it serves. -/
theorem pair_loop {ι : Type} (l : List α) {f g : α → Rowing Unit} {I : Making → Making → Prop} {Q : ι → Making → Making → Prop} {T : α → ι → Prop}
    (step : ∀ a ∈ l, ∀ w v w' v', I w v → Gets (f a) w () w' → Gets (g a) v () v' → I w' v' ∧ ∀ b, Q b w v ∨ T a b → Q b w' v')
    (h : I w v) (e : Gets (l.forM f) w () w') (e' : Gets (l.forM g) v () v') : I w' v' ∧ ∀ b, Q b w v ∨ (∃ a ∈ l, T a b) → Q b w' v' := by
  induction l generalizing w v with
  | nil =>
    obtain ⟨-, rfl⟩ := gets_pure e
    obtain ⟨-, rfl⟩ := gets_pure e'
    exact ⟨h, fun b c => c.resolve_right (by simp)⟩
  | cons a l ih =>
    obtain ⟨_, u, e1, e2⟩ := gets_bind e
    obtain ⟨_, u', e1', e2'⟩ := gets_bind e'
    obtain ⟨i, q⟩ := step a (by simp) _ _ _ _ h e1 e1'
    obtain ⟨i', q'⟩ := ih (fun b hb => step b (by simp [hb])) i e2 e2'
    refine ⟨i', fun b c => q' b ?_⟩
    rcases c with c | ⟨z, hz, c⟩
    · exact .inl (q b (.inl c))
    · exact (List.mem_cons.1 hz).elim (fun e => .inl (q b (.inr (e ▸ c)))) fun m => .inr ⟨z, m, c⟩

/-! ## Scenes -/
variable {P : Plan} {b : Bool} {x : Mem} {j : ℕ} {views msg word check}
theorem claim_bent {R T : Type} [CommRing R] (C : Field R T) (t : Test) : claim C (bent P b) t = claim C P t := by
  have p (D : Checks R) : partsIn D (bent P b) = partsIn D P := by funext x s l; simp only [partsIn, Mirror.bent_slot]
  have s : smallAt C (bent P b) t = smallAt C P t := by funext x st s l; simp only [smallAt, smallIn, p]
  funext x w st s' now
  simp only [claim, s]
  cases b <;> rfl
theorem after_bent {R T : Type} [CommRing R] (C : Field R T) (t : Test) (c st) : Slots.after C (bent P b) t x views c st = Slots.after C P t x views c st := by
  funext l
  induction l with
  | zero => simp only [Slots.after, Slots.first, claim_bent]; cases b <;> rfl
  | succ l ih => simp only [Slots.after, ih]; cases b <;> rfl
theorem all_bent (lines last y) : Scene.all ⟨bent P b, x, j, views, msg, word, check⟩ lines last y = Scene.all ⟨P, x, j, views, msg, word, check⟩ lines last y := by
  have lin (l) : Scene.linear ⟨bent P b, x, j, views, msg, word, check⟩ l = Scene.linear ⟨P, x, j, views, msg, word, check⟩ l := by
    have e (w) : (node (Scene.flat ⟨bent P b, x, j, views, msg, word, check⟩) w).slot = (node (Scene.flat ⟨P, x, j, views, msg, word, check⟩) w).slot :=
      Mirror.bent_slot w
    simp only [Scene.linear, termOf, e]
    cases b <;> rfl
  have bits : Scene.bitRows ⟨bent P b, x, j, views, msg, word, check⟩ = Scene.bitRows ⟨P, x, j, views, msg, word, check⟩ := by
    funext l lin r
    simp only [Scene.bitRows, Mirror.bent_count]
    cases b <;> rfl
  have star : Scene.star ⟨bent P b, x, j, views, msg, word, check⟩ = Scene.star ⟨P, x, j, views, msg, word, check⟩ := by
    funext l lin
    simp only [Scene.star, Mirror.bent_count]
    cases b <;> rfl
  have vec : Scene.vector ⟨bent P b, x, j, views, msg, word, check⟩ = Scene.vector ⟨P, x, j, views, msg, word, check⟩ := by
    funext r i
    simp only [Scene.vector, lin, bits, star]
    cases b <;> rfl
  have told {R T : Type} [CommRing R] (C : Field R T) :
      Scene.toldIn ⟨bent P b, x, j, views, msg, word, check⟩ C = Scene.toldIn ⟨P, x, j, views, msg, word, check⟩ C := by
    funext t n rest o y
    simp only [Scene.toldIn, after_bent]
    cases b <;> rfl
  have told' : Scene.told ⟨bent P b, x, j, views, msg, word, check⟩ = Scene.told ⟨P, x, j, views, msg, word, check⟩ := by
    funext n o i
    simp only [Scene.told, told]
    cases b <;> rfl
  simp only [Scene.all, vec, told']
  cases b <;> rfl
theorem wanted_bent (x' msg' word' lines last) : Scene.wanted ⟨bent P b, x, j, views, msg, word, check⟩ lines last =
    Scene.wanted ⟨P, x', j, views, msg', word', check⟩ lines last := by cases b <;> rfl
theorem ready_bent (h : Scene.Ready ⟨bent P b, x, j, views, msg, word, check⟩) : Scene.Ready ⟨P, x, j, views, msg, word, check⟩ := by cases b <;> exact h
theorem commit_bent : Scene.commit ⟨bent P b, x, j, views, msg, word, check⟩ = Scene.commit ⟨P, x, j, views, msg, word, check⟩ := by cases b <;> rfl
theorem asks_bent : asks (bent P b) = asks P := by cases b <;> rfl

end Refine.SeedEngineFirm.Honest.Rows
