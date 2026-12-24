import Refine.SeedEngineFirm.Proof.Account.Fold
/-! # The specifications of accounts give a result -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend)
open Refine.Mldsa (Gives)
variable {α β : Type}

/-- A step gives a result, from each place of its stream on if it reads one. -/
def Gets (x : Tried α) : Prop := x.run.isSome
def Reads (x : StateT ℕ Tried α) : Prop := ∀ k, Gets (x.run k)
theorem Gets.bind {x : Tried α} {f : α → Tried β} (h : Gets x) (hf : ∀ a, Gets (f a)) : Gets (x >>= f) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h
  rw [Gets, ExceptT.run_bind, e]
  cases y
  exacts [rfl, hf _]
theorem gets_pure (a : α) : Gets (pure a) := rfl
theorem reads_pure (a : α) : Reads (pure a) := fun _ => rfl
theorem Gets.map {x : Tried α} (f : α → β) (h : Gets x) : Gets (f <$> x) := by rw [map_eq_pure_bind]; exact h.bind fun _ => rfl
theorem gets_fold {f : α → β → Tried α} (h : ∀ a b, Gets (f a b)) (l : List β) (a : α) : Gets (l.foldlM f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact (h a b).bind ih
theorem gets_if {c : Prop} [Decidable c] {x y : Tried α} (h : Gets x) (h' : Gets y) : Gets (if c then x else y) := by split <;> assumption
theorem Reads.bind {x : StateT ℕ Tried α} {f : α → StateT ℕ Tried β} (h : Reads x) (hf : ∀ a, Reads (f a)) : Reads (x >>= f) :=
  fun k => (h k).bind fun a => hf a.1 a.2
theorem reads_lifted {o : ℕ → Option α} {f : α → StateT ℕ Tried β} (h : ∀ k, (o k).isSome) (hf : ∀ a, Reads (f a)) :
    Reads (do let z ← (o (← get) : Option _); f z) := fun k => by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h k)
  rw [Gets, lifted, e]
  exact hf y k
/-- Each draw from the stream t gives its values. -/
def Draws (t : Tape) {R : Type} (C : Checks R) : Prop := ∀ n i, (C.draw t n i).isSome
def DrawsAll (t : Tape) : Prop := Draws t checkK ∧ Draws t checkF ∧ Draws t checkP ∧ Draws t (overTwo 17).toChecks ∧ Draws t (overTwo 22).toChecks ∧
  Draws t checkLarge
theorem coined (h : Coined) (g : Bytes) : DrawsAll (coinsAfter g) :=
  ⟨fun _ _ => rfl, fun n i => (h _ g n i).1, fun n i => (h _ g n i).2.1, fun _ _ => rfl, fun _ _ => rfl, fun n i => (h _ g n i).2.2⟩
theorem gets_turns {t} (h : DrawsAll t) {β γ : Type → Type} {f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → StateT ℕ Tried (γ R)}
    (hf : ∀ {R : Type} [CommRing R] (C : Checks R), Draws t C → ∀ i y, Reads (f C i y)) (x) : Gets ((inTurn f x).run' 0) :=
  Gets.map _ (((hf _ h.1 _ _).bind fun _ => (hf _ h.2.1 _ _).bind fun _ => (hf _ h.2.2.1 _ _).bind fun _ => (hf _ h.2.2.2.1 _ _).bind fun _ =>
    (hf _ h.2.2.2.2.1 _ _).bind fun _ => (hf _ h.2.2.2.2.2 _ _).bind fun _ => reads_pure _) 0)
theorem some_bind {x : Option α} {f : α → Option β} (h : x.isSome) (hf : ∀ a, (f a).isSome) : (x >>= f).isSome := by
  cases x
  · cases h
  · exact hf _
theorem more_some {R β : Type} {C : Checks R} {t} (h : Draws t C) (n step) (l : List β) (c) : (Book.more C t n step l c).isSome := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => exact some_bind (Option.isSome_map.trans (h _ _)) ih
variable (h : Coined)
include h
theorem gets_weighed (y g x) : Gets (weighed y g x) := by
  obtain ⟨a, b, c, d, e, f⟩ := coined h g
  have one {R : Type} [CommRing R] {C : Checks R} (h : Draws (coinsAfter g) C) (r i) : (Book.drawn C r (coinsAfter g) i).isSome :=
    Option.isSome_map.trans (h _ _)
  exact Option.isSome_map.trans (Option.isSome_map.trans (some_bind (one a _ _) fun _ => some_bind (one b _ _) fun _ => some_bind (some_bind (one c _ _)
    (more_some c _ _ _)) fun _ => some_bind (one d _ _) fun _ => some_bind (more_some d _ _ _ _) fun _ => some_bind (one e _ _) fun _ =>
      some_bind (one f _ _) fun _ => rfl))
theorem gets_folded (s l kept g c) : Gets (folded s l kept g c) := gets_turns (coined h g) (fun C hC i p => by
  split
  · exact reads_lifted (hC 1) fun z => Reads.bind (fun _ => rfl) fun _ => by split <;> exact fun _ => rfl
  · exact fun _ => rfl) c
theorem gets_deltas (s x shadow g f c) : Gets (deltas s x shadow g f c) := Gets.map _ (gets_turns (coined h g) (fun C hC i p => by
  split
  · refine reads_lifted (fun k => ?_) fun z => Reads.bind (fun _ => rfl) fun _ _ => rfl
    unfold Prove.delta
    split
    exacts [rfl, Option.isSome_map.trans (hC _ _)]
  · exact fun _ => rfl) c)
theorem gets_tail (kid case p s m) : Gets (tailOf kid case p s m) := Gets.bind rfl fun _ => (gets_weighed h ..).bind fun _ =>
  (gets_fold (fun _ _ => gets_folded h ..) _ _).bind fun _ => (gets_deltas h ..).bind fun _ => rfl
omit h in
theorem total : Total := fun h aes b k kid case x own shadow => by
  refine ⟨Gets.bind rfl fun _ => gets_if rfl ((gets_weighed h ..).bind fun _ => (gets_fold (fun _ _ => (gets_folded h ..).bind fun _ => gets_pure _) _ _).bind
    fun _ => (gets_tail h ..).bind fun _ => rfl), ?_, Gets.bind rfl fun _ => gets_if rfl (Gets.bind rfl fun _ => gets_if rfl (Gets.bind rfl fun _ =>
      (gets_weighed h ..).bind fun _ => (gets_fold (fun _ _ => gets_folded h ..) _ _).bind fun _ => gets_deltas h ..))⟩
  unfold summarized
  cases Option.filter _ (shapeOf shadow.book)
  · rfl
  · simp only [Option.elim]
    split
    exacts [Option.isSome_map.trans (gets_tail h ..), rfl]

end Refine.SeedEngineFirm.Proof.Account
