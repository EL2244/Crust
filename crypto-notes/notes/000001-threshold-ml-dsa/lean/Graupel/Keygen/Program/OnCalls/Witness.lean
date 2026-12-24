import Graupel.Keygen.Program.OnCalls.Main
import Graupel.Keygen.Program.Witness.Fixed
import MoulinUnaided.Bytes.Played
import MoulinUnaided.Bytes.Tested.Witness
/-! # The relay passes behind the test of forms, and four moves out of form put the term on whole replies at 1 -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.OnCalls.Witness
open Classical Finset Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Bytes
open Graupel.Keygen.Program.Witness (relay noted)
open Moulin.Engine (Setup Face Piece)

/-- **The relay of RelayedFixed is in form and passes behind the test** with a positive chance, under a format that skips the count of a batch and, in a
reply, the nonces, the announced sums and the handle. This format skips less than the specified digest. -/
def Passes : Prop := ∀ T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ), Sized T N C → N ≤ n →
  let A := relay Φ n ⟨.batch univ 0 0 4⟩
  (∀ x, (moves (Bytes.listing _).writing).beside.InForm (A x)) ∧
    0 < Fixed.wholeChance Φ (rules T N C R n) ⟨0, 0⟩ ((rest noted T N C R).after layout) (behindParts (Bytes.listing _).writing A)
/-- **Control.** With two honest parties, four moves on two tasks that differ in the count of a batch alone put the term in Fixed.wholeCost at 1, for each
hash that skips this count and, in a reply, the nonces, the announced sums and the handle, and for each later protocol. -/
def Needed : Prop := ∀ (α : Type) (H : Whole.Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (h : Hashed _ → Piece) i j a,
  Γ.hash = h ∘ (skipping _).write → Sized T N C → 2 ≤ n → i ∉ (setup T N C R).C → j ∉ (setup T N C R).C → i ≠ j →
  let K := (rest H T N C R).after layout
  onWhole K (Fixed.openParts (rules T N C R n) ⟨0, 0⟩ K (drawingParts Φ fun x =>
    (twice (Γ := Γ) j univ 0 0 () a x).via fun y => .ask (.inl y) .ret)) = 1

section
open Played (move turn session round)
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type} {P home no} {ns : Moulin.Engine.Party G → ℕ ⊕ ℕ}
def Plain (t : Moulin.Engine.Task G) (ns : Moulin.Engine.Party G → ℕ ⊕ ℕ) : Move F Γ ⊕ Small Γ → Prop
  | .inl (.start _ t') => t' = t | .inl (.begin _ ns') => ns' = ns | .inl (.reply _ r ..) => r.nonces = ns ∧ r.body.y = 0 | _ => True
theorem hears_of {A : Played.Player F Γ α} {S} (h : Safe (Plain ⟨.batch P home no 4⟩ ns) A S) {τ : Told G}
    (a : ∀ t ∈ τ.tasks, t = ⟨.batch P home no 4⟩) (b : ∀ c, ∀ x ∈ τ.nonces c, x = ns) : (moves (skipping G)).beside.Hears A τ fun _ _ => True := by
  induction A generalizing τ with
  | ret => trivial
  | draw d k ih => exact fun y => ih y (h y) a b
  | ask x k ih =>
    have task {c t} (m : t ∈ τ.tasks[c]?) := a t (List.mem_of_getElem? m)
    rcases x with x | x
    swap; · exact ⟨trivial, fun y => ih y (h.2 y) a b⟩
    cases x with
    | start j t =>
      obtain rfl : t = _ := h.1
      refine ⟨⟨empty_subset _, nofun, rfl⟩, fun y => ih y (h.2 y) ?_ (by cases y <;> exact b)⟩
      cases y
      exacts [a, fun t m => (List.mem_append.1 m).elim (a t) List.mem_singleton.1]
    | begin c ns' =>
      refine ⟨fun t m => by rw [task m]; rfl, fun y => ih y (h.2 y) (by cases y <;> exact a) ?_⟩
      cases y
      · exact b
      · intro c' x m
        by_cases q : c' = c
        · subst q; exact (by simpa [Ear.beside, moves, Told.after] using m : ns' = x).symm.trans h.1
        · exact b c' x (by simpa [Ear.beside, moves, Told.after, q] using m)
    | reply c r =>
      refine ⟨fun t m x n => ⟨?_, h.1.2, rfl⟩, fun y => ih y (h.2 y) (by cases y <;> exact a) (by cases y <;> exact b)⟩
      show (if _ then _ else _) = x
      split_ifs
      exacts [rfl, h.1.1.trans (b c x n).symm]
    | _ => exact ⟨trivial, fun y => ih y (h.2 y) a b⟩
variable {Q : Move F Γ ⊕ Small Γ → Prop}
theorem safe_turn (l) (d : β) {f} (h : ∀ c j, Safe Q (f c j) fun _ => True) : Safe Q (turn l d f) fun _ => True := safe_map.2 (Safe.mapM _ fun _ _ => h _ _)
theorem next {p : Played.Player F Γ α} {f : α → Played.Player F Γ β} (h : Safe Q p fun _ => True) (g : ∀ a, Safe Q (f a) fun _ => True) :
    Safe Q (p >>= f) fun _ => True := safe_bind.2 (h.mono fun a _ => g a)
theorem safe_session (Φ : Wider Γ) (o s ρ n v) : let t : Moulin.Engine.Task G := ⟨.batch P home no 4⟩
    Safe (Plain t (Played.nonces t o)) (session (F := F) Φ t o s ρ n v) fun _ => True := by
  intro t
  have go (x : Move F Γ) (h : Plain t (Played.nonces t o) (.inl x)) : Safe (Plain t (Played.nonces t o)) (move x) fun _ => True := ⟨h, fun _ => trivial⟩
  refine next (safe_turn _ _ fun _ _ => go _ rfl) fun _ => next (safe_turn _ _ fun _ _ => go _ rfl) fun y => next (safe_turn _ _ fun _ j =>
    next (fun _ => trivial) fun _ => next (safe_map.2 (Safe.mapM _ fun e _ => ?_)) fun _ => trivial) fun own => next ?_ fun z => next ?_ fun _ => trivial
  · split_ifs
    exacts [safe_map.2 (go _ trivial), trivial]
  · generalize List.range n = l
    generalize (Played.Stage.mk .. : Played.Stage Γ) = z
    induction l generalizing z with
    | nil => trivial
    | cons k l ih =>
      rw [List.foldlM_cons]
      refine next (next (safe_turn _ _ fun _ _ => go _ ⟨rfl, rfl⟩) fun _ => next (safe_turn _ _ fun _ j => ?_) fun _ => trivial) ih
      split
      · refine next ?_ fun _ _ => trivial
        cases Moulin.Engine.Sent.echo _
        exacts [trivial, next (Safe.mapM _ fun _ _ => safe_map.2 (go _ trivial)) fun _ => go _ trivial]
      · trivial
  · cases List.head? _
    exacts [trivial, go _ trivial]
end

theorem passes : Passes := fun T N C R n Γ Φ z hn => by
  have form (x) : (moves (Bytes.listing _).writing).beside.InForm (relay Φ n ⟨.batch univ 0 0 4⟩ x) := by
    rw [(Tested.listed _ _ Γ).1]
    exact hears_map.2 (hears_of (safe_session Φ 0 _ _ _ _) nofun nofun)
  exact ⟨form, (Program.Witness.relayedFixed T N C R n Γ Φ z hn).1.trans_eq
    (congrArg _ (funext fun x => (((Tested.tests _ _ Γ _ _ _).2 _ x).2.1 (form x)).symm))⟩
theorem needed : Needed := fun α H T N C R n Γ Φ h i j a bytes z two hi hj ne => by
  intro K
  have ok : (⟨.batch univ 0 0 4⟩ : Moulin.Engine.Task (setup T N C R)).Ok := ⟨nofun, Program.Witness.on_zero.ge, by simpa using z.2.1, by decide⟩
  have one := MoulinUnaided.EngineWire.Bytes.needed _ _ Γ α h (rules T N C R n) ⟨0, 0⟩ (fun s => Fixed.desk ⟨0, 0⟩ s.W) K i j univ 0 0 () a bytes ok
    (by simpa using hi) (by simpa using hj) ne (by simpa using z.2.2.1.trans (by decide)) two fun _ => by simp [Fixed.desk]
  refine Eq.trans ?_ one
  exact (((((Fixed.open_same _ _ K _).trans (.of_eq rfl)).serve _ _).left _).left _).pr _
end Graupel.Keygen.Program.OnCalls.Witness
