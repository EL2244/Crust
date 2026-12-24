import Graupel.Keygen.Joins.Proof.Wire.Tidy
import Graupel.Keygen.Links.Proof.Costs
/-! # The calls of the simulator -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve sided)
open Counts (Weighs Rates oracles weighs_tables)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {a b n : ℕ}

/-- The weights a for calls of oracles and b for messages in the ideal game. -/
def ideal (a b : ℕ) (x : Whole.Joins.Call F ⊕ Names) : ℕ := if Whole.Joins.isOracle F x then a else b
theorem weighs_running {β : Type} {p : Steps Λ β} (h : Weighs (oracles a).weight p n) (t) : Weighs (ideal a b) (running C F p t) n := by
  refine costs_serve (fun x t => ?_) h t
  rcases x with z | x
  exacts [⟨le_rfl, fun _ => trivial⟩, (weighs_tables x t).mono (Nat.zero_le _)]
theorem weighs_tags (s : Seat Λ) (x t) : Weighs (ideal a b) (running C F (s.tagsTo N x) t) 0 :=
  weighs_running (((oracles a).rated (T := 0) _ 0).tagsTo x) t
theorem weighs_dress (s : Seat Λ) (ι m t) : Weighs (ideal a b) (dress T N C F s ι m t) 0 := by
  unfold dress; dsimp only; split
  · trivial
  · exact costs_drawn fun _ => costs_map (weighs_tags ..)
  · exact costs_drawn fun _ => costs_map (weighs_tags ..)
  · exact costs_ite (fun _ => costs_drawn fun _ => costs_ite (fun _ => costs_map (weighs_tags ..)) trivial)
      (costs_ite (fun _ => costs_map (weighs_tags ..)) trivial)
theorem weighs_relay (i) (o : Order Λ) (s t) : Weighs (ideal a b) (relay T N C F i o s t) (a * 3 + b) := by
  have send (r) : Weighs (ideal a b) (.ask (.inl (.inr (.inr (i, r)))) .ret : Moves F _) b := ⟨le_rfl, fun _ => trivial⟩
  have rated := (oracles a).rated (Λ := Λ) (T := T) (N := N) (s i).me 0
  unfold relay; dsimp only; split
  · exact costs_ite (fun _ => trivial) (costs_le (m := 0) (send _) (fun _ => costs_elim trivial fun _ => costs_map (weighs_dress ..)) (by omega))
  split
  · trivial
  next _ e =>
  exact costs_le (n := 0) (weighs_running (rated.hear ..) _) (fun _ => costs_ite (fun _ => trivial) (costs_add
    (weighs_running (rated.take e) _) fun _ => costs_add (m := 0) (send _) fun _ => costs_ite (fun _ => costs_map (weighs_tags ..))
      (costs_elim trivial fun _ => costs_map (weighs_dress ..)))) (zero_add _).le
theorem weighs_simulate {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (a b : ℕ) :
    Weighs (ideal a b) (simulate T N C F A ()) (a * qH + 0 * q + (a * 3 + b) * M) := by
  refine costs_drawn fun _ => costs_map (costs_serve (fun x ⟨_, s, t⟩ => ?_) (weighs_counted h ..) _)
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine ⟨?_, fun _ => trivial⟩
    show (if F.isOracle x then a else b) ≤ if F.isOracle x then a else a * 3 + b
    split_ifs; exacts [le_rfl, Nat.le_add_left ..]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (weighs_tables ..)
  · exact costs_ite (fun _ => trivial) (costs_map (weighs_relay ..))
  · exact ⟨Nat.le_add_left .., fun _ => trivial⟩
theorem costs : Costs := fun Λ T N C loads α F A qH q M h => by
  refine ⟨Law.calls_mono ((weighs_simulate h 1 0).calls fun x => ?_) (by simp),
    Law.calls_mono ((weighs_simulate h 0 1).calls fun x => ?_) (by simp)⟩ <;> unfold ideal <;> cases Whole.Joins.isOracle F x <;> simp

end Graupel.Keygen.Links.Joins
