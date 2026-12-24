import ExactSeeds.SlotSpecified.Proof.CountHand
/-! # The calls under keys that the parties of key generation hand on -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open Joined.Proof (few_map few_serve)
open Joined.Proof.KeyCounts (calls_host)

namespace Round
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {C : Finset G.H}

/-- A class of calls under keys, among the calls of the forger and among the calls below the parties. -/
def onAct (u : (A : Mat) → Under Z A → Bool) : Act Z P B → Bool
  | .under _ x => u _ x
  | _ => false
def onBelow (u : (A : Mat) → Under Z A → Bool) : Below Z P B → Bool
  | .inl _ => false
  | .inr y => u _ y.2.2
theorem quiet_idle {Q τ : Type} {R : Q → Type} (o : Q → Bool) (kid : S.Kid) (key x) (w : τ) (n) :
    (idle (Q := Q) (R := R) kid key x w).Calls o n := by
  rcases x with (z | z) | x
  exacts [(Prog.Calls.sample _ _).map, (Prog.Calls.sample _ _).map, trivial]
theorem calls_atop (u : (A : Mat) → Under Z A → Bool) (c : Act Z P B) (s) :
    (atop RB C c s).Calls (onBelow u) (1 * (onAct u c).toNat) := by
  have keys {engine : (c : S.E.Call) → Prog (Below Z P B) (Below.Ans RB) (Call.Ans S.E c)} (he : ∀ c, (engine c).Calls (onBelow u) 0)
      (x) {n} : (host engine C idle x s).Calls (onBelow u) n :=
    (calls_host (u := fun _ => false) (.none _) he (fun _ _ _ _ => quiet_idle ..) x s).mono (Nat.zero_le _)
  have up (c : Above Z P B) : (call (R := Below.Ans RB) (.inl c)).Calls (onBelow u) 0 := Prog.Calls.call_zero rfl _
  cases c with
  | setup | admit | hash => exact (up _).map
  | draw i z =>
    simp only [atop, parties]
    refine keys (fun c => ?_) _
    cases c <;> exact up _
  | start | join | round | verdict =>
    simp only [atop, parties]
    exact keys (fun c => up _) _
  | clock i n v =>
    refine Prog.Calls.map ?_
    cases (s.1.runs i)[n]?
    exacts [trivial, Prog.Calls.call_zero rfl _]
  | under kid x => exact .ite ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map.map trivial

/-- Equality of inputs, as the counts decide it. -/
local instance (priority := 2000) sameInput : DecidableEq ((kid : S.Kid) × kid.J.E.Name) := fun a b => propDecidable (a = b)
/-- The key and input of a start, among the calls below the parties. -/
def takenBelow : (c : Below Z P B) → c.Ans RB → Option ((kid : S.Kid) × kid.J.E.Name)
  | .inl _, _ => none
  | .inr y, a => (⟨y.1, ·⟩) <$> Hand.taken y.2.2 a
theorem taken_under (kid : S.Kid) (x : Under Z (mat kid)) (a : x.Ans) :
    Act.takenUnder (P := P) (RB := RB) (.under kid x) (some a) = (⟨kid, ·⟩) <$> Hand.taken x a := by
  cases x
  case ask x => cases x <;> cases a <;> rfl
  all_goals rfl
theorem few_atop {α : Type} {m : ℕ} (x : Act Z P B) (s) (T) (l : x.Ans RB × S.Memory × Unit → Prog (Below Z P B) (Below.Ans RB) α)
    (hl : ∀ r, Few takenBelow m (l r) (T ∪ (Act.takenUnder x r.1).toFinset)) : Few takenBelow m (atop RB C x s >>= l) T := by
  have less (r) : Few takenBelow m (l r) T := (hl r).mono subset_union_left le_rfl
  by_cases e : ∃ kid y, x = .under kid y
  · obtain ⟨kid, y, rfl⟩ := e
    simp only [atop, parties]
    split
    · intro a
      have := hl (some a, s.1, ())
      rw [taken_under] at this
      exact this
    · exact less _
  · refine Few.bind (o := onBelow fun _ _ => true) (fun c r h => ?_) ((calls_atop _ x s).mono ?_) less
    · rcases c with c | y
      exacts [absurd h (by simp [takenBelow]), rfl]
    · cases x <;> first | rfl | exact absurd ⟨_, _, rfl⟩ e

/-! ## The classes that the counts name -/

variable {A : Attacker Z P RB} {m : SeedEngine.Setting.Counts} {n : Counts} {c : ℕ}
theorem of_asks {o : {A : Mat} → (S.J A).Ask → Bool} {l : ℕ} (h : A.Calls (Act.asks o) l) :
    A.Calls (onAct fun _ => Hand.asks o) l := h.of_le fun c e => by
  cases c <;> try cases e
  rename_i x
  cases x <;> first | exact e | cases e
theorem keeps_hashes (K : Keeps A m n c) : A.Calls (onAct fun _ => Hand.hashes) n.batch.hashes := K.batchHashes.of_le fun c e => by
  cases c <;> try cases e
  rename_i x
  cases x <;> first | rfl | cases e
theorem keeps_oracles (K : Keeps A m n c) : A.Calls (onAct fun _ => Hand.oracles) n.hashes := K.hashes.of_le fun c e => by
  cases c <;> try cases e
  rename_i x
  cases x <;> first | rfl | cases e
theorem keeps_draws (K : Keeps A m n c) : A.Calls (onAct fun _ => Hand.draws) n.batch.salts := K.salts.of_le fun c e => by
  cases c <;> try cases e
  rename_i x
  cases x <;> first | rfl | cases e
theorem keeps_clocks (K : Keeps A m n c) : A.Calls (onAct fun _ => fun | .clock .. => true | _ => false) c :=
  K.clocks.of_le fun c e => by
    cases c <;> try cases e
    rename_i x
    cases x <;> first | rfl | cases e
end Round
end ExactSeeds.SlotBatch.Joined.Specified.Proof
