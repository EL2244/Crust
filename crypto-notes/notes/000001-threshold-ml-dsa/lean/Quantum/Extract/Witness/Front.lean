import Quantum.Extract.Proof.ExactServe
import Quantum.Extract.Statement.Front
/-! # A front for commit and open

The adversary queries the oracle, commits to marks and opens points. The front extracts at each commitment and hashes at
each opening, and tells the game below what it found. -/
noncomputable section
namespace Quantum.Extract.Wit
open Classical Common
variable {C T Y G τ γ : Type} {RG : G → Type}
inductive Move (C T : Type) | query (c : C) | commit (t : T) | «open» (c : C)
abbrev Move.Reply (Y : Type) : Move C T → Type | .query _ => Y | _ => Unit
inductive Told (C T Y : Type) | committed (t : T) (c : Option C) | opened (c : C) (y : Y)
def front (C T Y α : Type) : Front (Move.Reply (C := C) (T := T) Y) α C T Y (fun _ : Told C T Y => Unit) α where
  σ := Unit
  start := ()
  host
    | .query c, s => .ask (.hash c) fun y => .ret (y, s)
    | .commit t, s => .ask (.extract t) fun c => .ask (.other (.committed t c)) fun u => .ret (u, s)
    | .open c, s => .ask (.hash c) fun y => .ask (.other (.opened c y)) fun u => .ret (u, s)
  last a _ := .ret a
/-- The front meets the premises of Fronts with one query and one extraction in a step. It is not deaf. Above a game that
ignores the extracted points it is deaf. -/
def Serves : Prop := ∀ (C T Y α : Type), let F := front C T Y α; let a : Move C T → Bool := (· matches .query _)
  F.Answers a (fun _ => false) 0 ∧ F.Spends a (· matches .hash _) 1 ∧ F.Spends a (· matches .extract _) 1 ∧
  (Nonempty C → ∀ t, ¬ Deaf (F.host (.commit t) ())) ∧
  ∀ (G τ γ : Type) (RG : G → Type) (w : Told C T Y → τ → Prog G RG (Unit × τ)) u (fin : α → τ → Prog G RG γ),
    (∀ t c, w (.committed t c) = w (.committed t none)) →
    (∀ x s, Deaf ((F.above w u fin).host x s)) ∧ ∀ r s, Deaf ((F.above w u fin).last r s)
theorem deaf_lift (g : Prog G RG γ) : Deaf (lift g : Code C T Y RG γ) := by
  induction g with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem serves : Serves := by
  intro C T Y α F a
  refine ⟨fun x s h => ?_, ⟨fun x s h => ?_, fun _ _ => trivial⟩, ⟨fun x s h => ?_, fun _ _ => trivial⟩, fun ⟨c⟩ t h => ?_,
    fun G τ γ RG w u fin hw => ⟨fun x s => ?_, fun r s => deaf_lift (fin r s.2)⟩⟩
  · cases x with
    | query c => exact ⟨_, .inl ⟨c, id, rfl⟩, rfl⟩
    | _ => cases h
  · cases x with
    | query c => exact absurd rfl h
    | commit t => exact ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩
    | «open» c => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · cases x with
    | query c => exact absurd rfl h
    | commit t => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | «open» c => exact ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩
  · cases h.1 (some c)
  · have tell (m : Told C T Y) : Deaf (((lift (w m s.2) : Code C T Y RG _).bind fun r => .ret ((r.1, s.1), r.2)).bind
        fun r : (Unit × Unit) × τ => .ret (r.1.1, r.1.2, r.2)) := by
      have e := (Law.bind_assoc (lift (w m s.2) : Code C T Y RG _) (fun r => .ret ((r.1, s.1), r.2))
        fun r : (Unit × Unit) × τ => .ret (r.1.1, r.1.2, r.2)).trans (lift_bind (w m s.2) fun r => .ret (r.1, s.1, r.2)).symm
      exact e ▸ deaf_lift _
    cases x with
    | query c => exact fun _ => trivial
    | commit t =>
      exact ⟨fun c => congrArg (fun v : τ → Prog G RG (Unit × τ) => ((lift (v s.2) : Code C T Y RG _).bind
        fun r => .ret ((r.1, s.1), r.2)).bind fun r : (Unit × Unit) × τ => .ret (r.1.1, r.1.2, r.2)) (hw t c), tell _⟩
    | «open» c => exact fun y => tell _
end Quantum.Extract.Wit
