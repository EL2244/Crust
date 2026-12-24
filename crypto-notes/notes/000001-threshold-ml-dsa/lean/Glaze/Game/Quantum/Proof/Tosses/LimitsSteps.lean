import Glaze.Game.Quantum.Statement.TossLimits
import Glaze.Game.Quantum.Proof.Tosses.Packed
/-! # The calls of a step, and the two forms of the private oracles around any program -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Q Z β : Type} {V : Z → Type} {R : Q → Type}

namespace Stepping
variable {σ : Source P V} {c : Z → Bool} {a : ℕ} (one : 1 ≤ a) (h₁ : ∀ x r, Law.Calls c (σ.com x r) a) (h₂ : ∀ x f, Law.Calls c (σ.pad x f) 1)
  (h₃ : ∀ s m, Law.Calls c (σ.toss s m) 1) (h₄ : ∀ m, Law.Calls c (σ.crs m) 1)
section
include h₁
theorem com (z : State P) (s j r) : Law.Calls c (answer σ z (.commit s j r)) a := by
  simp only [answer]; cases z.com (s, j, r); exacts [h₁ .., trivial]
theorem tot (z : State P) (s k r) : ∀ l m, Law.Calls c (total σ z s k r l m) (a * l.length)
  | [], _ => trivial
  | j :: l, m => calls_le (m := a * l.length) (com h₁ z s j (r j)) (fun y => by dsimp only; split_ifs; exacts [tot z s k r l _, trivial])
      (by rw [List.length_cons, Nat.mul_succ]; omega)
end
include h₃ in
theorem toss (z : State P) (s m) : Law.Calls c (answer σ z (.toss s m)) 1 := by
  simp only [answer]; cases z.toss (s, m); exacts [h₃ .., trivial]
include h₄ in
theorem crs (z : State P) (m) : Law.Calls c (answer σ z (.crs m)) 1 := by
  simp only [answer]; cases z.crs m; exacts [h₄ .., trivial]
include h₃ h₄ in
theorem exp (z : State P) (s m) : Law.Calls c (Tossing.expand σ z s m) 2 :=
  calls_le (n := 1) (m := 1) (toss h₃ z s m) (fun v => by split_ifs; exacts [Law.calls_map.2 (crs h₄ z m), trivial]) le_rfl
include h₂ in
theorem pies (z : State P) (s k) : ∀ l, Law.Calls c (pieces σ z s k l) l.length
  | [] => trivial
  | j :: l => calls_le (n := 1) (Law.calls_map.2 (by
      cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r); exacts [h₂ .., trivial]))
      (fun _ => Law.calls_map.2 (pies z s k l)) (by simp [Nat.add_comm])
include h₁ h₂ h₃ h₄ in
theorem steps (b : Bool) (x : Call P) (z : State P) {n : ℕ} (l₁ : a * P.N + 2 ≤ n) (l₂ : a ≤ n) (l₃ : P.N ≤ n) : Law.Calls c (host σ b x z) n := by
  have len (s : P.S) : ((P.who s).sort (· ≤ ·)).length ≤ P.N := by simpa using P.few s
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · refine Law.calls_map.2 ?_
    rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m
    exacts [Law.calls_mono (com h₁ z s j r) l₂, Law.calls_mono (toss h₃ z s m) (by omega), Law.calls_mono (crs h₄ z m) (by omega)]
  · simp only [host]
    rcases z.vowed (s, j) with _ | y
    · have vw : Law.Calls c (vow σ s j z) n := fun x _ r _ => by
        exact calls_le (p := answer σ z (.commit s j r)) (m := 0) (com h₁ z s j r) (fun _ => trivial) l₂
      dsimp only; split_ifs
      all_goals first | exact vw | exact fun _ _ => trivial
    · trivial
  · simp only [host]
    rcases z.vowed (s, j) with _ | ⟨y, _ | r⟩
    · trivial
    · intro v _ u _ r _ pad _
      change Law.Calls c (if _ then _ else _) _
      split_ifs
      all_goals first | trivial | exact calls_le (m := 0) (pies h₂ _ s k _) (fun _ => trivial) ((len s).trans l₃)
    · trivial
  · refine Law.calls_map.2 (calls_le (m := 2) (tot h₁ z s k r _ 0) (fun y => ?_) (by have := Nat.mul_le_mul_left a (len s); omega))
    rcases y with _ | m
    · trivial
    rcases z.done s with _ | ⟨k', v⟩
    · exact Law.calls_map.2 (exp h₃ h₄ z s m)
    · dsimp only; split_ifs; exacts [trivial, Law.calls_map.2 (exp h₃ h₄ z s m)]
/-- A read, as a call of the free source. -/
def asked : (y : Q ⊕ Want P) → Prog (Q ⊕ Ask P) (Two R Ask.Ans) (Two R Want.Ans y)
  | .inl x => .ask (.inl x) .ret
  | .inr (.com x r) => .ask (.inr (.com x r)) .ret | .inr (.pad x f) => .ask (.inr (.pad x f)) .ret
  | .inr (.toss s m) => .ask (.inr (.toss s m)) .ret | .inr (.crs m) => .ask (.inr (.crs m)) .ret
theorem via_asked (σ : Source P V) (p : Prog (Q ⊕ Want P) (Two R Want.Ans) β) : (p.via asked).via (σ.beside R) = p.via (σ.serves R) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask y k ih => rcases y with x | (_ | _ | _ | _) <;> exact congrArg (Prog.bind _) (funext ih)
theorem wanting_via (σ : Source P V) : (wanting P).via σ.gives = σ := by
  simp only [Source.via, wanting, via_call]; rfl
end Stepping
open Stepping
theorem tossSteps : TossSteps := fun P b x z =>
  ⟨steps (σ := points P) (c := fun _ => true) (a := 2) (fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) b x z (by omega) (by omega) (by omega),
    steps (σ := direct P) (c := fun _ => true) (a := 1) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) b x z (by omega) (by omega) (by omega),
    steps (σ := bundles P) (c := fun _ => true) (a := 1) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) b x z (by omega) (by omega) (by omega)⟩
theorem onSources : OnSources :=
  ⟨fun _ _ _ _ p => by rw [← via_asked, ← via_asked]; exact same_sources _,
    fun _ _ _ σ z => ⟨fun b x => by rw [via_host, wanting_via], fun s j k c v u => by rw [via_opening, wanting_via]⟩⟩
end Glaze.Game.Quantum.Tossing
