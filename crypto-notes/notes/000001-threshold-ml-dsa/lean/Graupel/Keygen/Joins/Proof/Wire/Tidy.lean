import Graupel.Keygen.Joins.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Tidy
/-! # The program over the key store: its calls are counted, and they are fresh -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Hop (leaves_bind leaves_map leaves_true)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve costs_of_calls)
open Counts (Weighs Rates Rated weighs_plus weighs_oracles rough fresh_bind rated_rough step_moves)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}

theorem weighs_free {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Weighs (fun _ => 0) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- The weights a for calls of oracles, b for calls of G and m for messages. -/
def rate (a b m : ℕ) (x : Call Λ F ⊕ Names) : ℕ := if isOracle x then a else if isHash x then b else m
theorem weighs_counted {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (a b m : ℕ) :
    Weighs (rate a b m) (A ()) (a * qH + b * q + m * M) :=
  (weighs_plus (weighs_plus (costs_of_calls h.1 fun _ => le_rfl) (costs_of_calls h.2.1 fun _ => le_rfl))
    (costs_of_calls h.2.2 fun _ => le_rfl)).weaken (fun x => by
      simp only [rate, isMessage, Pi.add_apply]; cases isOracle x <;> cases isHash x <;> simp) le_rfl
theorem weighs_two {A : Adversary Λ T N C loads F} {q M : ℕ} (h : Law.Calls isHash (A ()) q) (h' : Law.Calls isMessage (A ()) M) (b m : ℕ) :
    Weighs (rate 0 b m) (A ()) (b * q + m * M) :=
  (weighs_plus (costs_of_calls h fun _ => le_rfl) (costs_of_calls h' fun _ => le_rfl)).weaken (fun x => by
    simp only [rate, isMessage, Pi.add_apply]; cases isOracle x <;> cases isHash x <;> simp) le_rfl
/-- For weights that leave the oracles free, the later game costs nothing. -/
theorem weighs_atop {A : Adversary Λ T N C loads F} {q M : ℕ} (h : Law.Calls isHash (A ()) q) (h' : Law.Calls isMessage (A ()) M)
    (W : Rates) {k n : ℕ} (f : W.Fits k n)
    (l : W.ora = 0) : Weighs W.weight (atop A) (W.G * q + n * M) := by
  have free {β : Type} (p : Prog Oracle Oracle.Ans β) : Weighs (W.weight (Λ := Λ)) (onOracles Λ p) 0 :=
    weighs_oracles (fun _ => l.le) (weighs_free p)
  refine costs_le (m := 0) (costs_serve (fun x ⟨b, s, g, e⟩ => ?_) (weighs_two h h' W.G n) _) (fun _ => costs_map (free _)) (by simp)
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · exact costs_map (costs_then (free _) (Nat.zero_le _))
  · exact ⟨l.le, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step f o)))
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial

/-- Each party has passed the rounds in which it padded. -/
def Passed (u : Bool × Floor Λ F) (S : Set (Party × ℕ)) : Prop := (∀ i, (u.2.1 i).me = i) ∧
  (u.1 = false → ∀ i, (u.2.1 i).round = 21) ∧ ∀ z ∈ S, (u.2.1 z.1).round = 0 ∨ z.2 ≤ (u.2.1 z.1).round
theorem fresh_upper {β : Type} (l : T ≤ N) (x) {u S} (h : Passed u S) {f : _ → Steps Λ β}
    (hf : ∀ r S', Passed r.2 S' → Fresh Λ N C (f r) S') : Fresh Λ N C (upper Λ T N C loads F x u >>= f) S := by
  obtain ⟨b, s, g, e⟩ := u
  have still (p) (hp : Weighs (rough N C default) p 0) (hl : Leaves (fun r => r.2.1 = b ∧ r.2.2.1 = s) p) : Fresh Λ N C (p >>= f) S :=
    fresh_bind hp hl (Nat.zero_le _) (by simp) subset_rfl fun r v S' m => hf _ _ <| by
      simp only [Passed, v.1, v.2]; exact ⟨h.1, h.2.1, fun z c => h.2.2 z (m c)⟩
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine still _ (costs_map (costs_map (weighs_oracles (fun _ => le_rfl) (weighs_free _)))) ?_
    unfold upper front; dsimp only
    rw [Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  · exact still _ ⟨le_rfl, fun _ => trivial⟩ fun _ => ⟨rfl, rfl⟩
  · exact still _ ⟨by simp [rough, Prim.Fair], fun _ => trivial⟩ fun _ => ⟨rfl, rfl⟩
  · unfold upper front; dsimp only; split_ifs with hi
    swap; · exact hf _ _ h
    rw [Functor.map_map, bind_map_left]
    rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with v | ⟨r, v⟩
    · rw [v]; exact hf _ _ (by simpa only [Passed, update_eq_self] using h)
    have m : (s i).me = i := h.1 i
    have w := Rated.step (s := s i) (loads := loads) (k := 1) (n := 1) (rated_rough l (m.symm ▸ hi) _) (by simp [Rates.Fits]) o
    rw [m] at w
    refine fresh_bind (S₀ := insert (i, (s i).round + 1) S) w v le_rfl (fun _ => ⟨fun c => ?_, .inl rfl⟩) (Set.subset_insert ..)
      fun y ⟨y₁, y₂⟩ S' c => hf _ _ ⟨fun j => ?_, fun n => ?_, fun z d => ?_⟩
    · have := h.2.2 _ c; dsimp only at this; omega
    · rcases eq_or_ne j i with rfl | n
      · simpa [m] using y₁
      · simpa [n] using h.1 j
    · have := h.2.1 n i; dsimp only at this; omega
    · rcases eq_or_ne z.1 i with a | n
      · simp only [a, update_self]
        rcases c d with rfl | d
        · omega
        · have := h.2.2 z d; rw [a] at this; dsimp only at this; omega
      · rcases c d with rfl | d
        · exact absurd rfl n
        · simpa [n] using h.2.2 z d
  · cases b
    · refine fun d _ => hf _ _ ⟨h.1, nofun, fun z c => .inr ?_⟩
      have := h.2.2 z c; have := h.2.1 rfl z.1; dsimp only at *; omega
    · exact hf _ _ h
theorem fresh_serve {γ β : Type} (l : T ≤ N) (p : Prog (Call Λ F ⊕ Names) (Tamper.Named (Call.Ans Λ F) Names) γ) {u S}
    (h : Passed u S) {f : _ → Steps Λ β} (hf : ∀ r S', Fresh Λ N C (f r) S') :
    Fresh Λ N C (p.serve (upper Λ T N C loads F) u >>= f) S := by
  induction p generalizing u S with
  | ret a => exact hf ..
  | draw q k ih => exact fun b _ => ih b h
  | ask x k ih => rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]; exact fresh_upper l x h fun r _ v => ih r.1 v
theorem tidy_of {A : Adversary Λ T N C loads F} {q M : ℕ} (h : Law.Calls isHash (A ()) q) (h' : Law.Calls isMessage (A ()) M) (l : T ≤ N) :
    Fresh Λ N C (atop A) ∅ ∧ Law.Calls (isTest Λ) (atop A) (128 * M) ∧ Law.Calls (isVow Λ) (atop A) (q + 256 * M) := by
  refine ⟨fresh_serve l _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => False.elim⟩ fun r S => ?_, ?_, ?_⟩
  · exact fresh_bind (z := default) (weighs_oracles (fun _ => le_rfl) (weighs_free _)) (leaves_true _) (Nat.zero_le _) (by simp)
      subset_rfl fun _ _ _ _ => trivial
  · refine Law.calls_mono ((weighs_atop h h' ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ (k := 0) (n := 128) (by simp [Rates.Fits]) rfl).calls ?_) (by simp)
    rintro (x | x); · exact le_rfl
    cases x <;> exact le_rfl
  · refine Law.calls_mono ((weighs_atop h h' ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩ (k := 1) (n := 256) (by simp [Rates.Fits]) rfl).calls ?_) (by simp)
    rintro (x | x); · exact le_rfl
    cases x <;> exact le_rfl
theorem tidy : Tidy := fun _ _ _ _ _ _ _ _ _ _ _ h l => tidy_of h.2.1 h.2.2 l
end Graupel.Keygen.Links.Joins
