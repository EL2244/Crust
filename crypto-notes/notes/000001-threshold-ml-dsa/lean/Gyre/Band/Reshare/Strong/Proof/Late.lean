import Gyre.Band.Reshare.Strong.Statement
import Gyre.Reshare.Proof.StrongJoin
import Gyre.Band.Engine.Strong.Proof.Join
/-! # The late reduction on draws made ahead, in closed form -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin keyVec opensFrom Valid)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces keyOf dOf twin_trans front_three range_getD)
open Gyre.Engine.BandStrong (Draw publicPart parts accepted result third views fulls entries results Late Two' lateHost askView serve_views
  set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length)
open Gyre.Reshare.Strong (keyOnly Memory look Has look_cons has_cons twin_free mark_first game_calls')
open Gyre.Band.Released (Entry openAt)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw)

abbrev LSide (p : Setup) := Memory p × List Entry
def eagerLate (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : Hook p Empty (fun _ => Unit) (LSide p) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$> (late H E g N (keyOf E k) ω s sid j V note v z.1).serve (lateHost H E k δ) z.2
/-- The side state after a set begins. -/
def begun (δ : ℕ → Draw) (name : Name p) (sid : Sid p) (V : View p) (note : Note) (z : LSide p) : LSide p :=
  let c := script band sid (views H E k δ z.2.length note) z.1.1.1 3 V
  let o₁ := look c sid V; let o₂ := look c sid (V ++ [.shown o₁]); let o₃ := look c sid (V ++ [.shown o₁, .shown o₂])
  (((c, z.1.1.2 + note.length), (accepted H E (keyOnly name) note o₁ o₂ o₃).elim z.1.2 fun i =>
    (sid, V ++ [.shown o₁, .shown o₂, .shown o₃], z.1.1.2 + i) :: z.1.2), z.2 ++ entries H E k δ z.2.length note)
def lateFn (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : HookFn p (LSide p) := fun s sid j V note v z =>
  match z.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => (moved band H E ω s sid V j (third ((openAt y.2.2 z.2).1.getD 0)), z.1, (openAt y.2.2 z.2).2)
  | none => match sid.1.kind with
    | .keygen _ => (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v
        else moved band H E ω s sid V j (keyVec E k V), z)
    | .reshare .. => (v, z)
    | .sign name .. => if s.born[g]? ≠ some name.root.sid ∨ ¬ name.Fit then (v, z) else
        let z' := if note = [] ∨ Has z.1.1.1 sid V ∨ N < z.1.1.2 + note.length then z else begun H E k δ name sid V note z
        (moved band H E ω s sid V j (look z'.1.1.1 sid V), z')
theorem late_eq (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) (s sid j V note v z) :
    eagerLate H E k g N δ ω s sid j V note v z = pure (lateFn H E k g N δ ω s sid j V note v z) := by
  unfold eagerLate late lateFn
  cases z.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => rfl
  | none =>
    rcases sid with ⟨⟨_ | ⟨name, w, B⟩ | _, r⟩, M⟩
    rotate_left 2
    · rfl
    · rfl
    · dsimp only [planted, keyOf]
      split
      · simp only [pure_bind, if_true]; rfl
      · by_cases hc : note = [] ∨ Has z.1.1.1 (⟨.sign name w B, r⟩, M) V ∨ N < z.1.1.2 + note.length
        · rw [if_pos hc, if_pos (show note = [] ∨ (∃ o, (((⟨.sign name w B, r⟩, M) : Sid p), V, o) ∈ z.1.1.1) ∨ _ from hc)]
          simp only [pure_bind, if_true]; rfl
        · rw [if_neg hc, if_neg (show ¬ (note = [] ∨ (∃ o, (((⟨.sign name w B, r⟩, M) : Sid p), V, o) ∈ z.1.1.1) ∨ _) from hc)]
          have hl : ¬ z.1.1.2 + note.length = z.1.1.2 := fun h => hc (.inl (List.eq_nil_of_length_eq_zero (by omega)))
          rw [bind_map_left, LawfulMonad.bind_assoc, serve_seq]
          erw [serve_views]
          simp only [pure_bind, if_neg hl]
          rfl
end Gyre.Reshare.BandStrong
