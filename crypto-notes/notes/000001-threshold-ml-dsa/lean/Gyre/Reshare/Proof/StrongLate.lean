import Gyre.Reshare.Strong
import Gyre.Reshare.Proof.ReleaseHook
import Gyre.Engine.Proof.StrongTop
/-! # The late reduction on draws made ahead, in closed form -/
noncomputable section
namespace Gyre.Reshare.Strong
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin gyre gyreGood keyVec opensFrom Valid)
open Gyre.Engine.Strong (fed publicPart pieces accepted result views fulls entries results Late Two' lateHost keyOf askView serve_views
  dOf set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length twin_trans front_three range_getD)
open Gyre.Online.Released (Entry openAt)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw)

abbrev LSide (p : Setup) := Memory p × List Entry
def eagerLate (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : Hook p Empty (fun _ => Unit) (LSide p) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$> (late H E g N (keyOf E k) ω s sid j V note v z.1).serve (lateHost H E k δ) z.2
def look (c : Cache p) (sid : Sid p) (V : View p) : List Fq := (c.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)
def Has (c : Cache p) (sid : Sid p) (V : View p) : Prop := ∃ o, (sid, V, o) ∈ c
/-- The side state after a set begins. -/
def begun (δ : ℕ → Draw) (name : Name p) (sid : Sid p) (V : View p) (note : Note) (z : LSide p) : LSide p :=
  let c := script gyre sid (views H E k δ z.2.length note) z.1.1.1 2 V
  let o₁ := look c sid V; let o₂ := look c sid (V ++ [.shown o₁])
  (((c, z.1.1.2 + note.length), (accepted H E (keyOnly name) note o₁ o₂).elim z.1.2 fun i =>
    (sid, V ++ [.shown o₁, .shown o₂], z.1.1.2 + i) :: z.1.2), z.2 ++ entries H E k δ z.2.length note)
def lateFn (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : HookFn p (LSide p) := fun s sid j V note v z =>
  match z.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => (moved gyre H E ω s sid V j (Engine.Strong.third ((openAt y.2.2 z.2).1.getD 0)), z.1, (openAt y.2.2 z.2).2)
  | none => match sid.1.kind with
    | .keygen _ => (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v
        else moved gyre H E ω s sid V j (keyVec E k V), z)
    | .reshare .. => (v, z)
    | .sign name .. => if s.born[g]? ≠ some name.root.sid ∨ ¬ name.Fit then (v, z) else
        let z' := if note = [] ∨ Has z.1.1.1 sid V ∨ N < z.1.1.2 + note.length then z else begun H E k δ name sid V note z
        (moved gyre H E ω s sid V j (look z'.1.1.1 sid V), z')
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
end Gyre.Reshare.Strong
