import Gyre.Band.Engine.Strong.Proof.Fed
import Gyre.Engine.Proof.StrongLate
/-! # The late reduction on draws made ahead, in closed form -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Online (muOf)
open Gyre.Band (Shown)
open Gyre.Band.Circuit (outcome attempt_law)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces dOf Memory keyOf look Has)
open Gyre.Band.Released (Entry openAt)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw)

abbrev Late := Band.Released.Call
abbrev Two' := Two (fun _ : Empty => Unit) Band.Released.Call.Reply
/-- The host of the game on released signatures, where attempt number j reads the draw δ j. -/
def lateHost (δ : ℕ → Draw) : (x : Empty ⊕ Late) → List Entry → Prog Empty (fun _ => Unit) (Two' x × List Entry)
  | .inl e, _ => e.elim
  | .inr (.inl x), es =>
    let r := outcome H (E k.2.2) k.key x.1 (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2) (δ es.length)
    pure (Band.Released.early r.1, es ++ [⟨x.2, r.1, r.2, false⟩])
  | .inr (.inr i), es => pure (openAt i es)
abbrev LSide (p : Setup) := Memory p × List Entry
def eagerLate (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : Hook p Empty (fun _ => Unit) (LSide p) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$> (late H E g N (keyOf E k) ω s sid j V note v z.1).serve (lateHost H E k δ) z.2
def entries (δ : ℕ → Draw) (a : ℕ) (note : Note) : List Entry :=
  note.mapIdx fun i x => ⟨x.2, (result H E k x (δ (a + i))).1, (result H E k x (δ (a + i))).2, false⟩
/-- The side state after a set begins. -/
def begun (δ : ℕ → Draw) (name : Name p) (sid : Sid p) (V : View p) (note : Note) (z : LSide p) : LSide p :=
  let c := script band sid (views H E k δ z.2.length note) z.1.1.1 3 V
  let o₁ := look c sid V; let o₂ := look c sid (V ++ [.shown o₁]); let o₃ := look c sid (V ++ [.shown o₁, .shown o₂])
  (((c, z.1.1.2 + note.length), (accepted H E name note o₁ o₂ o₃).elim z.1.2 fun i =>
    (sid, V ++ [.shown o₁, .shown o₂, .shown o₃], z.1.1.2 + i) :: z.1.2), z.2 ++ entries H E k δ z.2.length note)
def lateFn (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) : HookFn p (LSide p) := fun s sid j V note v z =>
  match z.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => (moved band H E ω s sid V j (third ((openAt y.2.2 z.2).1.getD 0)), z.1, (openAt y.2.2 z.2).2)
  | none => match sid.1 with
    | .keygen => (if (s.born ++ [sid.2])[g]? ≠ some sid.2 ∨ sid.2 ∈ s.born.take g then v
        else moved band H E ω s sid V j (keyVec E k V), z)
    | .sign name .. => if s.born[g]? ≠ some name.members then (v, z) else
        let z' := if note = [] ∨ Has z.1.1.1 sid V ∨ N < z.1.1.2 + note.length then z else begun H E k δ name sid V note z
        (moved band H E ω s sid V j (look z'.1.1.1 sid V), z')
/-- How the late reduction asks for the view of an attempt. -/
def askView (x : List Fq × Bytes) : Prog (Empty ⊕ Late) Two' (List (List Fq)) :=
  (fun u => openings (dOf x) (u.1, u.2, none)) <$> call (R := Two') (.inr (.inl (dOf x, x.2)))
attribute [local irreducible] openings outcome in
theorem serve_views (δ : ℕ → Draw) (note : Note) (es : List Entry) :
    (note.mapM askView).serve (lateHost H E k δ) es =
      pure (views H E k δ es.length note, es ++ entries H E k δ es.length note) := by
  induction note generalizing es with
  | nil => simp only [List.mapM_nil, entries, List.mapIdx_nil, List.append_nil]; rfl
  | cons x note ih =>
    rw [List.mapM_cons, serve_seq]
    change Prog.bind (Prog.ret _) _ = _
    simp only [Prog.bind, serve_seq, ih]
    change Prog.ret _ = Prog.ret _
    simp only [views, entries, List.mapIdx_cons, List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1,
      List.append_assoc, List.singleton_append, Nat.add_zero]
    rfl
theorem late_eq (g N : ℕ) (δ : ℕ → Draw) (ω : Coins p) (s sid j V note v z) :
    eagerLate H E k g N δ ω s sid j V note v z = pure (lateFn H E k g N δ ω s sid j V note v z) := by
  unfold eagerLate late lateFn
  cases z.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => rfl
  | none =>
    rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩
    · rfl
    · dsimp only [planted, keyOf]
      split
      · simp only [pure_bind, if_true]; rfl
      · by_cases hc : note = [] ∨ Has z.1.1.1 (.sign name w B, M) V ∨ N < z.1.1.2 + note.length
        · rw [if_pos hc, if_pos (show note = [] ∨ (∃ o, ((Task.sign name w B, M), V, o) ∈ z.1.1.1) ∨ _ from hc)]
          simp only [pure_bind, if_true]; rfl
        · rw [if_neg hc, if_neg (show ¬ (note = [] ∨ (∃ o, ((Task.sign name w B, M), V, o) ∈ z.1.1.1) ∨ _) from hc)]
          have hl : ¬ z.1.1.2 + note.length = z.1.1.2 := fun h => hc (.inl (List.eq_nil_of_length_eq_zero (by omega)))
          rw [bind_map_left, LawfulMonad.bind_assoc, serve_seq]
          erw [serve_views]
          simp only [pure_bind, if_neg hl]
          rfl
end Gyre.Engine.BandStrong
