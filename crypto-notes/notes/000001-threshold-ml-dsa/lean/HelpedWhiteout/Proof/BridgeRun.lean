import HelpedWhiteout.Proof.BridgeMoves
import HelpedWhiteout.Proof.Lasting
/-! # A whole run of moves runs alike under both hosts, unless a nonce or a digest repeats -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {α β : Type} {g : Table G} {c : Drawn G}

/-- A nonce was not new, or two dealt requests have one digest. -/
def Dead (m : Mem G) : Prop := ¬ (Apart m ∧ Fresh m)
theorem Dead.later {m m' : Mem G} (h : Dead m) (l : m.log <:+ m'.log) : Dead m' := fun d => h ⟨d.1.before l, d.2.before l⟩
theorem left_leaves {I : α → List (Word G) → Prop} {q : Code G α} {s : Left G} (h : Leaves (fun r => I r.1 r.2) (q.serve strictly s.1)) :
    Leaves (fun r => I r.1 r.2.1) (q.serve leftHost s) := by
  rw [show q.serve leftHost s = _ from Law.serve_serve q s.1 s.2]
  exact leaves_bind (leaves_serve h hiddenHost s.2) fun _ e => e
/-- The moves of a program, from a public state. -/
abbrev moves (tr : Bytes) (p : Prog (Move G) Move.Reply α) (m : Mem G) : Code G (α × Mem G) := p.serve (fun x s => step tr s x) m
variable (lasting : Lasting) (tr : Bytes) (p : Prog (Move G) Move.Reply α)
include lasting
theorem run_lasts : ∀ m l, Inv m l → Leaves (fun r => Inv r.1.2 r.2 ∧ m.log <:+ r.1.2.log) ((moves tr p m).serve strictly l) := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ h => ⟨h, List.suffix_refl _⟩
  | hs β μ k ih => exact fun m l h b => ih b m l h
  | hc x k ih =>
    intro m l h
    rw [moves, serve_seq, serve_call, serve_seq]
    exact leaves_bind (lasting G tr m l x h) fun r e => leaves_mono (ih _ _ _ e.1) fun _ e' => ⟨e'.1, e.2.trans e'.2⟩
theorem tied_dead {m : Mem G} {s : Left G} (i : Inv m s.1) (d : Dead m) {P} (q) :
    Tied g (Joined c (fun r => Dead r.2) P) ((moves tr p m).serve leftHost s) q :=
  (Tied.dead (left_leaves (I := fun r l => Inv r.2 l ∧ m.log <:+ r.2.log) (run_lasts lasting tr p m s.1 i))).mono fun _ _ e =>
    .inl (d.later e.2)
theorem tied_run (facts : Book.Facts) : ∀ m l J, Match m J → Inv m l → Tied g (Joined c (fun r => Dead r.2) fun r J => Match r.2 J)
    ((moves tr p m).serve leftHost (c.left l J)) ((moves tr p m).serve rightHost (c.right l J)) := by
  induction p using Prog.induction_do with
  | hp a => exact fun m l J h _ => .pure (.inr ⟨rfl, l, J, h, rfl, rfl⟩)
  | hs β μ k ih => exact fun m l J h i => .draw fun b _ => ih b m l J h i
  | hc x k ih =>
    intro m l J h i
    by_cases d : Dead m
    · exact tied_dead lasting tr _ i d _
    rw [moves, serve_seq, serve_call, serve_seq, serve_seq]
    have bi := facts _ _ _ _ _ _ m (i.reach (not_not.1 d).1 (not_not.1 d).2)
    refine ((alike_step h bi tr x l).left (left_leaves (I := fun r l => Inv r.2 l ∧ m.log <:+ r.2.log) (lasting G tr m l x i))).bind ?_
    rintro ⟨⟨r, m'⟩, s⟩ ⟨r', t⟩ ⟨e | ⟨rfl, l', J', h', rfl, rfl⟩, i', -⟩
    exacts [tied_dead lasting tr _ i' (fun d => e d.1) _, ih r m' l' J' h' i']
/-- At the end the left run is lost, or the record matches a state that the machine reaches. -/
theorem tied_moves (facts : Book.Facts) (l : List (Word G)) (h : Inv (.start : Mem G) l) :
    Tied g (Joined c (fun r => Dead r.2) fun r J => Match r.2 J ∧ Book.Inv G.board r.2)
      ((moves tr p .start).serve leftHost (c.left l ⟨0, .empty, 0⟩)) ((moves tr p .start).serve rightHost (c.right l ⟨0, .empty, 0⟩)) := by
  refine ((tied_run lasting tr p facts _ l _ .start h).left (left_leaves (I := fun r l => Inv r.2 l ∧ _ <:+ r.2.log)
    (run_lasts lasting tr p _ l h))).mono fun a b ⟨e, i, _⟩ => ?_
  by_cases d : Dead a.1.2
  · exact .inl d
  exact e.imp_right fun ⟨e, l, J, k, r⟩ => ⟨e, l, J, ⟨k, facts _ _ _ _ _ _ _ (i.reach (not_not.1 d).1 (not_not.1 d).2)⟩, r⟩
end HelpedWhiteout.Bridge
