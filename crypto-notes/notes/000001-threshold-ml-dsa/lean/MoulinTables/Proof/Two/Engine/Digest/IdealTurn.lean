import MoulinTables.Proof.Two.Engine.Digest.IdealLow

/-! # Moves that do not read the table of shifts -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_ite leaves_bind)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (N : ℕ) (key : Key)

/-- The memory with an empty table of shifts. -/
def clear (s : F.Home) : F.Home := { s with shifts := fun _ => none }
def Early : F.Turn C C' L.Post → Prop | .late _ | .show .. | .fix _ | .read _ => False | _ => True
theorem turn_clear {x : F.Turn C C' L.Post} (hx : Early x) (s : F.Home) (k : L.Rings) :
    L.turn N key 0 x (clear s, k) = (fun r => (r.1, clear r.2.1, r.2.2)) <$> L.turn N key 0 x (s, k) := by
  cases x <;> try exact hx.elim
  case hash | engine => simp only [Layers.turn, Frame.turn, Functor.map_map]
  case key =>
    simp only [Layers.turn, Frame.turn, Functor.map_map]
    by_cases e : s.desk.book.keyed
    · rw [if_pos e, if_pos (show (clear s).desk.book.keyed from e)]; rfl
    · rw [if_neg e, if_neg (show ¬ (clear s).desk.book.keyed from e)]
      split_ifs <;> simp only [_root_.map_bind, map_pure] <;> rfl
  case draw j =>
    simp only [Layers.turn, Frame.turn]
    by_cases e : s.desk.book.key = none
    · rw [if_pos e, if_pos (show (clear s).desk.book.key = none from e)]; rfl
    · rw [if_neg e, if_neg (show ¬ (clear s).desk.book.key = none from e), bind_map_left, bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun g => ?_)
      cases g
      · rfl
      · dsimp only; split_ifs <;> simp only [_root_.map_bind, map_pure] <;> rfl
  case start j x =>
    simp only [Layers.turn, Frame.turn]
    by_cases e : s.fixed ∧ s.desk.book.key ≠ none
    · rw [if_pos e, if_pos (show (clear s).fixed ∧ (clear s).desk.book.key ≠ none from e)]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun b => ?_)
      cases b <;> cases x <;> rfl
    · rw [if_neg e, if_neg (show ¬ ((clear s).fixed ∧ (clear s).desk.book.key ≠ none) from e)]; rfl
  case collect j n ρ =>
    simp only [Layers.turn, Frame.turn, show (clear s).runs = s.runs from rfl]
    cases s.runs j n
    · rfl
    · simp only [Option.elim, Functor.map_map]
      refine congrArg (· <$> _) (funext fun b => ?_)
      cases b <;> rfl
  case commit j a =>
    simp only [Layers.turn]
    by_cases e : s.desk.Waits j a ∧ (a ∈ s.desk.book.committed ∨ s.desk.book.tries < N)
    · rw [if_pos e, if_pos (show (clear s).desk.Waits j a ∧ (a ∈ (clear s).desk.book.committed ∨ (clear s).desk.book.tries < N) from e)]
      simp only [_root_.map_bind, map_pure]; rfl
    · rw [if_neg e, if_neg (show ¬ ((clear s).desk.Waits j a ∧ (a ∈ (clear s).desk.book.committed ∨ (clear s).desk.book.tries < N)) from e)]; rfl
/-- The key after a move. -/
def keyAfter (B : Book p) : (x : F.Turn C C' L.Post) → x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) → Option Public | .key .., r => r | _, _ => B.key
theorem turn_keeps {x : F.Turn C C' L.Post} (hx : Early x) (s : F.Home) (k : L.Rings) :
    Leaves (fun r => r.2.1.shifts = s.shifts ∧ r.2.1.desk.book.lists = s.desk.book.lists ∧ r.2.1.desk.book.key = keyAfter s.desk.book x r.1)
      (L.turn N key 0 x (s, k)) := by
  cases x <;> try exact hx.elim
  case hash | engine => simp only [Layers.turn, Frame.turn, Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
  case key =>
    simp only [Layers.turn, Frame.turn]
    refine leaves_map' (J := fun r => r.2.shifts = s.shifts ∧ r.2.desk.book.lists = s.desk.book.lists ∧ r.2.desk.book.key = r.1) ?_ fun _ h => h
    split_ifs
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, rfl, rfl⟩
  case draw j =>
    simp only [Layers.turn, Frame.turn]
    refine leaves_bind (J := fun r => r.2.shifts = s.shifts ∧ r.2.desk = s.desk) (leaves_ite ⟨rfl, rfl⟩ (leaves_map _ fun g => by cases g <;> exact ⟨rfl, rfl⟩)) ?_
    rintro ⟨g, t⟩ ⟨a, b⟩
    have e : t.shifts = s.shifts ∧ t.desk.book.lists = s.desk.book.lists ∧ t.desk.book.key = s.desk.book.key := ⟨a, by rw [show t.desk = s.desk from b], by rw [show t.desk = s.desk from b]⟩
    exact leaves_ite (leaves_seq _ fun _ => e) e
  case start j x =>
    simp only [Layers.turn, Frame.turn]
    refine leaves_map' (J := fun r => r.2.shifts = s.shifts ∧ r.2.desk.book.lists = s.desk.book.lists ∧ r.2.desk.book.key = s.desk.book.key) ?_ fun _ h => h
    exact leaves_ite (leaves_map _ fun b => by cases b <;> cases x <;> exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩
  case collect j n ρ =>
    simp only [Layers.turn, Frame.turn]
    refine leaves_map' (J := fun r => r.2.shifts = s.shifts ∧ r.2.desk.book.lists = s.desk.book.lists ∧ r.2.desk.book.key = s.desk.book.key) ?_ fun _ h => h
    cases s.runs j n
    · exact ⟨rfl, rfl, rfl⟩
    · refine leaves_map _ fun b => ?_
      cases b
      exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, (Keying.holds ..).1, holds_key ..⟩]
  case commit j a =>
    simp only [Layers.turn]
    refine leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_⟩ <;> dsimp only [keyAfter] <;> split_ifs <;> rfl

end MoulinTables.Two.Run.Hashing
