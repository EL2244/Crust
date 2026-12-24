import Rime.BoundSessions.Proof.KeyGeneration.Plan
import Rime.Proof.KeyGeneration.LateGen
import Shared.Games.Base.MeanRime
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' calls images)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shown
export Rime.Keygen.Shown (Tame tame_bind tame_mono)
end Rime.BoundSessions.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
def seedy : Ora T ⊕ Cell G → Bool
  | .inl (.h (.dealDigest ..)) | .inl (.h (.pieceKey ..)) | .inr (.deal ..) | .inr (.dealt ..) | .inr (.pieceKey ..) => true
  | _ => false
def imagy : Ora T ⊕ Cell G → Bool | .inl (.h (.image ..)) | .inr .si | .inr (.image ..) => true | _ => false
def Calm (ok : Ora T ⊕ Cell G → Prop) (P : α → Prop) (p : Act T α) : Prop := Tame ok (fun o => ∀ a ∈ o, P a) p.run
variable {ok : Ora T ⊕ Cell G → Prop} {P : α → Prop} {P' : β → Prop}
theorem calm_bind {p : Act T α} {f : α → Act T β} (h : Calm ok P p) (h' : ∀ a, P a → Calm ok P' (f a)) : Calm ok P' (p >>= f) :=
  tame_bind h fun o ho => by
    cases o with
    | none => exact fun _ h => by cases h
    | some a => exact h' a (ho a rfl)
theorem calm_seq {p : Act T α} {f : α → Act T β} (h : Calm ok (fun _ => True) p) (h' : ∀ a, Calm ok P' (f a)) : Calm ok P' (p >>= f) :=
  calm_bind h fun a _ => h' a
theorem calm_pure {a : α} (h : P a) : Calm ok P (pure a) := fun _ e => by cases e; exact h
theorem calm_fail : Calm ok P (failure : Act T α) := fun _ e => by cases e
theorem calm_map {p : Act T α} {f : α → β} (h : Calm ok (fun _ => True) p) (h' : ∀ a, P' (f a)) : Calm ok P' (f <$> p) :=
  calm_seq h fun a => calm_pure (h' a)
theorem calm_must (c : Prop) : Calm ok (fun _ => c) (must c : Act T Unit) := by
  unfold must; split
  · exact calm_pure ‹_›
  · exact calm_fail
theorem calm_true {p : Act T α} (h : Calm ok P p) : Calm ok (fun _ => True) p := tame_mono h (fun _ h => h) fun _ _ _ _ => trivial
theorem calm_got (o : Option α) : Calm ok (fun a => o = some a) (got o : Act T α) := fun _ e => e
theorem calm_up {p : Low T α} (h : Tame ok (fun _ => True) p) : Calm ok (fun _ => True) (up p) :=
  tame_bind h fun _ _ => fun _ _ => trivial
theorem calm_discard {p : Act T α} (h : Calm ok (fun _ => True) p) : Calm ok (fun _ => True) (discard p) :=
  calm_map (f := fun _ => ()) h fun _ => trivial
theorem calm_mapM {ι : Type} {f : ι → Act T α} (h : ∀ i, Calm ok (fun _ => True) (f i)) (l : List ι) :
    Calm ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact calm_pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact calm_seq (h a) fun _ => calm_seq ih fun _ => calm_pure trivial
theorem tame_base {z : Ora T} (h : ok (.inl z)) : Tame ok (fun _ => True) (base z) := ⟨h, fun _ => trivial⟩
theorem tame_cell {c : Cell G} (h : ok (.inr c)) : Tame ok (fun _ => True) (cell (T := T) c) := ⟨h, fun _ => trivial⟩
theorem tame_sample (p : PMF α) : Tame ok (fun _ => True) (sample p : Low T α) := fun _ => trivial
theorem tame_pure (a : α) : Tame ok (fun _ => True) (pure a : Low T α) := trivial
theorem tame_map {p : Low T α} {f : α → β} (h : Tame ok P p) : Tame ok (fun _ => True) (f <$> p) := tame_bind h fun _ _ => trivial
theorem tame_each {n : ℕ} {f : Fin n → Low T α} (h : ∀ i, Tame ok (fun _ => True) (f i)) : Tame ok (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact tame_bind (h 0) fun _ _ => tame_bind (ih fun i => h _) fun _ _ => trivial
theorem tame_via {Q : Type} {R : Q → Type} {r : (x : Q) → Low T (R x)} (h : ∀ x, Tame ok (fun _ => True) (r x)) (p : Prog Q R α) :
    Tame ok (fun _ => True) (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact tame_bind (h x) fun _ _ => ih _
variable (hk : ∀ z, seedy z = false → imagy z = false → ok z) (C' : PieceSet G) (s : Box' T)
include hk
theorem calm_drawOf (m V x) : Calm ok (fun _ => True) (drawOf 8 s m V x) := by
  simp only [drawOf, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
omit hk in
theorem calm_starOf (a) : Calm ok (fun m => (s.made m).isSome) (starOf s a) :=
  calm_seq (calm_true (calm_must _)) fun _ => calm_seq (calm_true (calm_got _)) fun _ =>
    calm_bind (P := fun _ => (s.made _).isSome) (calm_bind (calm_got _) fun _ h => calm_pure (by simp [h])) fun _ h => calm_pure h
theorem calm_kemOf (m) : Calm ok (fun _ => True) (kemOf 8 s m) := by
  simp only [kemOf, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_keyOf (a) : Calm ok (fun _ => True) (keyOf 8 s a) := by
  have := fun a => calm_true (calm_starOf (ok := ok) s a); simp only [keyOf, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_pairOf (a j V i) : Calm ok (fun _ => True) (pairOf 8 s a j V i) := by
  simp only [pairOf, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_ownF (a u) : Calm ok (fun _ => True) (ownF 8 s a u) := by
  have := calm_keyOf hk s; simp only [ownF, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_bothF (a j u) : Calm ok (fun _ => True) (bothF 8 s a j u) := by
  simp only [bothF, pairKeyOf, Nat.reduceLeDiff, ↓reduceIte]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_kidOf (a) : Calm ok (fun _ => True) (kidOf 8 s a) := by
  have := calm_ownF hk s; simp only [kidOf]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_triesOf (key sid l used) : Calm ok (fun _ => True) (triesOf (T := T) C' key sid l used) := by
  induction l generalizing used with
  | nil => exact calm_pure trivial
  | cons r l ih =>
    refine calm_seq (calm_up (tame_base (hk _ rfl rfl))) fun _ => calm_seq (calm_true (calm_must _)) fun _ => ?_
    split
    · exact calm_pure trivial
    · split
      · exact calm_pure trivial
      · exact ih _
theorem tame_serves (i k x) : Tame ok (fun _ => True) (serves 8 s i k x) := by
  cases x with
  | h x => exact tame_base (hk _ rfl rfl)
  | f y => exact tame_base (hk _ rfl rfl)
  | own u => exact tame_map (calm_ownF hk s i u)
  | pair j u =>
    simp only [serves]; split
    · exact tame_map (calm_bothF hk s _ _ u)
    · trivial
end Rime.BoundSessions.Keygen.Shown
