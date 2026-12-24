import Refine.Nunatak.Statement.JoinedPublic
import Common.Tools.Calls
/-! # The counts of the adversary that the public calls give -/
noncomputable section
namespace Refine.Nunatak.Joined.Public
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Keygen.Linked (Identity Memo)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {α β : Type} (c : Party) (keys : Identity)
abbrev Replies (B : Keygen.Hashes) := Two (Run.Reply (B := B)) Whole.Move.Reply
/-- The answers of the second stage. -/
def wrap : (x : Run B ⊕ Whole.Move) → List Memo → Second B (Replies B x × List Memo)
  | .inl m, N => (strip c keys m N).via fun y => call (R := Replies B) (.inl y)
  | .inr m, N => (·, N) <$> call (R := Replies B) (.inr m)
theorem rest_eq (A : Adversary B) (x key both) :
    (stripped c keys A).rest x key both = Prod.fst <$> (A.rest x.1 key both).serve (wrap c keys) x.2 := by
  unfold stripped; dsimp only; congr 2
/-- The class does not read the bytes of a delivery. -/
def Blind (u : Run B → Bool) : Prop := ∀ k i a b a' b', u (.deliver k i a' b') = u (.deliver k i a b)
theorem strip_calls {u : Run B → Bool} (h : Blind u) (m : Run B) (N) : (strip c keys m N).Calls u (1 * (u m).toNat) := by
  rw [one_mul]
  cases m with
  | start ρ => exact .bind_le (.call _) (fun _ => .pure _ 0) le_rfl
  | deliver k i bad honest =>
    simp only [strip]
    split
    · trivial
    · split
      · trivial
      · exact .map ((Prog.Calls.call _).mono (by rw [h k i bad honest]))
  | oracle z => exact .map (.call _)
  | opens k => exact .map (.call _)
theorem wrap_calls {o : Run B ⊕ Whole.Move → Bool} (h : Blind fun m => o (.inl m)) (x N) :
    (wrap c keys x N).Calls o (1 * (o x).toNat) := by
  rcases x with m | m
  · exact (Prog.Calls.via (k := 1) (o := fun m => o (.inl m)) (fun _ => (Prog.Calls.call _).mono (one_mul _).ge)
      (strip_calls c keys h m N)).mono (one_mul _).le
  · exact .map ((Prog.Calls.call _).mono (one_mul _).ge)
theorem serve_calls {o : Run B ⊕ Whole.Move → Bool} (h : Blind fun m => o (.inl m)) {p : Second B α} {n} (k : p.Calls o n) (N) :
    (p.serve (wrap c keys) N).Calls o n := (Prog.Calls.serve (wrap_calls c keys h) k N).mono (one_mul _).le
theorem serve_first (p : Prog (Run B) Run.Reply α) (N) :
    (p.via fun y => call (R := Replies B) (.inl y)).serve (wrap c keys) N =
      (p.serve (strip c keys) N).via fun y => call (R := Replies B) (.inl y) := by
  rw [serve_via, via_serve]
  exact congrArg (p.serve · N) (funext fun x => funext fun s => serve_call _ _ _)
theorem whole_calls {o : Run B ⊕ Whole.Move → Bool} (h : Blind fun m => o (.inl m)) (A : Adversary B) (key both) {n}
    (k : Prog.Calls o (do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both : Second B Output) n) : Prog.Calls o (do
      let (_, x) ← (stripped c keys A).first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      (stripped c keys A).rest x key both : Second B Output) n := by
  have a := serve_calls c keys h k []
  rw [serve_seq, serve_first] at a
  simp only [rest_eq]
  show Prog.Calls o ((((fun r => (r.1.1, r.1.2, r.2)) <$> A.first.serve (strip c keys) []).via _) >>= _) n
  rw [via_map]
  erw [bind_map_left]
  have := a.map (f := Prod.fst)
  rwa [map_bind] at this
theorem carries_map (f : α → β) {p : Second B α} {T} (h : Carries p T) : Carries (f <$> p) T := by
  induction p generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with m | m
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem carries_left (q : Prog (Run B) Run.Reply α) {f : α → Second B β} {T} (h : ∀ a, Carries (f a) T) :
    Carries ((q.via fun y => call (R := Replies B) (.inl y)).bind f) T := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem carries_serve {p : Second B α} {T} (h : Carries p T) (N) : Carries (p.serve (wrap c keys) N) T := by
  induction p generalizing T N with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) N
  | ask x k ih =>
    rcases x with m | m
    · exact carries_left _ fun r => ih r.1 (h r.1) r.2
    · exact ⟨h.1, fun r => ih r (h.2 r) N⟩

theorem counted : Counted := fun B c keys A => by
  have rest {o : Run B ⊕ Whole.Move → Bool} (h : Blind fun m => o (.inl m)) {n} (k : ∀ x key both, (A.rest x key both).Calls o n)
      (x key both) : ((stripped c keys A).rest x key both).Calls o n := by
    rw [rest_eq]; exact (serve_calls c keys h (k ..) _).map
  refine ⟨rest fun _ _ _ _ _ _ => rfl, fun n d r m b o h => ⟨?_, fun key both => ⟨?_, ?_⟩, fun x key both => ⟨?_, ?_, ?_⟩⟩,
    fun T h x key => ?_⟩
  · exact .map ((Prog.Calls.serve (strip_calls c keys fun _ _ _ _ _ _ => rfl) h.starts []).mono (one_mul _).le)
  · exact whole_calls c keys (fun _ _ _ _ _ _ => rfl) A key both (h.keys key both).1
  · exact whole_calls c keys (fun _ _ _ _ _ _ => rfl) A key both (h.keys key both).2
  · exact rest (fun _ _ _ _ _ _ => rfl) (fun x key both => (h.batches x key both).1) x key both
  · exact rest (fun _ _ _ _ _ _ => rfl) (fun x key both => (h.batches x key both).2.1) x key both
  · exact rest (fun _ _ _ _ _ _ => rfl) (fun x key both => (h.batches x key both).2.2) x key both
  · rw [rest_eq]; exact carries_map _ (carries_serve c keys (h x.1 key) _)

end Refine.Nunatak.Joined.Public
