import Refine.Nunatak.Statement.JoinedBound
import Refine.Nunatak.Proof.Joined.Count
import Nunatak.Whole.Proof.Calls
/-! # The counts of the forger for a pair -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (BatchCall BatchReply corrupt calls_inl)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Batch (Books)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {α β γ : Type} (c : Party) (mac : Mac) (k : ℕ) (key : Key) (both : Bool)
abbrev Replies (B : Keygen.Hashes) (c : Party) := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))
/-- The answers of the second stage. -/
def serving : (x : Run B ⊕ Whole.Move) → List Keygen.Game.Note × Books →
    Batches B c (Two Run.Reply Whole.Move.Reply x × List Keygen.Game.Note × Books)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c (named c k) m s.1).via fun y => call (R := Replies B c) (.inl y)
  | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
      else (·, s) <$> relayAlone c m).via fun y => call (R := Replies B c) (.inr y)
theorem second_eq (p : Second B Output) (N) :
    second c mac k p N key both = p.serve (serving c mac k key both) (N, Whole.noBooks) := by
  unfold second; congr 1

/-! ## The calls on runs -/

theorem no_right (o : (Pairs B c).O → Bool) (q : Batch.Above α) (n : ℕ) :
    (q.via fun y => call (R := Replies B c) (.inr y)).Calls (Sum.elim o fun _ => false) n := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem no_left (o : BatchCall gfField etaMac (.plain H expandA) → Bool) (q : Above B α) (n : ℕ) :
    (q.via fun y => call (R := Replies B c) (.inl y)).Calls (Sum.elim (fun _ => false) o) n := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
/-- A class of calls on runs, against a class of the adversary's calls. -/
structure Pays (o : (Pairs B c).O → Bool) (u : Run B → Bool) : Prop where
  start : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ (u (.start ρ)).toNat
  deliver : ∀ k i m p d s x z, (o (.inr (.deliver k i m p d s x))).toNat ≤ (u (.deliver k i z s)).toNat
  oracle : ∀ z, (o (.inl z)).toNat ≤ (u (.oracle z)).toNat
  opens : ∀ k i, o (.inr (.opens k i)) = false
variable {c} {o : (Pairs B c).O → Bool} {u : Run B → Bool}
theorem Pays.relay (P : Pays c o u) (shut) (m : Run B) (N) : (relay c shut m N).Calls o (u m).toNat := by
  cases m with
  | start ρ => exact .bind_le ((Prog.Calls.call _).mono (P.start ρ)) (fun _ => .pure _ 0) le_rfl
  | deliver k i z src =>
    simp only [Bound.relay, Keygen.Bound.relay]
    split
    · trivial
    · split
      · trivial
      · exact .bind_le ((Prog.Calls.call _).mono (P.deliver ..)) (fun r => by rcases r with _ | ⟨_, _⟩ <;> exact .pure _ 0) le_rfl
  | oracle z => exact .map ((Prog.Calls.call _).mono (P.oracle z))
  | opens k i =>
    simp only [Bound.relay]
    split
    · trivial
    · exact .map (.call_zero (P.opens k i) _)
theorem Pays.keys (P : Pays c o u) (A : Adversary B) {n} (h : ∀ key both, Prog.Calls (Sum.elim u fun _ => false) (do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both : Second B Output) n) : (toBound c mac A).KeyCalls o n := fun key both => by
  suffices ∀ (p : Prog (Run B) Run.Reply (ℕ × A.σ)) N n, ((p.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)) >>=
      fun r => A.rest r.2 key both).Calls (Sum.elim u fun _ => false) n →
      (((p.serve (Bound.relay c fun _ _ => False) N).via fun y => call (R := Replies B c) (.inl y)) >>= fun r =>
        second c mac r.1.1 (A.rest r.1.2 key both) r.2 key both).Calls (Sum.elim o fun _ => false) n by
    simp only [toBound, via_map, bind_map_left]
    rw [← map_bind]
    exact (this A.first [] n (h key both)).map
  intro p
  induction p using Prog.induction_do with
  | hp a =>
    intro N n h
    rw [serve_pure, via_pure, pure_bind, second_eq, ← one_mul n]
    refine Prog.Calls.serve (k := 1) (fun x s => ?_) h _
    cases x with
    | inl m => rw [one_mul]; exact .map (calls_inl (P.relay _ m s.1))
    | inr m => exact no_right ..
  | hs β l k ih => exact fun N n h x => ih x N n (h x)
  | hc x k ih =>
    intro N n h
    simp only [via_bind, via_call, bind_assoc, serve_seq, serve_call] at h ⊢
    exact (calls_inl (P.relay _ x N)).bind_le (fun r => ih r.1 _ _ (h.2 r.1)) (le_of_eq (Nat.add_sub_cancel' h.1))

/-! ## The calls of the batches -/

/-- A reply to each call on runs. -/
def Run.law : (m : Run B) → PMF m.Reply
  | .start _ => .pure ()
  | .deliver .. => .pure none
  | .oracle z => Nunatak.Engine.Keygen.Call.law z
  | .opens .. => .pure none
/-- The second stage with the calls on runs answered by draws. -/
def strip (p : Second B α) : Prog Whole.Move Whole.Move.Reply α := p.via fun
  | .inl m => sample m.law
  | .inr m => if both then call m else idle m
theorem calls_strip {v : Whole.Move → Bool} {p : Second B α} {n} (h : p.Calls (Sum.elim (fun _ => false) v) n) :
    (strip both p).Calls v n := by
  refine (Prog.Calls.via (k := 1) (fun x => ?_) h).mono (one_mul _).le
  rw [one_mul]
  rcases x with m | m
  · exact .sample _ _
  · dsimp only
    split
    · exact .call _
    · rcases m with _ | _ | _ | _ | _ | _ | m | _ | _
      case step => cases m <;> trivial
      case oracle => exact .call _
      case hash => exact .call _
      all_goals trivial
variable {w : BatchCall gfField etaMac (.plain H expandA) → Bool}
theorem calls_right {δ : Type} (φ : α → δ) {q : Batch.Above α} {f : α → Batch.Above β} {g : δ → Batches B c γ} {n}
    (h : (q >>= f).Calls w n) (k : ∀ a j, (f a).Calls w j → (g (φ a)).Calls (Sum.elim (fun _ => false) w) j) :
    (((φ <$> q).via fun y => call (R := Replies B c) (.inr y)) >>= g).Calls (Sum.elim (fun _ => false) w) n := by
  induction q generalizing n with
  | ret a => exact k a n h
  | draw l q ih => exact fun b => ih b (h b)
  | ask x q ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_second (p : Second B α) {n N Bk} (h : ((strip both p).serve (Whole.relay (corrupt c) mac key) Bk).Calls w n) :
    (p.serve (serving c mac k key both) (N, Bk)).Calls (Sum.elim (fun _ => false) w) n := by
  induction p generalizing n N Bk with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih =>
    show (serving c mac k key both x (N, Bk) >>= fun r => (f r.1).serve (serving c mac k key both) r.2).Calls _ n
    rcases x with m | m
    · rw [serving, bind_map_left]
      exact .bind_le (no_left _ _ _ 0) (fun r => ih r.1 (h r.1)) (Nat.zero_add _).le
    cases both
    · rw [serving, if_neg Bool.false_ne_true]
      rcases m with _ | _ | _ | _ | _ | _ | m | _ | _
      case step => cases m <;> exact ih _ h
      case oracle => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      case hash => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      all_goals exact ih _ h
    · rw [serving, if_pos rfl]
      have e : (strip true (.ask (.inr m) f)).serve (Whole.relay (corrupt c) mac key) Bk =
          Whole.relay (corrupt c) mac key m Bk >>= fun r => (strip true (f r.1)).serve (Whole.relay (corrupt c) mac key) r.2 := rfl
      rw [e] at h
      exact calls_right _ h fun r j x => ih r.1 x
/-- The second stage as an adversary of the game with real batches. -/
def stripped (p : Second B Output) : Whole.Adversary Output := ⟨Unit, fun _ => pure (0, 0, ()), fun _ => strip both p⟩
theorem batch_calls (A : Adversary B) {n} (h : ∀ x key both,
    ((Whole.toWire (corrupt c) mac (stripped both (A.rest x key both))).rest ((), key)).Calls w n) :
    (toBound c mac A).BatchCalls w n := fun x key both => by
  simp only [toBound, second_eq]
  exact (calls_second mac _ key both _ (h x.2.1 key both).of_map).map

theorem counted : Counted := fun B c mac A n₁ n d r m b o h => by
  have k x key both := Whole.counts (corrupt c) mac (stripped both (A.rest x key both)) m b o fun _ =>
    ⟨calls_strip both (h.batches x key both).1, calls_strip both (h.batches x key both).2.1, calls_strip both (h.batches x key both).2.2⟩
  refine ⟨⟨.map ((Prog.Calls.serve (k := 1) (fun x N => (Pays.relay (c := c) (u := (· matches .start _)) ⟨fun _ => le_rfl,
      fun _ _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩ _ x N).mono (one_mul _).ge) h.starts []).mono (one_mul _).le), ?_⟩,
    ⟨?_, ?_⟩, ⟨batch_calls mac A fun x key both => ((k x key both).2.1 _).1,
      batch_calls mac A fun x key both => ((k x key both).2.1 _).2⟩, ?_, batch_calls mac A fun x key both => (k x key both).1 _⟩
  · refine Pays.keys mac (u := (· matches .start _)) ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩ A
      fun key both => (h.keys key both).1.of_le ?_
    rintro ((_ | _ | _ | _) | _) e <;> first | exact e | cases e
  · refine Pays.keys mac (u := (· matches .deliver ..)) ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩ A
      fun key both => (h.keys key both).2.1.of_le ?_
    rintro ((_ | _ | _ | _) | _) e <;> first | exact e | cases e
  · refine Pays.keys mac (u := (· matches .oracle _)) ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩ A
      fun key both => (h.keys key both).2.2.of_le ?_
    rintro ((_ | _ | _ | _) | _) e <;> first | exact e | cases e
  · have v x key both := (k x key both).2.2 ((), key)
    exact ⟨batch_calls mac A fun x key both => (v x key both).1, batch_calls mac A fun x key both => (v x key both).2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.1, batch_calls mac A fun x key both => (v x key both).2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.1, batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.2.2⟩

end Refine.Nunatak.Joined.Bound
