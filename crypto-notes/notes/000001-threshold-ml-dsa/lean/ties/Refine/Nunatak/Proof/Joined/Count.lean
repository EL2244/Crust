import Refine.Nunatak.Statement.Joined
import Refine.Nunatak.Proof.Whole.Count
import Refine.Nunatak.Proof.Keygen.Game.Counted
/-! # The counts of the forger from key generation on -/
noncomputable section
namespace Refine.Nunatak.Joined
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (BatchCall BatchReply corrupt)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Batch (Books)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {α β γ : Type} (c : Party) (mac : Mac) (key : Key) (both : Bool)
abbrev Replies (B : Keygen.Hashes) := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))
/-- The answers of the second stage. -/
def serving : (x : Run B ⊕ Whole.Move) → List Keygen.Game.Note × Books →
    Batches B (Two Run.Reply Whole.Move.Reply x × List Keygen.Game.Note × Books)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c m s.1).via fun y => call (R := Replies B) (.inl y)
  | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
      else (·, s) <$> relayAlone c m).via fun y => call (R := Replies B) (.inr y)
theorem second_eq (p : Second B Output) (N) : second c mac p N key both = p.serve (serving c mac key both) (N, Whole.noBooks) := by
  unfold second; congr 1

/-! ## The calls on runs -/

theorem no_right (o : (Runs B).O → Bool) (q : Batch.Above α) (n : ℕ) :
    (q.via fun y => call (R := Replies B) (.inr y)).Calls (Sum.elim o fun _ => false) n := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem no_left (o : BatchCall gfField etaMac (.plain H expandA) → Bool) (q : Above B α) (n : ℕ) :
    (q.via fun y => call (R := Replies B) (.inl y)).Calls (Sum.elim (fun _ => false) o) n := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem calls_left {o : (Runs B).O → Bool} {q : Above B α} {n : ℕ} (h : q.Calls o n) :
    (q.via fun y => call (R := Replies B) (.inl y)).Calls (Sum.elim o fun _ => false) n := by
  induction q generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lift {o : (Runs B).O → Bool} {p : Keygen.Game.Above B _ α} {n : ℕ} (h : p.Calls (fun y => o (.inl y)) n) :
    (lift p).Calls o n := (Prog.Calls.via (k := 1) (fun _ => (Prog.Calls.call _).mono (one_mul _).ge) h).mono (one_mul _).le
/-- A class of calls on runs, against a class of the adversary's calls. -/
structure Pays (o : (Runs B).O → Bool) (u : Run B → Bool) : Prop where
  start : ∀ ρ, (o (.inl (.inr (.start ρ)))).toNat ≤ (u (.start ρ)).toNat
  deliver : ∀ k i m h x bad honest, (o (.inl (.inr (.deliver k i m h x)))).toNat ≤ (u (.deliver k i bad honest)).toNat
  oracle : ∀ z, (o (.inl (.inl z))).toNat ≤ (u (.oracle z)).toNat
  opens : ∀ k, o (.inr k) = false
variable {c} {o : (Runs B).O → Bool} {u : Run B → Bool}
theorem calls_deliver (o : Nunatak.Whole.Bytes.ByteCall field (kem B) Engine.Exchange.padLen → Bool) (d : ℕ) (k i bad honest N)
    (one : ∀ m h x, (o (.inr (.deliver k i m h x))).toNat ≤ d) : (Keygen.Game.relay c (.deliver k i bad honest) N).Calls o d := by
  simp only [Keygen.Game.relay]
  split
  · trivial
  · split
    · trivial
    · exact .bind_le ((Prog.Calls.call _).mono (one _ _ _)) (fun r => by cases r <;> exact .pure _ 0) le_rfl
theorem Pays.relay (P : Pays o u) (m : Run B) (N) : (relay c m N).Calls o (1 * (u m).toNat) := by
  rw [one_mul]
  cases m with
  | start ρ => exact calls_lift (.bind_le ((Prog.Calls.call _).mono (P.start ρ)) (fun _ => .pure _ 0) le_rfl)
  | deliver k i bad honest => exact calls_lift (calls_deliver _ _ k i bad honest N fun m h x => P.deliver k i m h x bad honest)
  | oracle z => exact calls_lift (.map ((Prog.Calls.call _).mono (P.oracle z)))
  | opens k => exact .map (.call_zero (P.opens k) _)
theorem serve_first (p : Prog (Run B) Run.Reply α) (N Bk) :
    (p.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)).serve (serving c mac key both) (N, Bk) =
      (fun r => (r.1, r.2, Bk)) <$> (p.serve (relay c) N).via fun y => call (R := Replies B) (.inl y) := by
  induction p using Prog.induction_do generalizing N with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, map_bind, bind_map_left, ih, via_map]
  | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, serving, map_bind, bind_map_left, ih]
theorem Pays.keys (P : Pays o u) (A : Adversary B) {n} (h : ∀ key both, Prog.Calls (Sum.elim u fun _ => false) (do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both : Second B Output) n) : (toJoined c mac A).KeyCalls o n := fun key both => by
  have a := (Prog.Calls.serve (o' := Sum.elim o fun _ => false) (k := 1) (h := serving c mac key both) (fun x s => by
    cases x with
    | inl m => exact .map (calls_left (P.relay m s.1))
    | inr m => exact no_right ..) (h key both) ([], Whole.noBooks)).mono (one_mul _).le
  rw [serve_seq, serve_first, bind_map_left] at a
  simp only [toJoined, second_eq, via_map, bind_map_left]
  rw [← map_bind]
  exact a.map

/-! ## The calls of the batches -/

/-- A reply to each call on runs. -/
def Run.law : (m : Run B) → PMF m.Reply
  | .start _ => .pure ()
  | .deliver .. => .pure none
  | .oracle z => Nunatak.Engine.Keygen.Call.law z
  | .opens _ => .pure fun _ => none
/-- With no party, the oracles are called and no other call is made. -/
def idle : (m : Whole.Move) → Prog Whole.Move Whole.Move.Reply m.Reply
  | .oracle z => call (R := Whole.Move.Reply) (.oracle z)
  | .hash y => call (R := Whole.Move.Reply) (.hash y)
  | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => pure none
  | .step m => match m with | .sign .. | .signing .. | .approve .. | .cosign .. | .abandon .. | .discard .. => pure none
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
theorem calls_right {δ : Type} (φ : α → δ) {q : Batch.Above α} {f : α → Batch.Above β} {g : δ → Batches B γ} {n}
    (h : (q >>= f).Calls w n) (k : ∀ a j, (f a).Calls w j → (g (φ a)).Calls (Sum.elim (fun _ => false) w) j) :
    (((φ <$> q).via fun y => call (R := Replies B) (.inr y)) >>= g).Calls (Sum.elim (fun _ => false) w) n := by
  induction q generalizing n with
  | ret a => exact k a n h
  | draw l q ih => exact fun b => ih b (h b)
  | ask x q ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_second (p : Second B α) {n N Bk} (h : ((strip both p).serve (Whole.relay (corrupt c) mac key) Bk).Calls w n) :
    (p.serve (serving c mac key both) (N, Bk)).Calls (Sum.elim (fun _ => false) w) n := by
  induction p generalizing n N Bk with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    show (serving c mac key both x (N, Bk) >>= fun r => (k r.1).serve (serving c mac key both) r.2).Calls _ n
    rcases x with m | m
    · rw [serving, bind_map_left]
      exact .bind_le (no_left _ _ 0) (fun r => ih r.1 (h r.1)) (Nat.zero_add _).le
    cases both
    · rw [serving, if_neg Bool.false_ne_true]
      rcases m with _ | _ | _ | _ | _ | _ | m | _ | _
      case step => cases m <;> exact ih _ h
      case oracle => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      case hash => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      all_goals exact ih _ h
    · rw [serving, if_pos rfl]
      have e : (strip true (.ask (.inr m) k)).serve (Whole.relay (corrupt c) mac key) Bk =
          Whole.relay (corrupt c) mac key m Bk >>= fun r => (strip true (k r.1)).serve (Whole.relay (corrupt c) mac key) r.2 := rfl
      rw [e] at h
      exact calls_right _ h fun r j x => ih r.1 x
/-- The second stage as an adversary of the game with real batches. -/
def stripped (p : Second B Output) : Whole.Adversary Output := ⟨Unit, fun _ => pure (0, 0, ()), fun _ => strip both p⟩
theorem batch_calls (A : Adversary B) {n} (h : ∀ x key both,
    ((Whole.toWire (corrupt c) mac (stripped both (A.rest x key both))).rest ((), key)).Calls w n) :
    (toJoined c mac A).BatchCalls w n := fun x key both => by
  simp only [toJoined, second_eq]
  exact (calls_second mac key both _ (h x.1 key both).of_map).map

theorem counted : Counted := fun B c mac A n d r m b o h => by
  have k x key both := Whole.counts (corrupt c) mac (stripped both (A.rest x key both)) m b o fun _ =>
    ⟨calls_strip both (h.batches x key both).1, calls_strip both (h.batches x key both).2.1, calls_strip both (h.batches x key both).2.2⟩
  refine ⟨.map ((Prog.Calls.serve (k := 1) (Pays.relay ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ => rfl⟩)
      h.starts []).mono (one_mul _).le), ⟨?_, ?_⟩, ⟨batch_calls mac A fun x key both => ((k x key both).2.1 _).1,
      batch_calls mac A fun x key both => ((k x key both).2.1 _).2⟩, ?_, batch_calls mac A fun x key both => (k x key both).1 _⟩
  · refine Pays.keys mac (u := (· matches .deliver ..)) ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ => rfl⟩ A
      fun key both => (h.keys key both).1.of_le ?_
    rintro ((_ | _ | _ | _) | _) e <;> first | exact e | cases e
  · refine Pays.keys mac (u := (· matches .oracle _)) ⟨fun _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ => le_rfl, fun _ => rfl⟩ A
      fun key both => (h.keys key both).2.of_le ?_
    rintro ((_ | _ | _ | _) | _) e <;> first | exact e | cases e
  · have v x key both := (k x key both).2.2 ((), key)
    exact ⟨batch_calls mac A fun x key both => (v x key both).1, batch_calls mac A fun x key both => (v x key both).2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.1, batch_calls mac A fun x key both => (v x key both).2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.1, batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.2.1,
      batch_calls mac A fun x key both => (v x key both).2.2.2.2.2.2.2.2.2⟩

end Refine.Nunatak.Joined
