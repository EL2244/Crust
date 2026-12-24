import Refine.GyreHelpedBatch.Proof.Play.Costs
/-! # What the simulator draws -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

open _root_.GyreHelped.Engine.Lazy (Cost)
abbrev Z0 : Move c.p lock → ℕ := fun _ => 0
theorem cmv {α : Type} {mv : Move c.p lock} {f : mv.Reply → Moves c α} (h : ∀ r, Cost Z0 (f r) 0) : Cost Z0 (move mv >>= f) 0 :=
  Cost.free (Cost.call mv le_rfl) h
variable (n : ℕ) (e : Entry c) (k : Book c) (b : Bytes)
theorem taken0 (v) : Cost Z0 (e.taken O key n v) 0 := cmv fun _ => trivial
theorem hear0 : Cost Z0 (hear O key n e k b) 0 := by
  unfold hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact (taken0 O key n _ _).map _
    | exact cmv fun _ => trivial
    | exact cmv fun _ => (taken0 O key n _ _).map _
theorem speak0 : Cost Z0 (speak O key n e) 0 := by
  unfold speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact cmv fun _ => trivial
    | exact cmv fun _ => by split <;> first | trivial | exact cmv fun _ => trivial
theorem toss0 : Cost Z0 (toss O key n e) 0 := by
  unfold toss
  split
  · exact cmv fun _ => cmv fun _ => trivial
  · trivial
theorem round0 : Cost Z0 (round O key n e k b) 0 := by
  have send (e' : Entry c) {f : _ → Moves c (Except Abort Bytes × Hint c × Book c)} (hf : ∀ r, Cost Z0 (f r) 0) :
      Cost Z0 (speak O key n e' >>= f) 0 := Cost.free (speak0 O key n e') hf
  unfold round
  dsimp only
  split
  · trivial
  · split
    · trivial
    split
    · trivial
    exact cmv fun _ => send _ fun r => by split <;> trivial
  · refine Cost.free (hear0 O key n e k b) fun r => ?_
    split
    · exact Cost.free (toss0 O key n _) fun _ => send _ fun r => by split <;> trivial
    · trivial
  · trivial
  · trivial
theorem party0 {γ : Type} {x : Option γ} {fits} {f : γ → Moves c _} (h : ∀ x, Cost Z0 (f x) 0) : Cost Z0 (toParty k x fits f) 0 := by
  unfold toParty
  split
  · split
    · exact h _
    · trivial
  · trivial
/-- The reduction's moves draw nothing. -/
theorem shim0 (a : Ask c) : Cost Z0 (shim O key a k) 0 := by
  cases a with
  | model mv =>
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact cmv fun _ => trivial | exact free.elim
  | start j r t => exact cmv fun _ => by split <;> (try split) <;> trivial
  | round n b => exact party0 k fun e => round0 O key n e k b
  | handOff n b =>
      refine party0 k fun e => ?_
      unfold handOff
      dsimp only
      split <;> (try split) <;> (try split) <;> first | trivial | exact cmv fun _ => trivial
  | enrol i r =>
    simp only [shim]
    split
    · trivial
    split
    · split
      · exact Cost.free ((Cost.call _ le_rfl).map _) (fun _ => trivial)
      · trivial
    · trivial
  | nonce i r =>
      refine party0 k fun z => ?_
      split
      · trivial
      · exact cmv fun _ => by split <;> trivial
  | take i r b =>
      refine party0 k fun z => ?_
      split
      · unfold take
        dsimp only
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          first | trivial | exact cmv fun _ => trivial | exact cmv fun _ => by split <;> trivial
      · trivial
  | round1 i r msg b =>
      refine party0 k fun z => ?_
      unfold round1
      split <;> (try split) <;> (try split) <;> first | trivial | exact cmv fun _ => trivial
  | round2 i r b =>
      refine party0 k fun z => ?_
      unfold round2
      split <;> (try split) <;> first | trivial | exact cmv fun _ => trivial
  | round3 i r b =>
      refine party0 k fun z => ?_
      unfold round3
      split <;> (try split) <;> first | trivial | exact cmv fun _ => by split <;> trivial
theorem toModel_draws (B : Forger c) (d : ℕ) (h : Lazy.Draws B d) : Lazy.Draws (toModel O key B) d := by
  refine Cost.draws (w := Z0) ?_
  unfold toModel
  exact Cost.bind (m := 0) (Cost.serve (w' := Z0) (Cost.of_draws h) (fun a k => (shim0 O key k a).map _) _) fun _ => trivial
/-- Five moves for each request that is not a call of a hash. -/
theorem acts_work (B : Forger c) (a : ℕ) (h : B.Calls Ask.works a) : (toModel O key B).Calls Lazy.acts (5 * a) := by
  refine Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (k := 5) (o := Ask.works) (fun x k => Prog.Calls.map ?_) h _) (fun _ => trivial) (by omega)
  by_cases w : Ask.works x = true
  · rw [w]; exact shim_acts O key k x
  · cases x with
    | model mv =>
      obtain ⟨mv, free⟩ := mv
      cases mv <;> first | exact absurd rfl w | exact quiet_seq rfl fun _ => trivial
    | _ => exact absurd rfl w
theorem starts_le (B : Forger c) (s : ℕ) (h : B.Calls Ask.starts s) : (toModel O key B).Calls (fun mv => mv matches .start ..) s :=
  toModel_calls O key (fun a k => shim_calls' O key k (fun mv h => by cases mv <;> first | rfl | cases h) a (by
    cases a with
    | model mv => obtain ⟨mv, free⟩ := mv; cases mv <;> first | exact free.elim | exact Nat.zero_le _
    | _ => dsimp only <;> first | trivial | exact le_rfl | (intros; first | exact le_rfl | exact Nat.zero_le _))) h
theorem keys_le (B : Forger c) (s : ℕ) (h : B.Calls Ask.keys s) : (toModel O key B).Calls (fun mv => mv matches .keygen ..) s :=
  toModel_calls O key (fun a k => shim_calls' O key k (fun mv h => by cases mv <;> first | rfl | cases h) a (by
    cases a with
    | model mv => obtain ⟨mv, free⟩ := mv; cases mv <;> first | exact free.elim | exact le_rfl | exact Nat.zero_le _
    | _ => dsimp only <;> first | trivial | exact Nat.zero_le _ | (intros; exact Nat.zero_le _))) h
/-- The simulator that Unforgeable names draws a counted number of bits, free of the caps on runs and processes. -/
theorem bits (B : Forger c) {Qc QG Qb Rk E R d a s r : ℕ} (hb : Bounds B Qc QG Qb Rk E R) (hd : Lazy.Draws B d) (ha : B.Calls Ask.works a)
    (hs : B.Calls Ask.starts s) (hr : B.Calls Ask.keys r) (g n pk) :
    Lazy.Draws (Lazy.toBare H GyreHelped.expand slots g n (toModel O key B) pk)
      (d + 23 * (s * Lazy.batchSize c.M + r * Lazy.runSize c.M c.N) + 368 * (Qc + R) + 5 * a * Lazy.perMove c.M c.N slots.d) :=
  cellsCounted' c.p lock slots H GyreHelped.expand _ g n d _ _ s r le_rfl (toModel_draws O key B d hd) (bounded_of O key hb).1
    (acts_work O key B a ha) (Prog.Calls.of_le (fun mv h => by cases mv <;> first | rfl | cases h) (starts_le O key B s hs))
    (Prog.Calls.of_le (fun mv h => by cases mv <;> first | rfl | cases h) (keys_le O key B r hr)) pk
theorem costs_hold : Costs := fun c O key B _ _ _ _ _ _ h n g pk =>
  ⟨fun _ _ _ _ hd ha hs hr => bits O key B h hd ha hs hr g n pk,
    fun L => cellsAsks' c.p lock slots H GyreHelped.expand _ n _ _ _ _ L g c.ok le_rfl (bounded_of O key h) pk⟩
end Refine.GyreHelpedBatch.Play
