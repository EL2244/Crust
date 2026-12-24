import Graupel.Proof.OneMore.LowDrop
import Graupel.Proof.Strong.Plan
open Common Common.Hop Graupel.OneMore Graupel.Proof.Hops Graupel.Proof.Sign.Low Graupel.Proof.Signer
/-! # Graupel: the notes of the layer guard as a function of calls and replies, and what the layer costs -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage
open Graupel.Proof.Games
open Graupel.OneMore (Tally guard guarding askHash askTop Guarded)
open Common (Layer Nothing Gains onBelow)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Two.Up.Held (Ask)
theorem ranked_eq : rankedPoints = points row := rfl
attribute [local irreducible] least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {δ X : Type} (C : Caps) (v : Bytes → Out) (pk : PK)

/-! ## The notes -/
/-- The point that a moment with the content m picks, if it shows w. -/
def pickPoint (y : Up.Moment) (m : Bytes) (w : Vec 6 Fq) : Option Bytes :=
  let p := points row pk.A (muOf v pk m) (roundTo 14 (w + y.uo) + y.sh)
  (firstGood (ballsOf v fun j => v (p j))).map p
/-- The notes after a call, if the hash answers by v. -/
def nextSum : (x : Up.Sums.Call) → x.Reply E → Tally → Tally
  | .moment y, some w, s => if s.count < C.tries then y.m.elim s fun m =>
      { s with count := s.count + 1, picks := update s.picks y.τ (pickPoint v pk y m w) } else s
  | .close τ _, some _, s => { s with locked := τ :: s.locked }
  | _, _, s => s
def nextAsk : (x : Ask S) → x.Reply → Tally → Tally | .sum x .., r, s => nextSum C v pk x r s | _, _, s => s
variable {v}
theorem yields_guarding {ev : Guarded S δ → X} (y : ∀ b, Yields ev (askHash b) (v b)) (s : Tally) (x : Ask S) (r : x.Reply) :
    Yields ev (guarding C pk s x r) (nextAsk C v pk x r s) := by
  rcases x with _ | ⟨_ | _ | x | _ | _, _, _⟩ | _ | _ <;> try exact .pure _
  · rcases r with _ | r
    · exact .pure _
    simp only [guarding, nextAsk, nextSum, ranked_eq]
    split_ifs
    swap; · exact .pure _
    cases x.m with
    | none => exact .pure _
    | some m =>
      exact (yields_digest y pk m).bind ((Yields.each fun j => y (points row pk.A (muOf v pk m) (roundTo 14 (r + x.uo) + x.sh) j)).bind
        ((yields_balls y _).bind (.pure _)))
  · cases r <;> exact .pure _
variable {pk} in
/-- No closed attempt picked the point of what the layer lets through. -/
theorem free_guard {A} {i : Two.Up.Given S} (key : pk = ⟨i.1.rho, A, high i.1.T⟩) (B) :
    Stays (trueAsk v i.1.rho A) (nextAsk C v pk) (Free v pk) ((OneMore.guard C S).run B i) .start := by
  have hash (δ : Type) (P : δ → Tally → Prop) (t y) :
      Yields (Stays (sideOk (trueAsk v i.1.rho A)) (sideNote (nextAsk C v pk)) P · t) (askHash (S := S) y) (v y) := fun k =>
    propext ⟨fun h => h (v y) rfl, fun h r (u : r = v y) => u ▸ h⟩
  refine Stays.run (ok := fun _ _ => True) (note := fun _ _ (u : Unit) => u) (P := fun _ _ => True) (m₀ := ()) (OneMore.guard C S)
    (fun _ s n => s = (pk, n)) (fun M e => ?_) ?_ ?_
  · obtain rfl : M = A := e rfl
    exact ⟨(gives_all (B i) fun _ => trivial).stays (), by rw [key]; rfl⟩
  · rintro x _ _ n rfl
    exact fun r _ => (yields_guarding C pk (hash _ _ _) n x r _).mpr ⟨trivial, rfl⟩
  · rintro (_ | y) _ _ n - rfl
    · exact nofun
    refine (yields_recompute (hash _ _ n) pk y.1 y.2 _).mpr fun f hf => ?_
    dsimp only at hf
    split_ifs at hf with c
    · cases hf; exact c
    · cases hf

/-! ## Counts -/
variable {c : Ask S ⊕ Empty → Bool} {d e : ℕ}
theorem calls_digest' (h : ∀ y, Law.Calls c (askHash y) d) (pk m) : Law.Calls c (digest (askHash (S := S)) pk m) (2 * d) :=
  calls_le (h _) (fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _) (by omega)
theorem calls_guarding (h : ∀ y, Law.Calls c (askHash y) d) (s x r) : Law.Calls c (guarding (S := S) C pk s x r) (34 * d) := by
  unfold guarding
  split
  · refine calls_ite ?_ (calls_pure _)
    next y _ _ w => cases y.m; exacts [calls_pure _, calls_le (m := 32 * d) (calls_digest' h ..) (fun _ => calls_le (m := 16 * d)
      (calls_each fun _ => h _) (fun _ => calls_le (m := 0) (calls_each fun _ => Law.calls_map.2 (h _)) (fun _ => calls_pure _)
        le_rfl) (by omega)) (by omega)]
  all_goals exact calls_pure _
theorem calls_guard_last (h : ∀ y, Law.Calls c (askHash y) d) (o s) : Law.Calls c ((OneMore.guard C S).last o s) (3 * d) := by
  cases o
  · exact calls_pure _
  · exact Law.calls_map.2 (calls_le (m := d) (calls_digest' h ..) (fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _) (by omega))
theorem guard_profile : (OneMore.guard C S).Profile Ask.isOra Ask.isOra id := fun x s hx => by
  rcases x with _ | ⟨z | _ | _ | _ | _, a, b⟩ | _ | _ <;> try cases hx
  exact ⟨call (Sum.inl (Ask.sum (.ora z) a b)), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
/-- The profile of the layer, its own calls of oracles in each step, and its messages in each step. -/
theorem guard_counts : (OneMore.guard C S).Profile Ask.isOra Ask.isOra id ∧
    (OneMore.guard C S).Steps Ask.isOra (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 34 ∧
    (OneMore.guard C S).Steps Ask.isOra (onBelow (!Ask.isOra ·)) (fun _ => True) 1 :=
  ⟨guard_profile C, Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_mono (calls_one _) (by decide)))
    (fun x s hx => calls_add (n := 0) (m := 34 * 1) (calls_call _ (by show x.isOra.toNat ≤ 0; simp [hx])) fun r =>
      Law.calls_map.2 (calls_guarding C _ (fun _ => calls_one _) ..))
    (fun o s => Law.calls_mono (calls_guard_last C (d := 1) (fun _ => calls_one _) o s) (by decide)),
  Up.steps_of (fun _ => Law.calls_map.2 (calls_one _))
    (fun x s _ => calls_add (n := 1) (m := 34 * 0) (calls_one _) fun r =>
      Law.calls_map.2 (calls_guarding C _ (fun _ => calls_call _ le_rfl) ..))
    fun o s => Law.calls_mono (calls_guard_last C (d := 0) (fun _ => calls_call _ le_rfl) o s) (by decide)⟩
theorem spends_leaving {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {P : α → Prop} {P' : α → ℕ → Prop}
    (h : Law.Calls c p k) (l : Leaves P p) (le : k ≤ n) (h' : ∀ a m, P a → n - k ≤ m → P' a m) : Law.Spends c p n P' := by
  induction p generalizing k n with
  | ret a => exact h' a n l (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b) le h'
  | ask x f ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right le _) fun a m u e =>
      h' a m u (by have := h.1; omega)⟩
theorem leaves_three {Q α β γ : Type} {R : Q → Type} {P : δ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {g : α → β → Prog Q R γ}
    {h : α → β → γ → δ} (u : ∀ a b c, P (h a b c)) : Leaves P (p >>= fun a => f a >>= fun b => g a b >>= fun c => pure (h a b c)) :=
  leaves_bind (leaves_true _) fun a _ => leaves_bind (leaves_true _) fun b _ => leaves_bind (leaves_true _) fun c _ => u a b c
theorem guard_spends (x : Ask S) (s n) (hx : ¬ x.isOra) (l : left C 3 s ≤ n) :
    Law.Spends (onBelow Ask.isOra) ((OneMore.guard C S).host x s) n fun r m => left C 3 r.2 ≤ m := by
  have zero : (onBelow (Z := Empty) Ask.isOra (Sum.inl x)).toNat = 0 := by simp [hx]
  refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) (calls_call _ zero.le) (Nat.zero_le _) fun r m lm => Law.spends_map.2 ?_)
  replace l : left C 3 s ≤ m := l.trans lm
  rcases x with _ | ⟨_ | _ | x | _ | _, a, b⟩ | _ | _ <;> try exact l
  · rcases r with _ | r
    · exact l
    by_cases lt : s.2.count < C.tries
    swap; · simp only [guarding, if_neg lt]; exact l
    have all := calls_guarding (S := S) C s.1 (c := onBelow Ask.isOra) (d := 1) (fun _ => calls_one _) s.2 (.sum (.moment x) a b) (some r)
    cases e : x.m with
    | none => simp only [guarding, if_pos lt, e, Option.elim]; exact l
    | some b' =>
      have few : Leaves (fun t : Tally => t.count = s.2.count + 1) (guarding (S := S) C s.1 s.2 (.sum (.moment x) a b) (some r)) := by
        simp only [guarding, if_pos lt, e, Option.elim]
        with_reducible refine leaves_three fun _ _ _ => ?_
        rfl
      exact spends_leaving all few (by unfold left at l; omega) fun t k h u => by
        show left C 3 (s.1, t) ≤ k
        simp only [left] at l ⊢; omega
  · cases r <;> exact l
end Graupel.Proof.Sign.Low
theorem Graupel.Marked.guards : Graupel.Marked.Guards := fun C E S B v M n room b sends => by
  open Graupel.Proof.Sign.Low Graupel.Proof.Hops.Tool Common in
  have pass := tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (guard_profile (S := S) C)
  refine ⟨pass.1 ⟨(⟨0, 0, 0⟩, .start)⟩ B v n (Proof.Sign.SetAt.own_of _ _ _ (left C 3) _ (fun i => ?_)
    (fun x s k => guard_spends C x s k) (fun o s => Law.calls_mono (calls_guard_last C (d := 1) (fun _ => calls_one _) o s)
      (Nat.le_add_left ..)) B) b,
    pass.2.1 B M ((tools.owns _ _ _ _ _ _ _ _ _ _ _ B M sends).2.1 (fun _ m => m) _ ⟨fun i => ?_, fun x s m h => ?_, fun o s m =>
      Law.calls_mono (calls_guard_last C (d := 0) (fun _ => calls_call _ le_rfl) o s) (Nat.zero_le _)⟩)⟩
  · refine Law.spends_map.2 (Law.spends_of_calls (k := 1) (calls_one _) (by omega) fun _ m l => ?_)
    show (C.tries - 0) * 34 + 3 ≤ m
    omega
  · exact Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_call _ le_rfl) (Nat.zero_le _) fun _ m l => by omega)
  · exact Law.spends_of_calls (k := 1 + 34 * 0) (calls_add (calls_one _) fun r =>
      Law.calls_map.2 (calls_guarding C _ (fun _ => calls_call _ le_rfl) ..)) (by omega) fun _ _ l => by omega
