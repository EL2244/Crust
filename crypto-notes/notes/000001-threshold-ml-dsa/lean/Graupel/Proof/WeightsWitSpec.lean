import Graupel.Proof.WeightsSpec
noncomputable section
namespace Graupel.Proof.Weights.Wit
open Classical Function Common
open Common (Game)
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)

abbrev sized (e : ℝ) : Setup :=
  { Value := Drawn, O := Bytes, VO := fun _ => Dig, νO := fun _ => unif Dig, cap := 2 ^ 22, eps := e }
abbrev text : Setup := sized eps
abbrev thin : Setup := sized (1 / Fintype.card Drawn)
abbrev coin : Setup := { Value := Bool, O := Empty, VO := fun _ => Unit, νO := fun _ => pure (), cap := 2, eps := 1 / 2 }
def one (u : Option Dig) : Entries := ⟨[u.getD 0], by simp⟩
def two (u u' : Option Dig) : Entries := ⟨[u.getD 0, u'.getD 0], by simp⟩
variable {S : Setup}

def met (d : Dig) (A : Set S.Value) : Caller (Call.Reply S) := fun _ =>
  .ask (.moment d 0 fun _ => A) fun u => .ask (.test (d, one u)) fun _ => .ret true
def reach (d d' : Dig) (A : Set S.Value) (z : S.O) : Caller (Call.Reply S) := fun _ =>
  .ask (.moment d 0 fun _ => .univ) fun a => .ask (.moment d 0 fun _ => A) fun u => .ask (.moment d 1 fun _ => A) fun b =>
  .ask (.moment d' 0 fun _ => A) fun c => .ask (.ora (.inl z)) fun _ => .ask (.ora (.inr (d, one u))) fun y =>
  .ask (.test (d, one u)) fun y' => .ret (decide (a = none ∧ u ≠ none ∧ b = none ∧ c = none ∧ y = y'))
def earlier (d d' : Dig) : Caller (Call.Reply S) := fun _ =>
  .ask (.moment d 0 fun _ => ∅) fun u => .ask (.test (d, one u)) fun y =>
  .ask (.moment d' 0 fun _ => {y}) fun u' => .ask (.test (d', one u')) fun _ => .ret true
def guess (d u : Dig) : Caller (Call.Reply S) := fun _ =>
  .ask (.ora (.inr (d, one (some u)))) fun y => .ask (.moment d 0 fun _ => {y}) fun _ =>
  .ask (.test (d, one (some u))) fun _ => .ret true

inductive Cut | nothing | reads | early | entry | digest
inductive Wide (S : Setup)
  | ora (z : Ora S) | peek | moment (d : Dig) (i : ℕ) (bad : Cell → S.Value → Set S.Value) | test (x : Cell)
abbrev Wide.Reply : Wide S → Type | ora z => z.Ans S | peek => Option Dig | moment .. => Option Dig | test _ => S.Value
def Wide.isOra : Wide S → Bool | ora _ => true | _ => false
def Wide.isTest : Wide S → Bool | test _ => true | _ => false
structure Kept (S : Setup) where
  (used : List Dig) (bad : Cell → S.Value → Set S.Value) (won : Bool) (shown : Option Dig)
def Kept.Opens (c : Cut) (s : Kept S) (d : Dig) (bad : Cell → S.Value → Set S.Value) : Prop :=
  (c = .digest ∨ d ∉ s.used) ∧ s.used.length < S.cap ∧ (∀ y, Rare S (bad · y)) ∧ (c = .reads ∨ ∀ x y y', bad x y = bad x y')
def Kept.after (c : Cut) (s : Kept S) (d : Dig) (i : ℕ) (bad : Cell → S.Value → Set S.Value) (u : Dig) : Kept S :=
  ⟨d :: s.used, fun x y => if Holds d i u x ∨ c = .entry ∧ x.1 = d then s.bad x y ∪ bad x y else s.bad x y, s.won, none⟩
def cutServe (c : Cut) : (x : Wide S) → Kept S → X S (x.Reply × Kept S)
  | .ora z, s => (·, s) <$> call z
  | .peek, s => if c = .early then (fun u => (some u, { s with shown := some u })) <$> sample (unif Dig) else pure (none, s)
  | .moment d i bad, s => if s.Opens c d bad then
      (fun u => (some (s.shown.getD u), s.after c d i bad (s.shown.getD u))) <$> sample (unif Dig) else pure (none, s)
  | .test x, s => (fun y => (y, { s with won := s.won || decide (y ∈ s.bad x y) })) <$> call (Sum.inr x)
def cut (c : Cut) (S : Setup) : Game Unit (Wide.Reply (S := S)) Bool :=
  Hop.box (Ora.law S) ⟨[], fun _ _ => ∅, false, none⟩ (cutServe c) (·.won)
def narrow : (x : Wide S) → Prog (Call S) (Call.Reply S) x.Reply
  | .ora z => call (Call.ora z)
  | .peek => pure none
  | .moment d i bad => if ∀ x y y', bad x y = bad x y' then call (Call.moment d i fun x => bad x (Classical.arbitrary _))
      else pure none
  | .test x => call (Call.test x)
def reads (d : Dig) : Caller (Wide.Reply (S := S)) := fun _ =>
  .ask (.moment d 0 fun _ y => {y}) fun u => .ask (.test (d, one u)) fun _ => .ret true
def early (d : Dig) : Caller (Wide.Reply (S := S)) := fun _ =>
  .ask .peek fun u => .ask (.ora (.inr (d, one u))) fun y => .ask (.moment d 0 fun _ _ => {y}) fun _ =>
  .ask (.test (d, one u)) fun _ => .ret true
def entry (d : Dig) : Caller (Wide.Reply (S := S)) := fun _ =>
  .ask (.ora (.inr (d, one none))) fun y => .ask (.moment d 0 fun _ _ => {y}) fun _ =>
  .ask (.test (d, one none)) fun _ => .ret true
def twice (d : Dig) : Caller (Wide.Reply (S := coin)) := fun _ =>
  .ask (.moment d 0 fun _ _ => {true}) fun u => .ask (.moment d 1 fun _ _ => {false}) fun u' =>
  .ask (.test (d, two u u')) fun _ => .ret true

def share (A : Set S.Value) : ℝ := (chance (unif S.Value) (· ∈ A)).toReal
def Met : Prop := ∀ (S : Setup) d (A : Set S.Value), 0 < S.cap → share A ≤ S.eps →
  Law.Calls Call.isOra (met d A ()) 0 ∧ Law.Calls Call.isTest (met d A ()) 1 ∧ (game S).chance (met d A) = share A
def Tight : Prop := ∃ A : Set text.Value, share A ≤ eps ∧ eps < share A + 1 / Fintype.card Drawn ∧ eps / 2 < share A
def Reach : Prop := ∀ (S : Setup) d d' (A : Set S.Value) z, S.cap = 1 → S.eps < 1 → share A ≤ S.eps →
  (game S).chance (reach d d' A z) = share A
def Earlier : Prop := ∀ d d', d ≠ d' → (game text).chance (earlier d d') = 1 / Fintype.card Drawn
def Guess : Prop := ∀ d u, Law.Calls Call.isOra (guess (S := thin) d u ()) 1 ∧
  Law.Calls Call.isTest (guess (S := thin) d u ()) 1 ∧ (game thin).chance (guess d u) = mass ∧ (1 + 1) * thin.eps < mass
def Slot : Prop := ∃ B : Quantum.Attacker Unit (Call coin) (Call.Reply coin) Bool, B.Caps Call.isOra 1 1 1 0 ∧
  Law.Calls Call.isTest (B.shadow ()) 1 ∧ (game coin).chance B.shadow = 3 / 4 ∧ closed 2 coin.eps 0 1 1 2 < 3 / 4
def Uncut : Prop := ∀ (S : Setup) (B : Caller (Wide.Reply (S := S))),
  (cut .nothing S).chance B = (game S).chance (fun _ => (B ()).via narrow) ∧ ∀ q n : ℕ, 0 ≤ S.eps →
    Law.Calls Wide.isOra (B ()) q → Law.Calls Wide.isTest (B ()) n →
    (cut .nothing S).chance B ≤ (q + n) * S.eps + (q + n) * S.cap * mass
def Fails (c : Cut) (S : Setup) (B : Caller (Wide.Reply (S := S))) (q n : ℕ) : Prop :=
  Law.Calls Wide.isOra (B ()) q ∧ Law.Calls Wide.isTest (B ()) n ∧ (cut c S).chance B = 1 ∧
    (q + n) * S.eps + (q + n) * S.cap * mass < 1
def Controls : Prop := ∀ d, Fails .reads text (reads d) 0 1 ∧ Fails .early text (early d) 1 1 ∧
  Fails .entry text (entry d) 1 1 ∧ Fails .digest coin (twice d) 0 1
def Witnesses : Prop := Met ∧ Tight ∧ Reach ∧ Earlier ∧ Guess ∧ Slot ∧ Uncut ∧ Controls ∧ 0 < eps
end Graupel.Proof.Weights.Wit
