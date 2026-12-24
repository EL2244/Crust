import Quantum.Proof.BuiltOwn
import Rime.Estimates.Proof.Rest
import Rime.Estimates.Repair.Proof.Costs.AskSpec
import Rime.Estimates.Repair.Proof.Costs.AskUp
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {α : Type} {κ : ℕ → Bool} (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
def usesF (κ : ℕ → Bool) : Ora T ⊕ Cell G → Bool | .inr (.own _ u) | .inr (.both _ _ u) => κ (purpose u) | _ => false
theorem no_must (b : Prop) : Few (usesF κ) 0 (must b : Act T Unit) := few_ite (fun _ => trivial) fun _ => trivial
theorem no_got (o : Option α) : Few (usesF κ) 0 (got o : Act T α) := trivial
theorem no_base (z : Ora T) : Few (usesF κ) 0 (up (base z)) := few_lift (calls_call _ le_rfl)
theorem no_sample (q : PMF α) : Few (usesF κ) 0 (up (sample q) : Act T α) := few_lift (calls_sample _)
theorem no_cell {c : Cell G} (h : usesF (T := T) κ (.inr c) = false) : Few (usesF κ) 0 (up (cell (T := T) c)) :=
  few_lift (calls_call _ (by rw [h]; exact le_rfl))
theorem one_cell (c : Cell G) : Few (usesF κ) (usesF (T := T) κ (.inr c)).toNat (up (cell (T := T) c)) := few_lift (calls_call _ le_rfl)
theorem no_each {n : ℕ} {f : Fin n → Low T α} (h : ∀ j, Law.Calls (usesF κ) (f j) 0) : Few (usesF κ) 0 (up (each n f)) :=
  few_lift (by simpa using calls_each h)
theorem no_plain (st : Stem G) (x : List Key) : Law.Calls (usesF κ) (st.plain (T := T) x) 0 := by
  cases st <;> exact calls_call _ le_rfl
theorem no_hid' (st : Stem G) (x : List Key) : Law.Calls (usesF κ) (readHid lv s st x) 0 := by
  unfold readHid; split
  · exact calls_call _ le_rfl
  · exact no_plain ..
theorem no_image (V j x) : Law.Calls (usesF κ) (readImage (T := T) lv V j x) 0 := by
  unfold readImage; split
  exacts [calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => trivial,
    calls_call _ le_rfl]
theorem no_read (x : Point G) : Law.Calls (usesF κ) (Still.Keygen.read ld lv s x) 0 := by
  unfold Still.Keygen.read
  repeat' first
    | exact no_image .. | exact no_hid' .. | exact calls_call _ le_rfl | trivial
    | refine calls_add (n := 0) (m := 0) (by simpa using calls_each (n := 0) fun _ => by split <;> first | trivial | exact calls_call _ le_rfl) fun _ => ?_
    | split | dsimp only
theorem no_ask' (z : Ora T) : Law.Calls (usesF κ) (ask ld lv s z) 0 := by
  unfold ask; split
  · exact no_read ..
  · split <;> first | trivial | exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
theorem no_ask (z : Ora T) : Few (usesF κ) 0 (up (ask ld lv s z)) := few_lift (no_ask' ..)
theorem no_hash (x : Point G) : Few (usesF κ) 0 (Still.Keygen.hash ld lv s x) := few_lift (no_read ..)
theorem no_draw (m V x) : Few (usesF κ) 0 (drawOf lv s m V x) := by
  unfold drawOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_deal (m x) : Few (usesF κ) 0 (dealOf lv s m x) := by
  unfold dealOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_draw ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_star (a) : Few (usesF κ) 0 (starOf s a) := by
  unfold starOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_kem (m) : Few (usesF κ) 0 (kemOf lv s m) := by
  unfold kemOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_draw ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_coin : Few (usesF κ) 0 (coinOf lv s) := by
  unfold coinOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_deal ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_si (V) : Few (usesF κ) 0 (siOf ld lv s V) := by
  unfold siOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_deal .. | exact no_star ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem no_lead (C) : Few (usesF κ) 0 (leadOf s C) := few_then (no_got _) fun _ => no_star ..
theorem no_seeds (l m rest) : Few (usesF κ) 0 (seedsOf C' lv s l m rest) :=
  few_mapM fun _ => few_ite (fun _ => no_deal ..) fun _ => zero_pure _
theorem no_hidAt (st m rest) : Few (usesF κ) 0 (hidAt C' lv s st m rest) := by
  unfold hidAt; split
  · exact few_then (no_must _) fun _ => no_cell rfl
  · exact few_then (no_seeds ..) fun _ => few_lift (no_plain ..)
theorem no_key (a j) : Few (usesF κ) 0 (Still.Keygen.keyOf C' lv s a j) := by
  unfold Still.Keygen.keyOf
  exact few_then (no_got _) fun _ => few_then (no_got _) fun _ => no_hidAt ..
theorem no_settled : Few (usesF κ) 0 (settled s) := no_must _
theorem no_pair (a j V i) : Few (usesF κ) 0 (pairOf lv s a j V i) := by
  unfold pairOf
  apply Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem one_own (a u) : Few (usesF κ) (κ (purpose u)).toNat (ownF C' lv s a u) :=
  few_ite (fun _ => few_then (few_discard (no_star ..)) fun _ => one_cell _) fun _ => (few_map (no_key ..)).mono (Nat.zero_le _)
theorem one_both (a j u) : Few (usesF κ) (κ (purpose u)).toNat (bothF C' lv s a j u) :=
  few_then (no_must _) fun _ => few_ite (fun _ => few_then (few_discard (no_star ..)) fun _ => one_cell _) fun _ =>
    (few_map (no_key ..)).mono (Nat.zero_le _)
theorem no_tries (key sid) (l used) : Few (usesF κ) 0 (triesOf (T := T) C' key sid l used) := by
  induction l generalizing used with
  | nil => trivial
  | cons r l ih =>
    refine few_then (no_base _) fun _ => few_then (no_must _) fun _ => ?_
    split
    exacts [trivial, few_ite (fun _ => trivial) fun _ => ih _]
def isRequest : Keygen.Op T → Bool | .request .. => true | _ => false
def isName : Keygen.Op T → Bool | .name .. => true | _ => false
theorem act_uses (x : Keygen.Op T) (h : isRequest x = false) (h' : isName x = false) : Few (usesF κ) 0 (act C' ld lv s x) := by
  cases x
  case request => cases h
  case name => cases h'
  all_goals
    simp only [act]
    repeat' first
      | with_reducible first
        | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
        | exact no_hash .. | exact no_ask .. | exact no_draw .. | exact no_deal .. | exact no_star .. | exact no_kem ..
        | exact no_coin .. | exact no_key .. | exact no_si .. | exact no_pair .. | exact no_lead .. | exact no_seeds ..
        | exact no_hidAt .. | exact no_settled .. | exact no_tries .. | refine no_each fun _ => ?_
        | refine few_then ?_ fun _ => ?_ | refine few_map ?_
        | refine few_discard ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine Shape.calls_map ?_ | exact no_read .. | exact calls_pure _
      | exact no_cell rfl | exact calls_call _ le_rfl | dsimp only | split
def isStar : Keygen.Op T → Bool | .star _ => true | _ => false
def isTries : Keygen.Op T → Bool | .tries => true | _ => false
def Frame (x : Keygen.Op T) (s s' : Box' T) : Prop := (isStar x ∨ s'.star = s.star) ∧ (isRequest x ∨ s'.log = s.log ∧ s'.links = s.links) ∧
  (isTries x ∨ s'.piece = s.piece) ∧ (isName x ∨ s'.group = s.group)
theorem act_frame (x : Keygen.Op T) : Gives (fun r => Frame x s r.2) (act C' ld lv s x) := by
  cases x
  case deal m x =>
    simp only [act]
    refine gives_must fun _ => ?_
    repeat' split
    all_goals first
      | exact gives_bind (P := fun s' : Box' T => Frame (.deal m _) s s') (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩) fun _ u => gives_map fun _ => u
      | exact gives_bind (P := fun s' : Box' T => Frame (.deal m _) s s') (gives_pure ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩) fun _ u => gives_map fun _ => u
      | exact gives_sure (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩)
      | exact gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩ | exact ⟨.inl rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inr rfl⟩
      | exact ⟨.inr rfl, .inl rfl, .inr rfl, .inr rfl⟩ | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inl rfl, .inr rfl⟩
      | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl, .inl rfl⟩
end Rime.Estimates.Repair.Costs
