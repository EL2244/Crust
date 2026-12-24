import Rime.Mldsa87.Proof.Costs.AskUp
open Common.Hop Rime.Mldsa87.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shape
variable {G : Setting} {T : Signer G} {α : Type} (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
def usesF : Ora T ⊕ Cell G → Bool | .inr (.own ..) | .inr (.both ..) => true | _ => false
theorem no_must (b : Prop) : Shape.Few usesF 0 (must b : Act T Unit) := few_ite (fun _ => trivial) fun _ => trivial
theorem no_got (o : Option α) : Shape.Few usesF 0 (got o : Act T α) := trivial
theorem no_base (z : Ora T) : Shape.Few usesF 0 (up (base z)) := few_lift (calls_call _ le_rfl)
theorem no_sample (q : PMF α) : Shape.Few usesF 0 (up (sample q) : Act T α) := few_lift (calls_sample _)
theorem no_cell {c : Cell G} (h : usesF (T := T) (.inr c) = false) : Shape.Few usesF 0 (up (cell (T := T) c)) :=
  few_lift (calls_call _ (by rw [h]; exact le_rfl))
theorem one_cell (c : Cell G) : Shape.Few usesF 1 (up (cell (T := T) c)) := few_lift (calls_one _)
theorem no_each {n : ℕ} {f : Fin n → Low T α} (h : ∀ j, Law.Calls usesF (f j) 0) : Shape.Few usesF 0 (up (each n f)) :=
  few_lift (by simpa using calls_each h)
theorem no_image (V j x) : Law.Calls usesF (readImage (T := T) lv V j x) 0 := by
  unfold readImage; split
  exacts [calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => trivial,
    calls_call _ le_rfl]
theorem no_read (x : Point G) : Law.Calls usesF (Keygen.read C' ld lv s x) 0 := by
  unfold Keygen.read
  repeat' first
    | exact no_image .. | exact calls_call _ le_rfl | trivial
    | refine calls_add (n := 0) (m := 0) (by simpa using calls_each (n := 0) fun _ => by split <;> first | trivial | exact calls_call _ le_rfl) fun _ => ?_
    | split | dsimp only
theorem no_ask' (z : Ora T) : Law.Calls usesF (ask C' ld lv s z) 0 := by
  unfold Keygen.ask; split
  · exact no_read ..
  · split <;> first | trivial | exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
theorem no_ask (z : Ora T) : Shape.Few usesF 0 (up (ask C' ld lv s z)) := few_lift (no_ask' ..)
theorem no_hash (x : Point G) : Shape.Few usesF 0 (Keygen.hash C' ld lv s x) := few_lift (no_read ..)
theorem no_draw (m V x) : Shape.Few usesF 0 (drawOf lv s m V x) := by
  unfold drawOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_deal (m x) : Shape.Few usesF 0 (dealOf lv s m x) := by
  unfold dealOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_draw ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_star (a) : Shape.Few usesF 0 (starOf s a) := by
  unfold starOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_kem (m) : Shape.Few usesF 0 (kemOf lv s m) := by
  unfold kemOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_draw ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_coin  : Shape.Few usesF 0 (coinOf lv s) := by
  unfold coinOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_deal ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_root (a) : Shape.Few usesF 0 (rootOf lv s a) := by
  unfold rootOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_deal .. | exact no_star ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_key (a) : Shape.Few usesF 0 (keyOf lv s a) := by
  unfold keyOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_root .. | exact no_star ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_si (V) : Shape.Few usesF 0 (siOf ld lv s V) := by
  unfold siOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_deal .. | exact no_star ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_pair (a j V i) : Shape.Few usesF 0 (pairOf lv s a j V i) := by
  unfold pairOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_pairKey (a j) : Shape.Few usesF 0 (pairKeyOf lv s a j) := by
  unfold pairKeyOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_pair ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem one_own (a u) : Shape.Few usesF 1 (ownF lv s a u) := by
  unfold ownF; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_key .. | exact no_star .. | exact one_cell _
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem one_both (a j u) : Shape.Few usesF 1 (bothF lv s a j u) := by
  unfold bothF; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact no_pairKey .. | exact one_cell _
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem one_kid (a) : Shape.Few usesF 1 (kidOf lv s a) := by
  unfold kidOf; apply Shape.Few.mono
  · repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
      | exact one_own ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_list | exact le_rfl
    | exact no_cell rfl | exact (zero_pure _).mono (Nat.zero_le _) | exact zero_fail.mono (Nat.zero_le _) | intro _ | dsimp only | split
  simp
theorem no_tries (key sid) (l used) : Shape.Few usesF 0 (triesOf (T := T) C' key sid l used) := by
  induction l generalizing used with
  | nil => trivial
  | cons r l ih =>
    refine few_then (no_base _) fun _ => few_then (no_must _) fun _ => ?_
    split
    exacts [trivial, few_ite (fun _ => trivial) fun _ => ih _]
def keyIds : Keygen.Op T → Bool | .kid _ | .ids .. | .guessKid .. => true | _ => false
def isRequest : Keygen.Op T → Bool | .request .. => true | _ => false
theorem act_uses (x : Keygen.Op T) (h : isRequest x = false) : Shape.Few usesF (keyIds x).toNat (act C' ld lv s x) := by
  cases x
  case request => cases h
  case kid => exact few_first (one_kid ..) fun _ => trivial
  case ids => exact few_then (no_must _) fun _ => few_then (no_got _) fun _ => few_then (no_base _) fun _ => few_map (one_both ..)
  case guessKid => exact few_then (no_must _) fun _ => few_first (one_kid ..) fun _ => few_then (no_must _) fun _ => trivial
  all_goals
    show Shape.Few usesF 0 _
    simp only [act]
    repeat' first
      | with_reducible first
        | exact zero_pure _ | exact zero_fail | exact no_must _ | exact no_got _ | exact no_base _ | exact no_sample _
        | exact no_hash .. | exact no_ask .. | exact no_draw .. | exact no_deal .. | exact no_star .. | exact no_kem ..
        | exact no_coin .. | exact no_root .. | exact no_key .. | exact no_si .. | exact no_pair .. | exact no_pairKey ..
        | exact no_tries .. | refine no_each fun _ => ?_ | refine few_then ?_ fun _ => ?_ | refine few_map ?_
        | refine few_discard ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine Shape.calls_map ?_ | exact no_read .. | exact calls_pure _
      | exact no_cell rfl | exact calls_call _ le_rfl | dsimp only | split
def isStar : Keygen.Op T → Bool | .star _ => true | _ => false
def isTries : Keygen.Op T → Bool | .tries => true | _ => false
def Frame (x : Keygen.Op T) (s s' : Box' T) : Prop := (isStar x ∨ s'.star = s.star) ∧ (isRequest x ∨ s'.log = s.log ∧ s'.links = s.links) ∧
  (isTries x ∨ s'.piece = s.piece)
theorem act_frame (x : Keygen.Op T) : Gives (fun r => Frame x s r.2) (act C' ld lv s x) := by
  cases x
  case deal m x =>
    unfold act
    refine gives_must fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact gives_bind (P := Frame (.deal m x) s) (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩) fun _ u => gives_map fun _ => u
      | exact gives_sure (gives_map fun _ => ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩)
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩ | exact ⟨.inl rfl, .inr ⟨rfl, rfl⟩, .inr rfl⟩
      | exact ⟨.inr rfl, .inl rfl, .inr rfl⟩ | exact ⟨.inr rfl, .inr ⟨rfl, rfl⟩, .inl rfl⟩
end Rime.Mldsa87.Costs
