import Ml87.Glaze.Centred.Game.Proof.Pool.PrivateCount
import Ml87.Glaze.Joined.Proof.Pool.Flat
-- A copy of `Glaze.Joined.Proof.Pool.PrivateCount` at the constants of ML-DSA-87.
/-! # The calls that name a key are paid for -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Pads
open Common hiding Vec
open Common.Threshold Classical Function
open Glaze.Game.Hybrid (Paid)
open Glaze.Game.Hybrid.Pads (free_bind free_each free_elim paid_of_calls paid_serve)
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-- The calls that read a table at a key. -/
def names {X : Type} : X ⊕ Rest Γ → Bool
  | .inr (.inl (.ora (.mask ..))) | .inr (.inl (.pub _)) | .inr (.inl (.mask ..)) => true
  | _ => false

theorem free_members {Q α : Type} {R : Q → Type} {o : Q → Bool} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (hf : ∀ i, (f i).Calls o 0) : (forMembers S d f).Calls o 0 := free_each fun i => .ite (hf i) (.pure _ _)
theorem free_coin (x : CoinOp Γ) : (coin x).Calls names 0 := .call_zero rfl _
theorem free_sec (x : SecOp Γ) : (sec x).Calls names 0 := .call_zero rfl _
theorem free_toss (x : TossOp Γ) : (toss x).Calls names 0 := .call_zero rfl _
theorem free_posting (c x) (s : Up Γ) : (posting ν C c x s).Calls names 0 := .map (.sample _ _)
theorem free_claim (p : Round Γ) (x) : (p.claim oracle x).Calls names 0 :=
  free_bind (free_toss _) fun _ => free_bind (free_toss _) fun _ => free_bind (free_toss _) fun _ => .pure _ _
theorem free_completing (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) : (completing C tr id p s).Calls names 0 := by
  refine free_bind (free_sec _) fun seen => ?_
  split
  · exact free_bind (free_toss _) fun _ => .pure _ _
  · exact .pure _ _
theorem free_pooling (i : Party Γ.ρ) (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) (x : In₂ Γ) :
    (pooling C i tr id p s x).Calls names 0 := by
  cases x <;> unfold pooling <;> dsimp only <;> repeat' first
    | exact .pure _ _ | exact free_completing .. | exact free_coin _ | exact free_sec _ | exact free_toss _
    | refine .ite ?_ ?_ | refine free_members fun _ => ?_ | refine .map ?_ | refine free_bind ?_ fun _ => ?_
theorem free_asking (Qa : ℕ) (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) (x : Ask Γ) (s : Up Γ) :
    (asking ν C Qa i marked x s).Calls names 0 := by
  unfold asking
  split
  on_goal 2 => generalize s.seats i x.pool = o; cases x <;> cases o <;> dsimp only
  all_goals repeat' first
    | exact .pure _ _ | exact free_coin _ | exact free_sec _ | exact free_toss _ | exact free_claim .. | exact free_posting .. | exact .call_zero rfl _
    | exact .sample _ _ | refine .ite ?_ ?_ | refine free_members fun _ => ?_ | refine free_each fun _ => ?_ | refine .map ?_
    | refine free_bind ?_ fun _ => ?_ | split
theorem calls_upper (Qa : ℕ) (x : Mid Γ) (s : Up Γ) : (upper ν C Qa x s).Calls names (cost x) := by
  cases x with
  | ora z => cases z <;> exact .map (.call _)
  | key a b => exact .map (.call _)
  | mask a b ct => exact .map (.call _)
  | ora₂ z => cases z <;> exact .map (.call_one _)
  | ideal c x =>
    refine .mono ?_ (Nat.zero_le _)
    unfold upper
    repeat' first
      | exact .pure _ _ | exact free_coin _ | exact .sample _ _ | refine .ite ?_ ?_ | refine .map ?_ | refine free_elim ?_ fun _ => ?_ | split
  | ask i marked x => exact .mono (.ite (free_asking ..) (.pure _ _)) (Nat.zero_le _)
  | pool i tr id x => exact .mono (.ite (free_elim (.pure _ _) fun _ => free_pooling ..) (.pure _ _)) (Nat.zero_le _)
  | look => exact .pure _ _
theorem free_part (S : Finset (Party Γ.ρ)) (id : Sid) (i : Party Γ.ρ) (n : ℕ) :
    (part (R := Rest.Ans (Γ := Γ)) C S id i n).Calls names 0 :=
  .map (free_members fun _ => .call_zero rfl _)
theorem calls_coin (x : CoinOp Γ ⊕ Rest Γ) (s : CoinSt Γ) : (coinLayer (R := Rest.Ans) C false x s).Calls names (names x).toNat := by
  rcases x with x | x
  · cases x <;> unfold coinLayer <;> repeat' first
      | exact .pure _ _ | exact free_part .. | exact .call_zero rfl _ | exact .sample _ _ | refine free_elim ?_ fun _ => ?_
      | refine .ite ?_ ?_ | refine free_each fun _ => ?_ | refine .map ?_
  · exact .map (.mono (.call _) (by rcases x with x | x; (cases x with | ora z => cases z <;> rfl | _ => rfl); rfl))
/-- The caller over the upper layer and the coins, as one program on the base. -/
theorem paid_names {α : Type} {Qa m : ℕ} {D : Prog (Mid Γ) Mid.Ans α} (h : Paid cost D m) :
    Paid (fun x => (names x).toNat) ((D.serve (upper ν C Qa) {}).serve (coinLayer (R := Rest.Ans) C false) {}) m :=
  paid_serve (fun x s => paid_of_calls (calls_coin C x s)) (paid_serve (fun x s => paid_of_calls (calls_upper ν C Qa x s)) h _) _

end Glaze.Game.Joined.Hybrid.Pads
