import Ml87.Glaze.Centred.Game.Proof.Pool.PrivateTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.PrivateCount` at the constants of ML-DSA-87.
/-! # The calls that name a key are paid for -/
noncomputable section
namespace Glaze.Game.Hybrid.Pads
open Common hiding Vec
open Common.Threshold Classical Function
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- The calls that read a table at a key. -/
def names {X : Type} : X ⊕ Rest Γ → Bool
  | .inr (.inl (.ora (.mask ..))) | .inr (.inl (.pub _)) | .inr (.inl (.mask ..)) => true
  | _ => false

section
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}
theorem free_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o 0) : (p >>= f).Calls o 0 :=
  hp.bind hf
theorem free_each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := Prog.Calls.each hf
theorem free_members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) :
    (forMembers S d f).Calls o 0 := free_each fun i => .ite (hf i) (.pure _ _)
theorem free_elim {x : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (x.elim p f).Calls o 0 := by cases x; exacts [hp, hf _]
end
theorem free_coin (x : CoinOp Γ) : (coin x).Calls names 0 := .call_zero rfl _
theorem free_sec (x : SecOp Γ) : (sec x).Calls names 0 := .call_zero rfl _
theorem free_toss (x : TossOp Γ) : (toss x).Calls names 0 := .call_zero rfl _
theorem free_completing (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) : (completing C tr id p s).Calls names 0 := by
  refine free_bind (free_sec _) fun seen => ?_
  split
  · exact free_bind (free_coin _) fun _ => free_bind (free_toss _) fun _ => .pure _ _
  · exact .pure _ _
theorem free_pooling (i : Party Γ.ρ) (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) (x : In₂ Γ) :
    (pooling C i tr id p s x).Calls names 0 := by
  cases x <;> unfold pooling <;> dsimp only <;> repeat' first
    | exact .pure _ _ | exact free_completing .. | exact free_coin _ | exact free_sec _ | exact free_toss _ | exact .call_zero rfl _
    | refine .ite ?_ ?_ | refine free_members fun _ => ?_ | refine free_each fun _ => ?_ | refine .map ?_
    | refine free_bind ?_ fun _ => ?_
theorem free_asking (Qa Qr : ℕ) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) (x : Ask Γ) (s : Up Γ) :
    (asking C Qa Qr i sent x s).Calls names 0 := by
  unfold asking
  split
  on_goal 2 => generalize s.seats i x.pool = o; cases x <;> cases o <;> dsimp only
  all_goals repeat' first
    | exact .pure _ _ | exact free_coin _ | exact free_sec _ | exact free_toss _ | exact .call_zero rfl _ | exact .sample _ _
    | refine .ite ?_ ?_ | refine free_members fun _ => ?_ | refine free_each fun _ => ?_ | refine .map ?_
    | refine free_elim ?_ fun _ => ?_ | refine free_bind ?_ fun _ => ?_ | split
theorem calls_upper (Qa Qr : ℕ) (x : Mid Γ) (s : Up Γ) : (upper C Qa Qr x s).Calls names (cost x) := by
  cases x with
  | ora z => cases z <;> exact .map (.call _)
  | key a b => exact .map (.call _)
  | mask a b ct n => exact .map (.call _)
  | ora₂ z => cases z <;> exact .map (.call_one _)
  | ideal c x =>
    refine .mono ?_ (Nat.zero_le _)
    unfold upper
    repeat' first | exact .pure _ _ | exact free_coin _ | exact .sample _ _ | refine .ite ?_ ?_ | refine .map ?_ | split
  | ask i sent x => exact .mono (.ite (free_asking ..) (.pure _ _)) (Nat.zero_le _)
  | pool i tr id x => exact .mono (.ite (free_elim (.pure _ _) fun _ => free_pooling ..) (.pure _ _)) (Nat.zero_le _)
  | _ => exact .pure _ _
theorem free_part (p : Coins Γ) (id : B32) (i : Party Γ.ρ) (n : ℕ) :
    (part (R := Rest.Ans (Γ := Γ)) C p id i n).Calls names 0 :=
  .map (free_members fun _ => .call_zero rfl _)
theorem calls_coin (x : CoinOp Γ ⊕ Rest Γ) (s : CoinSt Γ) : (coinLayer (R := Rest.Ans) C false x s).Calls names (names x).toNat := by
  rcases x with x | x
  · cases x <;> unfold coinLayer <;> repeat' first
      | exact .pure _ _ | exact free_part .. | exact .call_zero rfl _ | exact .sample _ _ | refine free_elim ?_ fun _ => ?_
      | rw [if_neg Bool.false_ne_true] | refine .ite ?_ ?_ | refine free_each fun _ => ?_ | refine .map ?_
  · exact .map (.mono (.call _) (by rcases x with x | x; (cases x with | ora z => cases z <;> rfl | _ => rfl); rfl))
/-- The caller over the upper layer and the coins, as one program on the base. -/
theorem paid_names {α : Type} {Qa Qr m : ℕ} {D : Prog (Mid Γ) Mid.Ans α} (h : Paid cost D m) :
    Paid (fun x => (names x).toNat) ((D.serve (upper C Qa Qr) {}).serve (coinLayer (R := Rest.Ans) C false) {}) m :=
  paid_serve (fun x s => paid_of_calls (calls_coin C x s)) (paid_serve (fun x s => paid_of_calls (calls_upper C Qa Qr x s)) h _) _

end Glaze.Game.Hybrid.Pads
