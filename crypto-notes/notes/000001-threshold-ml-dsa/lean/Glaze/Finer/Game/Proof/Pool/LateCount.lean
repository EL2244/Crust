import Glaze.Finer.Game.Proof.Pool.LateDefs
-- A copy of `Glaze.Game.Proof.Pool.LateCount` for cells of 11 bits and more signers.
/-! # The calls that can test a secret are paid for -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ}
theorem paid_pure (a : α) (n : ℕ) : Paid c (pure a : Prog Q R α) n := trivial
theorem paid_call {x : Q} {n : ℕ} (h : c x ≤ n) : Paid c (call x : Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem paid_sample (p : PMF α) (n : ℕ) : Paid c (sample p : Prog Q R _) n := fun _ _ => trivial
theorem paid_map {p : Prog Q R α} {f : α → β} {n : ℕ} (h : Paid c p n) : Paid c (f <$> p) n :=
  h.bind (n := 0) (f := fun a => pure (f a)) fun _ => trivial
theorem paid_ite {b : Prop} [Decidable b] {p q : Prog Q R α} {n : ℕ} (h : Paid c p n) (h' : Paid c q n) :
    Paid c (if b then p else q) n := by split <;> assumption
theorem paid_elim {x : Option α} {p : Prog Q R β} {f : α → Prog Q R β} {n : ℕ} (hp : Paid c p n) (hf : ∀ a, Paid c (f a) n) :
    Paid c (x.elim p f) n := by cases x; exacts [hp, hf _]
theorem paid_then {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Paid c p 0) (hf : ∀ a, Paid c (f a) n) : Paid c (p >>= f) n := by
  simpa using h.bind hf
theorem paid_each {k a : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ i, Paid c (f i) a) : Paid c (each k f) (k * a) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [show (k + 1) * a = a + (k * a + 0) by ring]
    exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => trivial
theorem paid_each0 {k : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ i, Paid c (f i) 0) : Paid c (each k f) 0 := paid_each hf
theorem paid_members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} {a : ℕ} (hf : ∀ i, Paid c (f i) a) :
    Paid c (forMembers S d f) (Γ.ρ.N * a) := paid_each fun i => paid_ite (hf i) trivial
theorem paid_members0 {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hf : ∀ i, Paid c (f i) 0) :
    Paid c (forMembers S d f) 0 := paid_members hf
theorem paid_serve {c' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Paid c' (h x s) (c x))
    {p : Prog Q R α} {n : ℕ} (hp : Paid c p n) (s : σ) : Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact (Paid.bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2).mono (Nat.add_sub_cancel' hp.1).le
end

/-- A public call of a commitment or of a toss costs one. The calls that make or show the secret of a toss, or set a toss, cost `big`. -/
def tests (big : ℕ) : Rest Γ → ℕ
  | .inr (.inl (.ask _)) | .inr (.inr (.ask (.toss ..))) => 1
  | .inr (.inl (.make h _)) | .inr (.inl (.show h)) => if h.1 = 0 then big else 0
  | .inr (.inr (.fix ..)) => big
  | _ => 0
def weight {X : Type} (big : ℕ) : X ⊕ Rest Γ → ℕ := Sum.elim (fun _ => 0) (tests big)
/-- The two calls that make and show the secret of a toss. -/
def Special : Mid Γ → Prop
  | .ask _ _ (.enter ..) | .pool _ _ _ (.pool2 ..) => True
  | _ => False
variable {big : ℕ}
theorem paid_oracle (z : Ora₂ Γ) : Paid (weight big) (oracle z) 1 := by cases z <;> exact paid_call (by simp [weight, tests])
theorem paid_completing (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) : Paid (weight 0) (completing C tr id p s) 0 := by
  refine paid_then (paid_call le_rfl) fun seen => ?_
  split
  · exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
  · trivial
theorem paid_pooling (N : Γ.ρ.N < 64) (i : Party Γ.ρ) (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) (x : In₂ Γ)
    (h : ¬ Special (.pool i tr id x) ∨ big = 0) : Paid (weight big) (pooling C i tr id p s x) 64 := by
  cases x
  case pool2 =>
    obtain rfl : big = 0 := h.resolve_left fun n => n trivial
    exact .mono (paid_ite (paid_then (paid_call le_rfl) fun _ => paid_map (paid_completing ..)) (paid_map (paid_completing ..)))
      (Nat.zero_le _)
  case pool3 =>
    refine .mono (.bind (n := 1 + 0) (paid_members fun _ => paid_oracle _) fun _ => paid_ite (.bind (paid_oracle _) fun _ => ?_) trivial)
      (by omega)
    exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
  case pool4 => exact paid_ite (paid_map (paid_call (Nat.zero_le _))) trivial
  case pool5 =>
    refine .mono (.bind (n := 0) (paid_members fun _ => paid_oracle _) fun _ => paid_ite ?_ trivial) (by omega)
    exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_each0 fun _ => paid_call le_rfl) fun _ =>
      paid_then (paid_call le_rfl) fun _ => paid_then (paid_members0 fun _ => paid_call le_rfl) fun _ =>
      paid_then (paid_call le_rfl) fun _ => trivial
  case pool6 => exact paid_ite (paid_map (paid_call (Nat.zero_le _))) trivial
  case pool7 =>
    refine .mono (.bind (n := 0) (paid_members fun _ => paid_oracle _) fun _ => paid_ite (paid_ite ?_ trivial) trivial) (by omega)
    exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
  all_goals trivial
theorem paid_asking (Qa Qr : ℕ) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) (x : Ask Γ) (s : Up Γ)
    (h : ¬ Special (.ask i sent x) ∨ big = 0) : Paid (weight big) (asking C Qa Qr i sent x s) 0 := by
  unfold asking
  split
  on_goal 2 => generalize s.seats i x.pool = o; cases x <;> cases o <;> dsimp only
  case h_2.enter.some =>
    obtain rfl : big = 0 := h.resolve_left fun n => n trivial
    exact paid_ite (paid_then (paid_sample _ _) fun _ => paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial)
      trivial
  all_goals repeat' first
    | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_sample _ _
    | refine paid_ite ?_ ?_ | refine paid_members0 fun _ => ?_ | refine paid_each0 fun _ => ?_ | refine paid_map ?_
    | refine paid_elim ?_ fun _ => ?_ | refine paid_then ?_ fun _ => ?_ | split
theorem paid_upper (N : Γ.ρ.N < 64) (Qa Qr : ℕ) (x : Mid Γ) (s : Up Γ) (h : ¬ Special x ∨ big = 0) :
    Paid (weight big) (upper C Qa Qr x s) (cost x) := by
  cases x with
  | ora z => exact paid_map (paid_call (Nat.zero_le _))
  | key a b => exact paid_map (paid_call (Nat.zero_le _))
  | mask a b ct n => exact paid_map (paid_call (Nat.zero_le _))
  | ora₂ z => exact paid_map (paid_oracle z)
  | ideal c x =>
    refine .mono ?_ (Nat.zero_le _)
    unfold upper
    repeat' first | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_sample _ _ | refine paid_ite ?_ ?_ | refine paid_map ?_ | split
  | ask i sent x => exact .mono (paid_ite (paid_asking C Qa Qr i sent x s h) trivial) (Nat.zero_le _)
  | pool i tr id x => exact paid_ite (paid_elim trivial fun _ => paid_pooling C N i _ id _ _ x (by cases x <;> exact h)) trivial
  | _ => trivial
theorem paid_coin (split : Bool) (x : CoinOp Γ ⊕ Rest Γ) (s : CoinSt Γ) :
    Paid (weight big) (coinLayer (R := Rest.Ans) C split x s) (weight big x) := by
  have part (p id i n) : Paid (weight big) (part (R := Rest.Ans (Γ := Γ)) C p id i n) 0 :=
    paid_map (paid_members0 fun _ => paid_call le_rfl)
  rcases x with x | x
  · show Paid _ _ 0
    cases x <;> unfold coinLayer <;> (try unfold cell) <;> repeat' first
      | exact paid_pure _ _ | exact part .. | exact paid_call le_rfl | exact paid_sample _ _ | refine paid_elim ?_ fun _ => ?_
      | refine paid_ite ?_ ?_ | refine paid_each0 fun _ => ?_ | refine paid_map ?_
  · exact paid_map (paid_call le_rfl)
theorem rows_small {ρ : Row} (h : ρ ∈ rows) : ρ.N < 64 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Glaze.Game.Hybrid.Late
