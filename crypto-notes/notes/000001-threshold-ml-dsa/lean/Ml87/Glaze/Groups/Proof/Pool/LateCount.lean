import Ml87.Glaze.Centred.Game.Proof.Pool.LateCount
import Ml87.Glaze.Groups.Proof.Pool.Flat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LateCount` for keys on small groups.
/-! # The calls that touch a secret are paid for -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Glaze.Game.Hybrid.Late (paid_pure paid_call paid_sample paid_map paid_ite paid_elim paid_then paid_each paid_each0)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

section
variable {Q α : Type} {R : Q → Type} {c : Q → ℕ} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
theorem paid_all {a : ℕ} (hf : ∀ i, Paid c (f i) a) : Paid c (forMembers S d f) (Γ.ρ.N * a) := paid_each fun i => paid_ite (hf i) trivial
end
/-- A public call of a commitment or of a toss costs one, and so does an accepted string. The calls that make or show a secret, or set a toss, cost `big`. -/
def tests (big : ℕ) : Rest Γ → ℕ
  | .inr (.inl (.ask _)) | .inr (.inl (.accept ..)) | .inr (.inr (.ask (.toss ..))) => 1
  | .inr (.inl (.make _)) | .inr (.inl (.show _)) | .inr (.inr (.fix ..)) => big
  | _ => 0
def weight {X : Type} (big : ℕ) : X ⊕ Rest Γ → ℕ := Sum.elim (fun _ => 0) (tests big)
/-- The two calls that make and show a secret. -/
def Special : Mid Γ → Prop
  | .ask _ _ (.enter ..) | .pool _ _ _ (.toss ..) => True
  | _ => False
variable {big : ℕ}
theorem paid_oracle (z : Ora₂ Γ) : Paid (weight big) (oracle z) 1 := by cases z <;> exact paid_call (by simp [weight, tests])
theorem paid_accepts (id : Sid) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Listed) :
    Paid (weight big) (forMembers S () fun l => sec (.accept (id, l) (L l).commit)) (Γ.ρ.N * 1) := paid_all fun _ => paid_call le_rfl
theorem paid_completing (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) : Paid (weight big) (completing C tr id p s) big := by
  refine paid_then (paid_call le_rfl) fun seen => ?_
  split
  · exact .first (paid_call le_rfl) fun _ => trivial
  · trivial
theorem paid_pooling (N : Γ.ρ.N ≤ 25) (i : Party Γ.ρ) (tr : Bytes) (id : Sid) (p : Seat Γ) (s : Up Γ) (x : In₂ Γ)
    (h : ¬ Special (.pool i tr id x) ∨ big = 1) : Paid (weight big) (pooling C i tr id p s x) 64 := by
  cases x
  case toss =>
    obtain rfl : big = 1 := h.resolve_left fun n => n trivial
    refine paid_ite (.mono (.bind (n := 1 + 1) (paid_accepts ..) fun _ => paid_then (paid_call le_rfl) fun _ =>
      .bind (paid_call le_rfl) fun _ => paid_map (paid_completing ..)) (by omega)) (.mono (paid_map (paid_completing ..)) (by omega))
  case link =>
    refine .mono (.bind (n := 1 + 0) (paid_all fun _ => paid_oracle _) fun _ => paid_ite (.bind (paid_oracle _) fun _ => ?_) trivial)
      (by omega)
    refine paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => paid_ite ?_ trivial
    exact paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
  case check =>
    refine paid_ite (paid_then (paid_members fun _ => paid_ite trivial (paid_map (paid_call le_rfl))) fun _ => paid_ite ?_ trivial) trivial
    exact paid_then (paid_call le_rfl) fun _ => trivial
  case ready => exact paid_ite (paid_map (paid_call (Nat.zero_le _))) trivial
  all_goals trivial
theorem paid_claim (p : Round Γ) (x : Claimed Γ) : Paid (weight big) (p.claim oracle x) 0 :=
  paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => paid_then (paid_call le_rfl) fun _ => trivial
theorem paid_posting (c x) (s : Up Γ) : Paid (weight big) (posting ν C c x s) 0 := paid_map (paid_sample _ _)
theorem paid_asking (Qa : ℕ) (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) (x : Ask Γ) (s : Up Γ)
    (h : ¬ Special (.ask i marked x) ∨ big = 1) : Paid (weight big) (asking ν C Qa i marked x s) (cost (.ask i marked x)) := by
  by_cases k : Special (.ask i marked x)
  · obtain rfl : big = 1 := h.resolve_left fun n => n k
    cases x <;> try exact k.elim
    simp only [asking]
    generalize s.seats i _ = o
    cases o
    · trivial
    · exact paid_ite (paid_then (paid_call le_rfl) fun _ => paid_then (paid_posting ν C _ _ _) fun _ =>
        .first (paid_call (by simp [weight, tests, cost])) fun _ => trivial) trivial
  refine .mono ?_ (Nat.zero_le _)
  unfold asking
  split
  on_goal 2 => generalize s.seats i x.pool = o; cases x <;> cases o <;> dsimp only
  case h_2.enter.some => exact (k trivial).elim
  all_goals repeat' first
    | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_sample _ _ | exact paid_claim ..
    | refine paid_ite ?_ ?_ | refine paid_members fun _ => ?_ | refine paid_each0 fun _ => ?_ | refine paid_map ?_
    | refine paid_elim ?_ fun _ => ?_ | refine paid_then ?_ fun _ => ?_ | split
theorem paid_upper (N : Γ.ρ.N ≤ 25) (Qa : ℕ) (x : Mid Γ) (s : Up Γ) (h : ¬ Special x ∨ big = 1) :
    Paid (weight big) (upper ν C Qa x s) (cost x) := by
  cases x with
  | ora z => exact paid_map (paid_call (Nat.zero_le _))
  | key a b => exact paid_map (paid_call (Nat.zero_le _))
  | mask a b label => exact paid_map (paid_call (Nat.zero_le _))
  | ora₂ z => exact paid_map (paid_oracle z)
  | ideal c x =>
    refine .mono ?_ (Nat.zero_le _)
    unfold upper
    repeat' first
      | exact paid_pure _ _ | exact paid_call le_rfl | exact paid_posting ν C _ _ _ | refine paid_ite ?_ ?_ | refine paid_map ?_
      | refine paid_elim ?_ fun _ => ?_ | split
  | ask i marked x => exact paid_ite (paid_asking ν C Qa i marked x s h) trivial
  | pool i tr id x => exact paid_ite (paid_elim trivial fun _ => paid_pooling C N i _ id _ _ x (by cases x <;> exact h)) trivial
  | _ => trivial
theorem paid_coin (split : Bool) (x : CoinOp Γ ⊕ Rest Γ) (s : CoinSt Γ) :
    Paid (weight big) (coinLayer (R := Rest.Ans) C split x s) (weight big x) := by
  have part (S id i n) : Paid (weight big) (part (R := Rest.Ans (Γ := Γ)) C S id i n) 0 :=
    paid_map (paid_members fun _ => paid_call le_rfl)
  rcases x with x | x
  · show Paid _ _ 0
    cases x <;> unfold coinLayer <;> (try unfold cell) <;> repeat' first
      | exact paid_pure _ _ | exact part .. | exact paid_call le_rfl | exact paid_sample _ _ | refine paid_elim ?_ fun _ => ?_
      | refine paid_ite ?_ ?_ | refine paid_each0 fun _ => ?_ | refine paid_map ?_
  · exact paid_map (paid_call le_rfl)

/-- The keys and the tosses, as a program on the secrets. -/
def apart (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → KeySt Γ × TossSt Γ →
    Prog (SecOp Γ) SecOp.Ans (Two (fun _ => Quartet) Rest.Ans x × KeySt Γ × TossSt Γ)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> sample (padHost C priv x s.1)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> sample (keyHost C priv x s.1)
  | .inr (.inr (.inl x)), s => (·, s) <$> call x
  | .inr (.inr (.inr x)), s => (fun r => (r.1, s.1, r.2)) <$> sample (tossHost set x s.2)
theorem mean_apart {α : Type} (priv set : Bool) {h : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)}
    {B : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Quartet) Rest.Ans x × BaseSt Γ)}
    (own : ∀ x s, B (.inr (.inr (.inl x))) s = (h x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2))
    (e₁ : ∀ x, B (.inl x) = base C priv set (.inl x)) (e₂ : ∀ x, B (.inr (.inl x)) = base C priv set (.inr (.inl x)))
    (e₃ : ∀ x, B (.inr (.inr (.inr x))) = base C priv set (.inr (.inr (.inr x))))
    (p : Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Quartet) Rest.Ans) α) (s : BaseSt Γ) (φ : α × BaseSt Γ → ℝ≥0∞) :
    mean (lawWith B p s) φ = mean (lawWith h (p.serve (apart C priv set) (s.1, s.2.2)) s.2.1) fun r =>
      φ (r.1.1, r.1.2.1, r.2, r.1.2.2) := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under h (apart C priv set)) (fun u => (u.1.1, u.2, u.1.2)) (h' := B) _ p ((s.1, s.2.2), s.2.1),
    mean_map]
  rintro (x | x | x | x) u <;> refine ext_mean fun g => ?_ <;>
    simp only [under, apart, own, e₁, e₂, e₃, base, mean_map, mean_lawWith_map, mean_lawWith_sample, lawWith_call]
/-- Each call on the secrets costs one, but for the look at what was seen. -/
def touches : SecOp Γ → ℕ | .seen => 0 | _ => 1
theorem paid_apart (priv set : Bool) (x : PadOp Γ ⊕ Rest Γ) (s) : Paid touches (apart C priv set x s) (weight 1 x) := by
  rcases x with x | x | x | x
  exacts [paid_map (paid_sample _ _), paid_map (paid_sample _ _), paid_map (paid_call (by cases x <;> simp [touches, weight, tests])),
    paid_map (paid_sample _ _)]
/-- All layers above the secrets are paid for by the caller. -/
theorem paid_layers {α : Type} (N : Γ.ρ.N ≤ 25) (Qa : ℕ) (priv set split : Bool) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ} (paid : Paid cost D m) (s) :
    Paid touches (((D.serve (upper ν C Qa) {}).serve (coinLayer C split) {}).serve (apart C priv set) s) m :=
  ((paid.serve (fun x s => paid_upper ν C N Qa x s (.inr rfl)) {}).serve (paid_coin C split) {}).serve (paid_apart C priv set) s

end Glaze.Game.Joined.Hybrid.Lazy
