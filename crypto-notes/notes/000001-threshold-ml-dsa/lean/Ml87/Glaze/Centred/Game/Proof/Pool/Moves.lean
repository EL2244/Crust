import Ml87.Glaze.Centred.Game.Proof.Pool.Below
-- A copy of `Glaze.Centred.Game.Proof.Pool.Moves` at the constants of ML-DSA-87.
/-! # What one call of the upper layer asks of the tosses, and how it moves its own state -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical Function
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ))

/-- A call that can put a seed to use costs `k`, and a toss of a size that is not allowed costs more. -/
def fee (k : ℕ) (ok : B32 → ℕ → Prop) : TossOp Γ → ℕ
  | .ask (.link _) | .ask (.tossOut ..) => k
  | .fix id _ _ _ size _ => if ok id size then k else k + 1
  | _ => 0
/-- Only calls of the tosses cost. -/
def feeBelow {Q : Type} (c : TossOp Γ → ℕ) : Q ⊕ Rest Γ → ℕ
  | .inr (.inr (.inr x)) => c x
  | _ => 0
variable {k : ℕ} {ok : B32 → ℕ → Prop} {c : TossOp Γ → ℕ}
theorem paid_others (priv : Bool) (x s) : Paid c (others C priv x s) (feeBelow c x) := by
  rcases x with x | x | x | x
  all_goals first | exact (Paid.sample _).map _ | exact (Paid.call le_rfl).map _
theorem paid_coins (split : Bool) (x s) : Paid (feeBelow c) (coinLayer (R := Rest.Ans) C split x s) (feeBelow c x) := by
  have pad (x : PadOp Γ) : Paid (feeBelow c) (padCall (R := Rest.Ans) x) 0 := Paid.call le_rfl
  have part (p id i n) : Paid (feeBelow c) (part (R := Rest.Ans) C p id i n) 0 := (Paid.members fun _ => pad _).map _
  rcases x with (_ | _ | _ | ⟨i, id, n⟩ | ⟨i, id, n⟩ | _) | x
  · exact (Paid.sample _).map _
  · exact (Paid.sample _).map _
  · exact (pad _).map _
  · rw [coinLayer]
    rcases s.coins id with _ | p
    · trivial
    · rw [Option.elim_some]; split
      · split
        · refine Paid.map _ ?_
          unfold cell
          rcases s.real (id, n) with _ | _
          exacts [(Paid.sample _).map _, trivial]
        · exact (part ..).map _
      · trivial
  · rw [coinLayer]
    rcases s.coins id with _ | p
    · trivial
    · rw [Option.elim_some]; split_ifs
      · exact (Paid.each fun _ => part ..).map _
      · trivial
  · trivial
  · refine (Paid.call ?_).map _
    rcases x with x | x | x <;> rfl
theorem paid_coin (x : CoinOp Γ) (n) : Paid (feeBelow c) (coin x) n := Paid.call (Nat.zero_le _)
theorem paid_keyed (x : KeyOp Γ) (n) : Paid (feeBelow c) (keyed x) n := Paid.call (Nat.zero_le _)
theorem paid_sec (x : SecOp Γ) (n) : Paid (feeBelow c) (sec x) n := Paid.call (Nat.zero_le _)
theorem paid_oracle (z : Ora₂ Γ) : Paid (feeBelow (fee k ok)) (oracle z) k := by
  cases z <;> first | exact Paid.call (Nat.zero_le _) | exact Paid.call le_rfl
theorem paid_completing (tr id) (p : Seat Γ) (s) (h : ok id p.size) : Paid (feeBelow (fee k ok)) (completing C tr id p s) k := by
  refine (paid_sec ..).next fun seen => ?_
  split
  · exact (paid_coin ..).next fun _ => Paid.first (Paid.call (if_pos h).le) fun _ => trivial
  · trivial
theorem paid_pooling (i tr id) (p : Seat Γ) (s x) (h : ok id p.size) : Paid (feeBelow (fee k ok)) (pooling C i tr id p s x) k := by
  cases x <;> simp only [pooling]
  all_goals repeat' first
    | trivial | split | exact paid_completing C _ _ _ _ h | exact Paid.call (Nat.zero_le _) | refine Paid.map _ ?_
    | refine Paid.each fun _ => ?_ | refine Paid.members fun _ => ?_ | refine (paid_oracle (.link _)).first fun _ => ?_
    | refine Paid.next ?_ fun _ => ?_
theorem paid_asking (Qa Qr i sent x s) :
    Paid (feeBelow (fee k ok)) (asking C Qa Qr i sent x s) (k * cost (.ask i sent x)) := by
  rcases x with _ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, n, l, ct, c, o⟩
  · rw [asking]; split
    · refine (paid_coin ..).next fun o => ?_
      rcases o with _ | _
      · trivial
      · refine Paid.next (Paid.each fun _ => Paid.members fun _ => ?_) fun _ => trivial
        split; exacts [paid_keyed .., (paid_coin ..).map _]
    · trivial
  all_goals
    simp only [asking, cost, mul_one, Ask.pool]
    rcases s.seats i id with _ | p
    · trivial
    try dsimp only
  · split
    · exact (Paid.sample _).next fun _ => (paid_sec ..).next fun _ => (paid_sec ..).next fun _ => trivial
    · trivial
  · trivial
  · trivial
  · split; exacts [(paid_oracle _).map _, trivial]
  · split; exacts [(paid_coin ..).map _, trivial]
  · split; exacts [(paid_oracle _).first fun _ => (paid_coin ..).next fun _ => trivial, trivial]
  · split
    · rcases sent l with _ | _
      exacts [trivial, (paid_oracle _).first fun _ => trivial]
    · trivial
theorem paid_upper (Qa Qr x) (s : Up Γ) (h : ∀ i id p, s.seats i id = some p → ok id p.size) :
    Paid (feeBelow (fee k ok)) (upper C Qa Qr x s) (k * cost x) := by
  cases x with
  | ora₂ z => exact ((paid_oracle z).map _).mono (mul_one k).ge
  | ask i sent x => rw [upper]; split; exacts [paid_asking .., trivial]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : s.seats i id with _ | p
      · trivial
      · exact (paid_pooling C _ _ _ _ _ _ (h _ _ _ e)).mono (Nat.le_mul_of_pos_right _ (by norm_num [cost]))
    · trivial
  | _ =>
    simp only [upper]
    repeat' first | trivial | split | exact Paid.call (Nat.zero_le _) | exact Paid.sample _ | refine Paid.map _ ?_

/-! ## The state of the upper layer -/
theorem Ends.sample {Q : Type} {R : Q → Type} (p : PMF α) : Ends (· ∈ p.support) (sample p : Prog Q R α) := fun _ h => h
/-- At most one root is new under each name, and none if the call is free. -/
def Grown (n : ℕ) (b b' : Ideal Γ) : Prop :=
  ∀ id i, ∃ root₀, ∀ root, b'.bound (id, i, root) ≠ none → b.bound (id, i, root) ≠ none ∨ root = root₀ ∧ 0 < n
theorem Grown.same {n : ℕ} {b b' : Ideal Γ} (e : b'.bound = b.bound) : Grown n b b' := fun _ _ => ⟨0, fun _ h => .inl (e ▸ h)⟩
theorem grown_ideal {n : ℕ} (pos : 0 < n) (bad c x) (b : Ideal Γ) : ∀ r ∈ (ideal₂ bad c x b).support, Grown n b r.2 := by
  have one (y : Root Γ) (v) (b' : Ideal Γ) (e : b'.bound = update b.bound y v) : Grown n b b' := fun id i => ⟨y.2.2, fun root h => by
    by_cases c : (id, i, root) = y
    · exact .inr ⟨by rw [← c], pos⟩
    · exact .inl (by rwa [e, update_of_ne c] at h)⟩
  intro r hr
  cases x <;> simp only [ideal₂] at hr
  case take =>
    split at hr
    · split at hr
      · obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        exact .same rfl
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .same rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .same rfl
  case commit =>
    rcases c with _ | i
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .same rfl
    · obtain ⟨root, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact one _ _ _ rfl
  all_goals
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    first | exact one _ _ _ rfl | exact .same rfl | exact .same (by dsimp only; split <;> rfl)
/-- How a call of cost `n` moves the state. -/
structure Up.Moved (Qa n : ℕ) (enters : Prop) (s s' : Up Γ) : Prop where
  joins : s'.joins = s.joins ∨ ∃ y, s'.joins = y :: s.joins ∧ ∑ p ∈ insert y s.joins.toFinset, p.2.size ≤ Qa
  seats : ∀ i id p', s'.seats i id = some p' →
    (∃ p, s.seats i id = some p ∧ p.size = p'.size) ∨ ∃ B, (id, B) ∈ s'.joins ∧ p'.size = B.size
  roots : Grown n s.board s'.board
  clash : s'.clash = s.clash ∨ enters
variable {Qa Qr n : ℕ} {e : Prop} {s s' : Up Γ}
theorem Up.Moved.still (j : s'.joins = s.joins) (t : s'.seats = s.seats) (g : Grown n s.board s'.board) (c : s'.clash = s.clash) :
    s.Moved Qa n e s' := ⟨.inl j, fun _ _ p h => .inl ⟨p, t ▸ h, rfl⟩, g, .inl c⟩
theorem sit_seats {i id i' id'} {p p' : Seat Γ} (h : (s.sit i id p).seats i' id' = some p') :
    s.seats i' id' = some p' ∨ i' = i ∧ id' = id ∧ p' = p := by
  simp only [Up.sit, update_apply] at h
  split at h
  · rw [update_apply] at h; split at h <;> simp_all
  · exact .inl h
theorem Up.Moved.sat {i id} {p : Seat Γ} (h : s.seats i id = some p) (p' : Seat Γ) (t : s'.seats = (s.sit i id p').seats)
    (z : p.size = p'.size) (j : s'.joins = s.joins) (g : Grown n s.board s'.board) (c : s'.clash = s.clash ∨ e) : s.Moved Qa n e s' :=
  ⟨.inl j, fun _ _ q hq => (sit_seats (t ▸ hq)).elim (fun a => .inl ⟨q, a, rfl⟩) fun ⟨a, b, d⟩ => .inl ⟨p, a ▸ b ▸ h, d ▸ z⟩, g, c⟩
theorem ends_completing (tr id) (p : Seat Γ) (h : s.Moved Qa n e s') : Ends (s.Moved Qa n e) (completing C tr id p s') := by
  refine Ends.skip fun seen => ?_
  split
  · exact Ends.skip fun _ => Ends.skip fun _ => ⟨h.1, h.2, h.3, h.4⟩
  · exact h
theorem ends_pooling {i id} (tr tr' x) {p : Seat Γ} (h : s.seats i id = some p) :
    Ends (fun r => s.Moved Qa 64 e r.2) (pooling C i tr id p { s with tr := tr' } x) := by
  cases x <;> simp only [pooling]
  case pool2 lines =>
    split
    · refine Ends.skip fun _ => (ends_completing C _ _ _ ?_).map fun _ a => a
      refine .sat h _ rfl rfl rfl (fun id' l => ⟨(lines l).1, ?_⟩) (.inl rfl)
      intro root hr
      dsimp only at hr
      split at hr
      · exact .inr ⟨by simp_all, by norm_num⟩
      · exact .inl hr
    · refine (ends_completing C _ _ _ ?_).map fun _ a => a
      exact .still rfl rfl (.same rfl) rfl
  all_goals repeat' first
    | exact .still rfl rfl (.same rfl) rfl | exact .sat h _ rfl rfl rfl (.same rfl) (.inl rfl) | split
    | refine Ends.skip_map fun _ => ?_ | refine Ends.skip fun _ => ?_
/-- The call enters values under a root. -/
def Mid.Enters : Mid Γ → Prop | .ask _ _ (.enter ..) => True | _ => False
theorem ends_asking (i sent x) :
    Ends (fun r => s.Moved Qa (cost (.ask i sent x)) (Mid.Enters (.ask i sent x)) r.2) (asking C Qa Qr i sent x s) := by
  have still {n e} : s.Moved Qa n e s := .still rfl rfl (.same rfl) rfl
  rcases x with ⟨id, S, B⟩ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, n, l, ct, c, o⟩
  · rw [asking]; split
    · refine Ends.skip fun o => ?_
      rcases o with _ | _
      · exact still
      · refine Ends.skip fun _ => ⟨.inr ⟨_, rfl, And.left ‹_›⟩, fun _ _ q hq => ?_, .same rfl, .inl rfl⟩
        exact (sit_seats hq).imp (fun a => ⟨q, a, rfl⟩) fun ⟨_, b, d⟩ => ⟨B, b ▸ List.mem_cons_self, d ▸ rfl⟩
    · exact still
  all_goals
    simp only [asking, Ask.pool]
    rcases h : s.seats i id with _ | p
    · exact still
    try dsimp only
  · split
    · refine (Ends.sample _).bind fun r hr => Ends.skip fun _ => Ends.skip fun _ => ?_
      exact .sat h _ rfl rfl rfl (grown_ideal (by norm_num [cost]) _ _ _ _ r hr) (.inr trivial)
    · exact still
  · exact still
  · exact still
  · split; exacts [Ends.skip_map fun _ => still, still]
  · split; exacts [Ends.skip_map fun _ => still, still]
  · split
    · refine Ends.skip fun _ => Ends.skip fun _ => ?_
      show s.Moved _ _ _ (ite ..)
      split; exacts [.still rfl rfl (.same rfl) rfl, still]
    · exact still
  · split
    · rcases sent l with _ | _
      exacts [still, Ends.skip fun _ => still]
    · exact still
theorem ends_upper (x : Mid Γ) : Ends (fun r => s.Moved Qa (cost x) x.Enters r.2) (upper C Qa Qr x s) := by
  have still {n e} : s.Moved Qa n e s := .still rfl rfl (.same rfl) rfl
  cases x with
  | ask i sent x => rw [upper]; split; exacts [ends_asking C _ _ _, still]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : s.seats i id with _ | p
      exacts [still, ends_pooling C _ _ _ e]
    · exact still
  | ideal c x =>
    simp only [upper]; split
    · split
      · exact Ends.skip_map fun _ => still
      · exact Ends.skip_map fun _ => still
      · exact (Ends.sample _).map fun r hr => .still rfl rfl (grown_ideal one_pos _ _ _ _ r hr) rfl
    · exact still
  | _ => first | exact still | exact Ends.skip_map fun _ => still

end Glaze.Game.Hybrid
