import Ml87.Glaze.Joined.Proof.Pool.Below
-- A copy of `Glaze.Joined.Proof.Pool.Moves` at the constants of ML-DSA-87.
/-! # What one call of the upper layer asks of the tosses, and how it moves its own state -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-- A call that can put a seed to use costs `k`, and a toss that is not allowed costs more. -/
def fee (k : ℕ) (ok : Sid → Order Γ → Gaps Γ → Prop) : TossOp Γ → ℕ
  | .ask (.link _) | .ask (.turn ..) | .ask (.shifts ..) | .ask (.tie ..) => k
  | .fix id _ B _ _ off => if ok id B off then k else k + 1
  | _ => 0
/-- Only calls of the tosses cost. -/
def feeBelow {Q : Type} (c : TossOp Γ → ℕ) : Q ⊕ Rest Γ → ℕ
  | .inr (.inr (.inr x)) => c x
  | _ => 0
variable {k : ℕ} {ok : Sid → Order Γ → Gaps Γ → Prop} {c : TossOp Γ → ℕ}
theorem paid_others (priv : Bool) (x s) : Paid c (others C priv x s) (feeBelow c x) := by
  rcases x with x | x | x | x
  all_goals first | exact (Paid.sample _).map _ | exact (Paid.call le_rfl).map _
theorem paid_coins (split : Bool) (x s) : Paid (feeBelow c) (coinLayer (R := Rest.Ans) C split x s) (feeBelow c x) := by
  have pad (x : PadOp Γ) : Paid (feeBelow c) (padCall (R := Rest.Ans) x) 0 := Paid.call le_rfl
  have part (p id i n) : Paid (feeBelow c) (part (R := Rest.Ans) C p id i n) 0 := (paid_members fun _ => pad _).map _
  rcases x with (_ | _ | _ | ⟨i, id, n⟩ | ⟨i, id, n⟩ | _) | x
  · exact (Paid.sample _).map _
  · exact Paid.sample _
  · exact (pad _).map _
  · rw [coinLayer]
    rcases s.coins id with _ | p
    · trivial
    rw [Option.elim_some]
    rcases p.shares with _ | u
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
  · rw [coinLayer]; split
    exacts [(pad _).map _, trivial]
  · refine (Paid.call ?_).map _
    rcases x with x | x | x <;> rfl
theorem paid_coin (x : CoinOp Γ) (n) : Paid (feeBelow c) (coin x) n := Paid.call (Nat.zero_le _)
theorem paid_keyed (x : KeyOp Γ) (n) : Paid (feeBelow c) (keyed x) n := Paid.call (Nat.zero_le _)
theorem paid_sec (x : SecOp Γ) (n) : Paid (feeBelow c) (sec x) n := Paid.call (Nat.zero_le _)
theorem paid_oracle (z : Ora₂ Γ) : Paid (feeBelow (fee k ok)) (oracle z) k := by
  cases z <;> first | exact Paid.call (Nat.zero_le _) | exact Paid.call le_rfl
theorem paid_loop {Q : Type} {R : Q → Type} {c : Q → ℕ} {n m : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Paid c (f i) m) : Paid c (each n f) (n * m) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Paid.mono (m := m + n * m) (Paid.bind (h 0) fun _ => Paid.first (ih fun i => h i.succ) fun _ => trivial) (by rw [add_one_mul, add_comm])
theorem paid_claim (p : Round Γ) (x) : Paid (feeBelow (fee k ok)) (p.claim oracle x) (k + (k + k)) :=
  (paid_oracle _).bind fun _ => (paid_oracle _).bind fun _ => (paid_oracle _).first fun _ => trivial
/-- The gaps that a toss of the seat `p` can name. -/
def Seat.Allowed (p : Seat Γ) (ok : Sid → Order Γ → Gaps Γ → Prop) (id : Sid) : Prop := ∀ off : Gaps Γ, (∀ l ∉ C, off l = fun _ => none) → ok id p.order off
theorem paid_completing (tr id) (p : Seat Γ) (s) (h : p.Allowed C ok id) : Paid (feeBelow (fee k ok)) (completing C tr id p s) k := by
  refine (paid_sec ..).next fun seen => ?_
  split
  · exact Paid.first (Paid.call (if_pos (h _ fun l hl => funext fun b => if_neg fun m => hl (mem_inter.1 m).2)).le) fun _ => trivial
  · trivial
theorem paid_pooling (N : Γ.ρ.N ≤ 25) (i tr id) (p : Seat Γ) (s x) (h : p.Allowed C ok id) : Paid (feeBelow (fee k ok)) (pooling C i tr id p s x) (k * 64) := by
  have le (a : ℕ) (ha : a ≤ 64) : a * k ≤ k * 64 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ ha
  cases x <;> simp only [pooling]
  case toss =>
    split
    · refine Paid.next (paid_members fun _ => paid_sec ..) fun _ => Paid.next (paid_coin ..) fun _ => Paid.next (paid_sec ..) fun _ =>
        Paid.mono (m := k) (Paid.map _ ?_) (by omega)
      exact paid_completing C _ _ _ _ h
    · exact Paid.mono (m := k) (Paid.map _ (paid_completing C _ _ _ _ h)) (by omega)
  case link =>
    refine Paid.next (paid_members fun _ => Paid.call le_rfl) fun _ => ?_
    split
    · refine Paid.next (Paid.call le_rfl) fun _ => Paid.mono (m := k + k) (Paid.bind (paid_oracle _) fun _ => Paid.first (paid_oracle _) fun _ => ?_) (by omega)
      split
      · exact (paid_coin ..).next fun _ => (paid_coin ..).next fun _ => (paid_coin ..).next fun _ => trivial
      · trivial
    · trivial
  case check =>
    split
    · refine Paid.mono (m := Γ.ρ.N * k) (Paid.first (paid_loop (m := k) fun l => ?_) fun _ => ?_) (le _ (by omega))
      · split
        · dsimp only; split; exacts [trivial, (paid_oracle _).map _]
        · trivial
      · split; exacts [(paid_coin ..).next fun _ => trivial, trivial]
    · trivial
  case ready => split; exacts [(paid_coin ..).map _, trivial]
  all_goals trivial
theorem paid_asking (row : Γ.OnLines) (Qa i marked x s) :
    Paid (feeBelow (fee k ok)) (asking ν C Qa i marked x s) (k * cost (.ask i marked x)) := by
  rcases x with _ | ⟨id, _⟩ | id | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, x⟩
  · rw [asking]; split
    · refine (paid_coin ..).next fun o => ?_
      rcases o with _ | _
      · trivial
      · refine Paid.next (Paid.each fun _ => paid_members fun _ => ?_) fun _ => trivial
        split; exacts [paid_keyed .., (paid_coin ..).map _]
    · trivial
  all_goals
    simp only [asking, cost, mul_one, Ask.pool]
    rcases s.seats i id with _ | p
    · trivial
    try dsimp only
  · split
    · exact (paid_coin ..).next fun _ => ((Paid.sample _).map _).next fun _ => (paid_sec ..).next fun _ => trivial
    · trivial
  · trivial
  · trivial
  · trivial
  · split
    · refine Paid.mono (m := k + p.order.K * k) (Paid.bind (paid_oracle _) fun _ => Paid.first (paid_loop fun _ => paid_oracle _) fun _ => trivial) ?_
      have := K_le row p.order
      nlinarith
    · trivial
  · split; exacts [(paid_coin ..).map _, trivial]
  · trivial
  · split
    · refine Paid.mono (m := k + (k + k)) (Paid.first (paid_claim ..) fun _ => Paid.next (paid_coin ..) fun _ => ?_) (by omega)
      split; exacts [Paid.next (Paid.sample _) fun _ => Paid.pure _, Paid.pure _]
    · trivial
  · split; exacts [Paid.mono (m := k + (k + k)) (Paid.map _ (paid_claim ..)) (by omega), trivial]
theorem paid_upper (row : Γ.OnLines) (Qa x) (s : Up Γ) (h : ∀ i id p, s.seats i id = some p → p.Allowed C ok id) :
    Paid (feeBelow (fee k ok)) (upper ν C Qa x s) (k * cost x) := by
  cases x with
  | ora₂ z => exact ((paid_oracle z).map _).mono (mul_one k).ge
  | ask i marked x => rw [upper]; split; exacts [paid_asking ν C row .., trivial]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : s.seats i id with _ | p
      · trivial
      · exact paid_pooling C (N_le row) _ _ _ _ _ _ (h _ _ _ e)
    · trivial
  | ideal c x =>
    simp only [upper]; split
    · rcases x with x | x | x
      · exact (paid_coin ..).map _
      · cases c; exacts [trivial, (paid_coin ..).map _]
      · exact ((Paid.sample _).map _).map _
    · trivial
  | look => trivial
  | _ => exact (paid_keyed ..).map _

/-! ## The state of the upper layer -/
/-- At most one node is new under each name, and none if the call is free. -/
def Grown (n : ℕ) (b b' : Board Γ) : Prop :=
  ∀ id i a, ∃ d₀, ∀ d, Used b' (id, i, a, d) → Used b (id, i, a, d) ∨ d = d₀ ∧ 0 < n
theorem Grown.same {n : ℕ} {b b' : Board Γ} (e : b'.bound = b.bound) (e' : b'.proved = b.proved) : Grown n b b' :=
  fun _ _ _ => ⟨0, fun _ h => .inl (by simpa only [Used, e, e'] using h)⟩
theorem Grown.proved {n : ℕ} (pos : 0 < n) {b b' : Board Γ} (e : b'.bound = b.bound) {y v} (e' : b'.proved = update b.proved y v) : Grown n b b' :=
  fun id i a => ⟨y.1.2.2.2, fun d h => by
    by_cases c : (id, i, a, d) = y.1
    · exact .inr ⟨by rw [← c], pos⟩
    · refine .inl (h.imp (e ▸ ·) fun ⟨x, hx⟩ => ⟨x, ?_⟩)
      rwa [e', update_of_ne fun z => c (by rw [← z])] at hx⟩
theorem Grown.listed {n : ℕ} (pos : 0 < n) {b b' : Board Γ} (L : Party Γ.ρ → List Seed) (e : ∀ r, b'.bound r ≠ b.bound r → (L r.2.1)[r.2.2.1]? = some r.2.2.2)
    (e' : b'.proved = b.proved) : Grown n b b' := fun id i a => ⟨(L i).getD a 0, fun d h => by
  by_cases c : b'.bound (id, i, a, d) = b.bound (id, i, a, d)
  · exact .inl (by simpa only [Used, c, e'] using h)
  · exact .inr ⟨by simp [e _ c], pos⟩⟩
theorem grown_board {n : ℕ} (pos : 0 < n) (τ bad c x) (b : Board Γ) : ∀ r ∈ (board τ bad c x b).support, Grown n b r.2 := by
  intro r hr
  cases x <;> simp only [board] at hr
  case commit =>
    rcases c with _ | i
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .same rfl rfl
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .listed pos (fun _ => List.ofFn x.1) (fun r h => by_contra fun z => h (if_neg fun a => z a.2.2)) rfl
  case prove =>
    split_ifs at hr
    all_goals first
      | (obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; by_cases z : x = none <;> simp only [z, if_true, if_false] <;> first | exact .same rfl rfl | exact .proved pos rfl rfl)
      | (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; first | exact .same rfl rfl | exact .proved pos rfl rfl)
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  case bind id l x y k =>
    dsimp only; split
    exacts [.listed pos (fun _ => x.nodes) (fun r h => by_contra fun z => h (if_neg fun a => z a.2.2)) rfl, .same rfl rfl]
  case accept id l x => exact .listed pos (fun _ => x.nodes) (fun r h => by_contra fun z => h (if_neg fun a => z a.2.2)) rfl
  all_goals first | exact .same rfl rfl | exact .same (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl)
/-- How a call of cost `n` moves the state. A seat never returns to its first step, and a new seat comes with a new join. -/
structure Up.Moved (Qa n : ℕ) (enters : Prop) (s s' : Up Γ) : Prop where
  joins : s'.joins = s.joins ∨ ∃ y, s'.joins = y :: s.joins ∧ ∑ p ∈ insert y s.joins.toFinset, p.2.size ≤ Qa
  seats : ∀ i id p', s'.seats i id = some p' → (∃ p, s.seats i id = some p ∧ p.order = p'.order ∧ (p'.step = 0 → p.step = 0)) ∨ s'.joins = (id, p'.order) :: s.joins
  roots : Grown n s.board s'.board
  clash : s'.clash = s.clash ∨ enters
  keeps : ∀ i id p, s.seats i id = some p → ∃ p', s'.seats i id = some p' ∧ p.order = p'.order ∧ (p'.step = 0 → p.step = 0)
variable {Qa n : ℕ} {e : Prop} {s s' : Up Γ}
theorem Up.Moved.still (j : s'.joins = s.joins) (t : s'.seats = s.seats) (g : Grown n s.board s'.board) (c : s'.clash = s.clash) :
    s.Moved Qa n e s' := ⟨.inl j, fun _ _ p h => .inl ⟨p, t ▸ h, rfl, id⟩, g, .inl c, fun _ _ p h => ⟨p, t ▸ h, rfl, id⟩⟩
theorem sit_seats {i id i' id'} {p p' : Seat Γ} (h : (s.sit i id p).seats i' id' = some p') :
    s.seats i' id' = some p' ∨ i' = i ∧ id' = id ∧ p' = p := by
  simp only [Up.sit, update_apply] at h
  split at h
  · rw [update_apply] at h; split at h <;> simp_all
  · exact .inl h
theorem seat_self (s : Up Γ) (i id) (p : Seat Γ) : (s.sit i id p).seats i id = some p := by simp only [Up.sit, update_self]
theorem seat_other (s : Up Γ) {i id i' id'} (p : Seat Γ) (h : ¬ (i' = i ∧ id' = id)) : (s.sit i id p).seats i' id' = s.seats i' id' := by
  simp only [Up.sit, update_apply]; split
  · subst i'; exact update_of_ne (fun e => h ⟨rfl, e⟩) ..
  · rfl
theorem Up.Moved.sat {i id} {p : Seat Γ} (h : s.seats i id = some p) (p' : Seat Γ) (t : s'.seats = (s.sit i id p').seats)
    (z : p.order = p'.order) (st : p'.step = 0 → p.step = 0) (j : s'.joins = s.joins) (g : Grown n s.board s'.board) (c : s'.clash = s.clash ∨ e) : s.Moved Qa n e s' :=
  ⟨.inl j, fun _ _ q hq => (sit_seats (t ▸ hq)).elim (fun a => .inl ⟨q, a, rfl, fun x => x⟩) fun ⟨a, b, d⟩ => .inl ⟨p, a ▸ b ▸ h, d ▸ z, d ▸ st⟩, g, c,
    fun i' id' q hq => by
      by_cases a : i' = i ∧ id' = id
      · obtain ⟨rfl, rfl⟩ := a; cases h.symm.trans hq; exact ⟨p', t ▸ seat_self .., z, st⟩
      · exact ⟨q, by rw [t, seat_other _ _ a, hq], rfl, fun x => x⟩⟩
theorem ends_completing (tr id) (p : Seat Γ) (h : s.Moved Qa n e s') : Ends (s.Moved Qa n e) (completing C tr id p s') := by
  refine Ends.skip fun seen => ?_
  split
  · exact Ends.skip fun _ => ⟨h.1, h.2, h.3, h.4, h.5⟩
  · exact h
theorem ends_pooling {i id} (tr tr' x) {p : Seat Γ} (h : s.seats i id = some p) :
    Ends (fun r => s.Moved Qa 64 e r.2) (pooling C i tr id p { s with tr := tr' } x) := by
  cases x <;> simp only [pooling]
  case toss lines =>
    split
    · refine Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => (ends_completing C _ _ _ ?_).map fun _ a => a
      exact .sat h _ rfl rfl nofun rfl (.listed (by norm_num) (fun l => (lines l).nodes) (fun r h => by_contra fun z => h (if_neg fun a => z a.2.2)) rfl) (.inl rfl)
    · refine (ends_completing C _ _ _ ?_).map fun _ a => a
      exact .still rfl rfl (.same rfl rfl) rfl
  case ready =>
    split
    · refine Ends.skip_map fun o => ?_
      cases o
      exacts [.still rfl rfl (.same rfl rfl) rfl, .sat h _ rfl rfl nofun rfl (.same rfl rfl) (.inl rfl)]
    · exact .still rfl rfl (.same rfl rfl) rfl
  all_goals repeat' first
    | exact .still rfl rfl (.same rfl rfl) rfl | exact .sat h _ rfl rfl nofun rfl (.same rfl rfl) (.inl rfl) | split
    | refine Ends.skip_map fun _ => ?_ | refine Ends.skip fun _ => ?_
/-- The call enters values under nodes. -/
def Mid.Enters : Mid Γ → Prop | .ask _ _ (.enter ..) => True | _ => False
theorem ends_posting (c x) : Ends (fun r => ∃ b, Grown 1 s.board b ∧ r.2 = { s with board := b }) (posting ν C c x s) :=
  (Ends.sample _).map fun r hr => ⟨_, grown_board one_pos _ _ _ _ _ r hr, rfl⟩
theorem Grown.mono {m : ℕ} {b b' : Board Γ} (h : Grown n b b') (le : n ≤ m) : Grown m b b' := fun id i a =>
  let ⟨d, h⟩ := h id i a; ⟨d, fun x hx => (h x hx).imp_right fun a => ⟨a.1, a.2.trans_le le⟩⟩
theorem ends_asking (i marked x) :
    Ends (fun r => s.Moved Qa (cost (.ask i marked x)) (Mid.Enters (.ask i marked x)) r.2) (asking ν C Qa i marked x s) := by
  have still {n e} : s.Moved Qa n e s := .still rfl rfl (.same rfl rfl) rfl
  rcases x with ⟨id, S, B⟩ | ⟨id, _⟩ | id | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, x⟩
  · rw [asking]; split
    · refine Ends.skip fun o => ?_
      rcases o with _ | _
      · exact still
      · rename_i a _
        refine Ends.skip fun _ => ⟨.inr ⟨_, rfl, a.1⟩, fun _ _ q hq => ?_, .same rfl rfl, .inl rfl, fun i' id' q hq => ⟨q, ?_, rfl, fun x => x⟩⟩
        · exact (sit_seats hq).imp (fun a => ⟨q, a, rfl, fun x => x⟩) fun ⟨_, b, d⟩ => by rw [b, d]
        · exact (seat_other _ _ fun ⟨b, d⟩ => by rw [b, d, a.2.2] at hq; cases hq).trans hq
    · exact still
  all_goals
    simp only [asking, Ask.pool]
    rcases h : s.seats i id with _ | p
    · exact still
    try dsimp only
  · split
    · refine Ends.skip fun _ => (ends_posting ν C _ _).bind fun r ⟨b, g, hr⟩ => Ends.skip fun _ => ?_
      obtain ⟨r, _⟩ := r; obtain rfl := hr
      exact .sat h _ rfl rfl nofun rfl (g.mono (by norm_num [cost])) (.inr trivial)
    · exact still
  · exact still
  · exact still
  · exact still
  · split; exacts [Ends.skip fun _ => Ends.skip fun _ => still, still]
  · split; exacts [Ends.skip_map fun _ => still, still]
  · exact still
  · split
    · refine Ends.skip fun _ => Ends.skip fun _ => ?_
      split <;> refine Ends.skip fun t => ?_
      all_goals
      show s.Moved _ _ _ (ite ..)
      split
      exacts [.sat h _ rfl rfl (fun x => x) rfl (.same rfl rfl) (.inl rfl), .sat h _ rfl rfl (fun x => x) rfl (.proved (by norm_num [cost]) rfl rfl) (.inl rfl)]
    · exact still
  · split; exacts [Ends.skip_map fun _ => still, still]
theorem ends_upper (x : Mid Γ) : Ends (fun r => s.Moved Qa (cost x) x.Enters r.2) (upper ν C Qa x s) := by
  have still {n e} : s.Moved Qa n e s := .still rfl rfl (.same rfl rfl) rfl
  cases x with
  | ask i marked x => rw [upper]; split; exacts [ends_asking ν C _ _ _, still]
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : s.seats i id with _ | p
      exacts [still, ends_pooling C _ _ _ e]
    · exact still
  | ideal c x =>
    simp only [upper]; split
    · rcases x with x | x | x
      · exact Ends.skip_map fun _ => still
      · cases c; exacts [still, Ends.skip_map fun _ => still]
      · exact (ends_posting ν C _ _).map fun r ⟨b, g, hr⟩ => hr ▸ .still rfl rfl g rfl
    · exact still
  | _ => first | exact still | exact Ends.skip_map fun _ => still

end Glaze.Game.Joined.Hybrid
