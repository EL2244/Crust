import ExactSeeds.SlotBatch.Proof.Joined.CountsEngine
/-! The calls that the reduction makes in the game with ideal batches. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call)

/-! ## The simulator of the preparation -/

section Middle
variable {E : SeedEngine.Setting} [E.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B} {K : Prep.Link E Δ} {L : Prep.Reading E N}
  {A : Mat} {M : E.Program → E.Matching}
/-- The offers that a call to the preparation may cause. -/
def askCost {ρ : Rule} : Prep.Ask E ρ → ℕ
  | .hash z => chains z
  | .draw .. => 1
  | _ => 0
theorem spent_draws (s rid y) : (Prep.draws K L A s rid y).Spent askCost 1 := Spent.call' le_rfl
theorem spent_mends (s rid y) : (Prep.mends K L A s rid y).Spent askCost 1 :=
  Spent.last (spent_draws ..) fun _ => Spent.first (Spent.call' le_rfl) fun _ => by split <;> trivial
theorem spent_middle (c : E.Adv) (book) : (Prep.simulator K L A M c book).Spent askCost (advCost c) := by
  have play (c : E.Adv) (h : ∀ z, c ≠ .hash z) (s) : ((SeedEngine.Setting.adversary M c s).via fun z =>
      (call (R := Prep.Ask.Ans) (.hash z) : Prep.Acts (G := E) Δ _)).Spent askCost 0 :=
    Spent.via (fun _ => Spent.call' le_rfl) (spent_adversary c s h)
  have page (rid s R) (x : Option (Prep.Page K)) :
      (x.elim (sample (Prep.opens K L A s rid R)) pure : Prep.Acts (G := E) Δ _).Spent askCost 0 := by
    cases x
    exacts [Spent.sample' _, trivial]
  cases c
  case hash | fix | points | go => exact Spent.map (Spent.call' le_rfl)
  all_goals
    simp only [Prep.simulator]
    refine Spent.first (Spent.call' le_rfl) fun s => ?_
    split
    · refine Spent.first (play _ (fun _ h => by cases h) _) fun _ => Spent.last ?_ fun _ => trivial
      repeat' first
        | exact Spent.pure' _
        | exact Spent.call' (Nat.zero_le _)
        | exact Spent.first (Spent.pure' _) fun _ => Spent.call' (Nat.zero_le _)
        | split
    · refine Spent.first (page ..) fun _ => Spent.ite
        (Spent.bind (a := 1) (b := 2) (spent_mends ..) (fun _ => ?_) (show 1 + 2 ≤ 3 by decide))
        (Spent.first (Spent.pure' _) fun _ => Spent.mono (a := 2) ?_ (show 2 ≤ 3 by decide))
      all_goals
        refine Spent.first (play _ (fun _ h => by cases h) _) fun _ => Spent.bind (a := 1) (b := 1) ?_
          (fun _ => Spent.ite (Spent.last (spent_mends ..) fun _ => trivial) trivial) le_rfl
        repeat' first
          | exact Spent.pure' _
          | exact Spent.call' (Nat.zero_le _)
          | exact Spent.last (Spent.ite (Spent.pure' _) (spent_draws ..)) fun _ => Spent.call' le_rfl
          | split
theorem spent_preparing {ρ : Rule} (c : Prep.Ask E ρ) (s) (h : ∀ rid z named gives, c ≠ .draw rid z named gives) :
    (Prep.preparing M L B A ρ c s).Spent chains (askCost c) := by
  obtain ⟨s, v⟩ := s
  cases c
  case hash => exact Spent.map (Spent.call' le_rfl)
  case fix | points | go => exact Spent.map (spent_adversary _ _ fun _ h => by cases h)
  case draw => exact absurd rfl (h _ _ _ _)
  all_goals trivial
end Middle

/-! ## The simulated engine -/

section Simulate
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {Q : Type} {R : Q → Type} {c : Q → ℕ} {k : ℕ}
  {back : J.Back h Q R}
variable (c k back) in
/-- An offer costs at most `k`, and the other steps behind the values cost nothing. -/
structure Cheap : Prop where
  offer : ∀ y, (back.offer y).Spent c k
  go : ∀ g y B, (back.go g y B).Spent c 0
  spoil : ∀ rid B v, (back.spoil rid B v).Spent c 0
variable (K : Cheap c k back)
include K
theorem spent_answers (ends z d) : (answers back ends z d).Spent c (k * chains z) := by
  unfold answers
  split
  · trivial
  · refine Spent.map ?_
    cases z
    case chain =>
      simp only [fresh]
      split
      · exact Spent.last (Spent.mono (K.offer _) (Nat.mul_one k).ge) fun _ _ => trivial
      · exact Spent.map (Spent.sample' _)
    all_goals exact Spent.map (Spent.sample' _)
theorem spent_base (ends want x d) : (base back ends want x d).Spent c (k * Sum.elim (fun _ => 0) askCost x) := by
  have run {α : Type} {p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) α} {n} (hp : p.Spent chains n) (s) :
      (p.serve (answers back ends) s).Spent c (k * n) := Spent.serve (spent_answers K ends) (Spent.scale k hp) s
  rcases x with x | x
  · exact Spent.map (run (Spent.map (spent_user ..)) _)
  cases x
  case draw rid z named gives =>
    simp only [base]
    split
    · refine Spent.ite (Spent.last ?_ fun _ => Spent.first (K.go ..) fun _ => trivial) trivial
      cases want.filter _
      exacts [Spent.mono (K.offer _) (Nat.mul_one k).ge, trivial]
    · trivial
  case spoil rid =>
    simp only [base]
    split
    · exact Spent.ite (Spent.first (K.spoil ..) fun _ => Spent.map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _))
        (Spent.map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _))
    · exact Spent.map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _)
  all_goals exact Spent.map (run (spent_preparing _ _ fun _ _ _ _ h => by cases h) _)
omit K in
theorem spent_layers (x : J.E.Call) (w : J.Inner h) : (layers x w).Spent (Sum.elim (fun _ => 0) askCost) (callCost x) := by
  refine Spent.serve (fun y pages => ?_) (spent_front x w.sim) _
  rcases y with y | y
  · exact Spent.map (Spent.call' le_rfl)
  · exact Spent.via (fun _ => Spent.call' le_rfl) (spent_middle y pages)
theorem spent_simulate (x : J.E.Call) (w : J.Inner h) : (simulate back x w).Spent c (k * callCost x) :=
  Spent.map (Spent.serve (spent_base K _ _) (Spent.scale k (spent_layers x w)) _)
end Simulate

/-! ## The reduction -/

section Clerk
variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {W : World} {A : Mat}
  {o : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Bool} {k : ℕ}
/-- The mark `o` gives an offer at most `k`, marks no step on batches and items, and marks other calls only as `u` allows. -/
structure Allows (o : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Bool) (k : ℕ) (u : (J A).Calls → ℕ) : Prop where
  offer : ∀ y, (o (.inr (.offer y))).toNat ≤ k
  go : ∀ g, o (.inr (.go g)) = false
  plain : ∀ x, o (.inr (.plain x)) = false
  fix : ∀ x y, o (.inr (.fix x y)) = false
  verdict : ∀ i b p y, o (.inr (.verdict i b p y)) = false
  oracle : ∀ z, (o (.inl (.inr z))).toNat ≤ u (.inl (.inr z))
  run : ∀ i r r' l, (o (.inr (.start i r' l))).toNat ≤ u (.inr (.run i r))
  approved : ∀ i n y, (o (.inr (.approved i n y))).toNat ≤ u (.inr (.approved i n y))
  reply : ∀ i n e y, (o (.inr (.reply i n e y))).toNat ≤ u (.inr (.reply i n e y))
  hash : ∀ z, k ≤ u (.inl (.inl z))
  join : ∀ i b y, k * 6 ≤ u (.inr (.join i b y))
  round : ∀ i b e, k * 16 ≤ u (.inr (.round i b e))
  last : ∀ i b y, k * 3 ≤ u (.inr (.verdict i b y))
variable {u : (J A).Calls → ℕ} (U : Allows o k u)
theorem spent_ask {x} (e : o (.inr x) = false) {n} : (ask J h W x).Spent (fun y => (o y).toNat) n :=
  Spent.call' (by simp [e])
include U
theorem spent_engine (w : Clerk J h A) (x) : (w.engine W x).Spent (fun y => (o y).toNat) (k * callCost x) := by
  refine Spent.map (spent_simulate ⟨fun y => ?_, fun _ _ _ => Spent.map (spent_ask (U.go _)), fun _ _ _ => ?_⟩ x _)
  · refine Spent.last (Spent.call' (U.offer _)) fun _ => ?_
    split
    exacts [trivial, Spent.sample' _]
  · exact Spent.first (spent_ask (U.plain _)) fun _ => by split <;> trivial
theorem spent_ends (w : Clerk J h A) (i n B out) : (w.ends W i n B out).Spent (fun y => (o y).toNat) 0 := by
  have fold (l : List (Protocol.Ask Γ.N (rule J h))) (a) :
      (l.foldlM (fun _ x => ask J h W (.plain x)) a).Spent (fun y => (o y).toNat) 0 := by
    induction l generalizing a with
    | nil => trivial
    | cons x l ih => exact Spent.first (spent_ask (U.plain _)) ih
  exact Spent.first (spent_ask (U.verdict ..)) fun _ => Spent.first (fold _ _) fun _ => trivial
theorem spent_clerk (x) (w : Clerk J h A) : (clerk W x w).Spent (fun y => (o y).toNat) (u x) := by
  have zero {α : Type} {p : G.Caller (rule J h) W α} {n} (h : p.Spent (fun y => (o y).toNat) 0) : p.Spent (fun y => (o y).toNat) n :=
    Spent.mono h (Nat.zero_le _)
  have wait {c : Prop} [Decidable c] {y : Option (J A).Book} {f : (J A).Book → G.Caller (rule J h) W ((J A).Answer × Clerk J h A)} {n}
      (hf : ∀ B, (f B).Spent (fun y => (o y).toNat) n) :
      (if c then y.elim (pure (.refused, w)) f else pure (.refused, w)).Spent (fun y => (o y).toNat) n :=
    Spent.ite (by cases y; exacts [trivial, hf _]) trivial
  rcases x with (z | z) | x
  · exact Spent.mono (spent_engine U w _) ((Nat.mul_one k).le.trans (U.hash z))
  · exact Spent.map (Spent.call' (U.oracle z))
  cases x <;> simp only [clerk]
  case fix => exact Spent.ite (zero (Spent.first (spent_ask (U.fix ..)) fun _ => Spent.map (spent_engine U w _))) trivial
  case draw => exact zero (Spent.first (spent_engine U w _) fun _ => by split <;> trivial)
  case start i x =>
    cases (J A).request x _ _
    · trivial
    · refine zero (Spent.first (spent_engine U w _) fun _ => ?_)
      split
      · split
        · exact Spent.first (Spent.pure' _) fun _ => Spent.first (spent_ask (U.plain _)) fun _ => by split <;> trivial
        · exact Spent.first (Spent.map (spent_ask (U.plain _))) fun _ =>
            Spent.first (spent_ask (U.plain _)) fun _ => by split <;> trivial
      · trivial
  case join i b y =>
    exact wait fun B => Spent.last (Spent.mono (spent_engine U w _) (U.join i b y)) fun _ => by
      split
      exacts [spent_ends U .., trivial]
  case round i b y =>
    exact wait fun B => Spent.last (Spent.mono (spent_engine U w _) (U.round i b y)) fun _ => by
      split
      exacts [spent_ends U .., trivial]
  case verdict i b y =>
    exact wait fun B => Spent.last (Spent.mono (spent_engine U w _) (U.last i b y)) fun _ =>
      Spent.first (spent_engine U _ _) fun _ => spent_ends U ..
  case fail => exact wait fun B => zero (spent_ends U ..)
  case run i r =>
    cases own _ r
    · trivial
    · simp only [Option.elim]
      split_ifs
      exacts [Spent.map (Spent.call' (U.run i r _ _)), trivial]
  case approved i n y => exact Spent.map (Spent.call' (U.approved i n y))
  case reply i n e y => exact Spent.map (Spent.call' (U.reply i n e y))
  case closeAttempt i x => cases item _ x; exacts [trivial, Spent.map (spent_ask (U.plain _))]
  case drop i k x => cases item _ x; exacts [trivial, Spent.map (spent_ask (U.plain _))]
  all_goals exact Spent.map (spent_ask (U.plain _))
theorem calls_through {α : Type} {B : (J A).Caller α} {n : ℕ} (hB : B.Spent u n) : (through J h W A B).Calls o n :=
  Spent.calls (Spent.map (Spent.serve (spent_clerk U) hB _))
end Clerk

/-- Budgets add up. -/
theorem Spent.add {Q α : Type} {R : Q → Type} {c c' : Q → ℕ} {p : Prog Q R α} {a b : ℕ} (h : p.Spent c a) (h' : p.Spent c' b) :
    p.Spent (fun x => c x + c' x) (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q f ih => exact fun x => ih x (h x) (h' x)
  | ask x f ih =>
    refine ⟨Nat.add_le_add h.1 h'.1, fun r => Spent.mono (ih r (h.2 r) (h'.2 r)) ?_⟩
    have := h.1; have := h'.1
    dsimp only
    omega

theorem counted : Counted := by
  intro W Γ G J h A α B n K
  refine ⟨calls_through (k := 0) ?_ (.of_calls K.hashes), calls_through (k := 0) ?_ (.of_calls K.steps),
    calls_through (k := 1) ?_ (Spent.add (.of_calls K.batchHashes)
      (Spent.scale 16 (Spent.add (.of_calls K.batchSteps) (.of_calls K.batchTests)))),
    calls_through (k := 0) ?_ (.of_calls K.tests), calls_through (k := 0) ?_ (.of_calls K.approvals)⟩
  all_goals
    constructor
    case reply => rintro i n e (_ | y) <;> simp
    all_goals simp
end ExactSeeds.SlotBatch.Joined.Proof
