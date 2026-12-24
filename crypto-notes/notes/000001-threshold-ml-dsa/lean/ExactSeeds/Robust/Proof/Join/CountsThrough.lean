import ExactSeeds.Robust.Proof.Join.CountsDesk
import ExactSeeds.Robust.Proof.Join.CountsRuns
import ExactSeeds.Robust.Statement.JoinReduction
/-! # The calls that the reduction makes for one call of the forger -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common Setup
open SlotBatch.Joined.Proof.Spent
open RobustTools (Extra)
open Robust.Proof (Priced chaining via_quiet)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {W : World} {A : Mat}
  {o : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Bool} {k b a t : ℕ}
/-- The mark `o` gives an offer at most `k`, a call on a name or chain `b`, on a commitment `a` and on a root `t`. It marks no step on batches
and items, and the costs lie within `u`. -/
structure Allows (o : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Bool) (k b a t : ℕ) (u : (J A).Calls → ℕ) : Prop where
  offer : ∀ y, (o (.inr (.offer y))).toNat ≤ k
  world : ∀ y, o (.inl (.inl y)) = false
  go : ∀ g, o (.inr (.go g)) = false
  plain : ∀ x, o (.inr (.plain x)) = false
  fix : ∀ x y, o (.inr (.fix x y)) = false
  verdict : ∀ i b p y, o (.inr (.verdict i b p y)) = false
  chain : ∀ z, chaining z → (o (.inl (.inr z))).toNat ≤ b
  tally : ∀ z, (o (.inl (.inr (.tally z)))).toNat ≤ tallyCost a t z
  own : ∀ z, (o (.inl (.inr z))).toNat ≤ u (.inl (.inr (.inl z)))
  run : ∀ i r r' l, (o (.inr (.start i r' l))).toNat + b ≤ u (.inr (.run i r))
  audit : ∀ i l l', (o (.inr (.audit i l'))).toNat + b ≤ u (.inr (.audit i l))
  reply : ∀ i au n e root list, (o (.inr (.reply i au n e root list))).toNat + ((if list = none then 0 else Γ.N * a + t) + b) ≤
    u (.inr (.reply i au n e root list))
  hash : ∀ z, k * batchCost (E := (J A).extra) (.inl z) ≤ u (.inl (.inl z))
  start : ∀ i x, k * 3 ≤ u (.inr (.start i x))
  list : ∀ i n l, k * 6 ≤ u (.inr (.list i n l))
  round : ∀ i n e, k * 16 ≤ u (.inr (.round i n e))
  ready : ∀ i n y, k * 3 ≤ u (.inr (.ready i n y))
variable {u : (J A).Calls → ℕ} (U : Allows o k b a t u)
theorem spent_ask {x} (e : o (.inr x) = false) {n} : (ask J h W x).Spent (fun y => (o y).toNat) n := call' (by simp [e])
theorem spent_counts (w : Clerk J h A) {α : Type} (p) {m : ℕ} :
    Pays (fun y => (o y).toNat) (fun (r : α × Clerk J h A) m' => r.2.inner = w.inner ∧ m' = m) (w.counts W p) m :=
  .spend_map (via (fun y => y.elim) (free _)) fun _ => ⟨rfl, rfl⟩
theorem same {τ : Type} {I : τ → ℕ → Prop} {x y : τ} {m m' : ℕ} (r : I x m) (e : y = x ∧ m' = m) : I y m' := e.1 ▸ e.2 ▸ r
include U
theorem cheap_back (w : Clerk J h A) : Cheap (fun y => (o y).toNat) k (w.back W) := by
  refine ⟨fun y => last (call' (U.offer _)) fun _ => ?_, fun _ _ _ => map (spent_ask (U.go _)),
    fun _ _ _ => first (spent_ask (U.plain _)) fun _ => by split <;> trivial⟩
  split
  exacts [trivial, sample' _]
theorem pays_ends (w : Clerk J h A) (i n B out) {m : ℕ} :
    Pays (fun y => (o y).toNat) (fun r m' => r.inner = w.inner ∧ m' = m) (w.ends W i n B out) m := by
  have fold (l : List (Robust.Ask Γ (rule J h))) (a) :
      (l.foldlM (fun _ x => ask J h W (.plain x)) a).Spent (fun y => (o y).toNat) 0 := by
    induction l generalizing a with
    | nil => trivial
    | cons x l ih => exact first (spent_ask (U.plain _)) ih
  exact .first (spent_ask (U.verdict ..)) fun _ => .first (fold _ _) fun _ => .pure' ⟨rfl, rfl⟩
theorem pays_follows (w : Clerk J h A) (pk i x x') (hx : OnRuns x') {n m : ℕ} (l : (o (.inr x)).toNat + askPrice b (Γ.N * a + t) x' ≤ n) :
    Pays (fun y => (o y).toNat) (fun r m' => r.2.inner = w.inner ∧ m' = m) (w.follows W pk i x x') (n + m) := by
  have priced (y) : Priced o 0 (Γ.N * a + t) 0 (relay (J := J) (h := h) W y) :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun i g E s =>
      calls (via (fun z => call' (U.tally z)) (mono (spent_test s g False i E) (by rw [Fintype.card_fin]))),
      fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  refine .spend (a := (o (.inr x)).toNat) (b := askPrice b (Γ.N * a + t) x' + m) (call' le_rfl) fun y =>
    .spend (a := askPrice b (Γ.N * a + t) x') (b := m) (.of_calls ?_) (fun _ => .pure' ⟨rfl, rfl⟩) le_rfl
  refine calls_runs (fun y => ?_) (fun z => ?_) (fun z e => ?_) (fun _ => ?_) (priced y) x' hx _
  exacts [y.elim, .call_one _, (Prog.Calls.call _).mono (U.chain z e), via_quiet (fun q => .call_zero (U.world q) _) _]

variable {I : (J A).Inner' (h A) → ℕ → Prop} (step : ∀ (w : Clerk J h A) x m, I w.inner m →
  Pays (fun y => (o y).toNat) (fun r m' => I r.2.inner m' ∧ (Starts x → I w.inner m')) (w.engine W x) (k * batchCost x + m))
include step
theorem pays_clerk (pk x) (w : Clerk J h A) (m : ℕ) (r : I w.inner m) :
    Pays (fun y => (o y).toNat) (fun z m' => I z.2.inner m') (clerk W pk x w) (u x + m) := by
  let Ok (p : G.Caller (rule J h) W ((J A).Answer × Clerk J h A)) (n : ℕ) := Pays (fun y => (o y).toNat) (fun z m' => I z.2.inner m') p n
  have engine {w : Clerk J h A} {m} (r : I w.inner m) (x) {n} (l : k * batchCost x ≤ n) :
      Pays (fun y => (o y).toNat) (fun z m' => I z.2.inner m') (w.engine W x) (n + m) :=
    ((step w x m r).more (by omega)).weaken fun _ _ e => e.1
  have ends {w : Clerk J h A} {m} (r : I w.inner m) (i n B out) (y : (J A).Answer) : Ok ((y, ·) <$> w.ends W i n B out) m :=
    (pays_ends U w i n B out).map fun _ _ e => same r e
  have book {y : Option (J A).Book} {f n} (hf : ∀ B, Ok (f B) (n + m)) : Ok (y.elim (pure (.refused, w)) f) (n + m) := by
    cases y
    exacts [.pure' r, hf _]
  have wait {c : Prop} [Decidable c] {y : Option (J A).Book} {f n} (hf : ∀ B, Ok (f B) (n + m)) :
      Ok (if c then y.elim (pure (.refused, w)) f else pure (.refused, w)) (n + m) := .ite (fun _ => book hf) fun _ => .pure' r
  have follows {w' : Clerk J h A} (e : w'.inner = w.inner) (i x x') (hx : OnRuns x') {n}
      (l : (o (.inr x)).toNat + askPrice b (Γ.N * a + t) x' ≤ n) : Ok (w'.follows W pk i x x') (n + m) :=
    (pays_follows U w' pk i x x' hx l).weaken fun _ _ q => same r ⟨q.1.trans e, q.2⟩
  have pass (x) {n} : Ok ((fun y => (Answer.of (J A) y, w)) <$> ask J h W (.plain x)) (n + m) :=
    .spend_map (a := 0) (spent_ask (U.plain x)) fun _ => r
  have plain (x) (y : Robust.Ask Γ noRule) {n} : (o (.inr (.plain x))).toNat + askPrice b (Γ.N * a + t) (G := G) (.plain y) ≤ n := by
    simp [U.plain, askPrice]
  rcases x with (z | z | z) | x
  · exact engine r _ (U.hash z)
  · exact .spend_map (call' (U.own z)) (fun _ => r) le_rfl
  · exact ((spent_counts w _).more (Nat.le_add_left ..)).weaken fun _ _ e => same r e
  cases x <;> dsimp only [clerk]
  case fix =>
    exact .ite (fun _ => .first (spent_ask (U.fix ..)) fun _ => (engine r _ (Nat.zero_le _)).map fun _ _ e => e) fun _ => .pure' r
  case draw => exact (engine r _ (Nat.zero_le _)).bind fun z _ e => by split <;> exact .pure' e
  case start i x =>
    cases (J A).request x _ _
    · exact .pure' r
    cases (J A).request x _ _
    · exact .pure' r
    simp only [Option.elim]
    refine ((step w _ m r).more (Nat.add_le_add_right (U.start i x) m)).bind fun z _ e => ?_
    have old := e.2 ⟨_, _, _, rfl⟩
    split
    · split
      · exact .first (pure' _) fun _ => .first (spent_ask (U.plain _)) fun _ => by split; exacts [.pure' e.1, .pure' old]
      · exact .first (map (spent_ask (U.plain _))) fun _ => .first (spent_ask (U.plain _)) fun _ => by
          split; exacts [.pure' e.1, .pure' old]
    · exact .pure' old
  case root => exact wait fun B => (engine r _ (Nat.zero_le _)).bind fun z _ e => by split; exacts [ends e .., .pure' e]
  case list i n l => exact wait fun B => (engine r _ (U.list i n l)).bind fun z _ e => by split; exacts [ends e .., .pure' e]
  case round i n y => exact wait fun B => (engine r _ (U.round i n y)).bind fun z _ e => by split; exacts [ends e .., .pure' e]
  case ready i n y =>
    refine wait fun B => (engine r _ (U.ready i n y)).bind fun z _ e => ?_
    split
    · refine ((engine e _ (n := 0) le_rfl).more (Nat.zero_add _).le).bind fun z _ e => ?_
      split
      exacts [ends e .., .pure' e]
    · exact .pure' e
  case opens =>
    refine book fun B => (engine r _ (Nat.zero_le _)).bind fun z _ e => ?_
    split
    · split
      exacts [ends e .., .pure' e]
    · exact .pure' e
  case pads => exact book fun B => (engine r _ (Nat.zero_le _)).map fun _ _ e => e
  case entry => exact book fun B => (engine r _ (Nat.zero_le _)).map fun _ _ e => e
  case fail => exact wait fun B => (ends r ..).more (Nat.le_add_left ..)
  case approve => exact pass _
  case run i y =>
    cases own _ y
    exacts [.pure' r, .ite (fun _ => follows (by rfl) _ _ _ (by trivial) (U.run i y _ _)) fun _ => .pure' r]
  case audit i l =>
    cases l.mapM (item (w.books i))
    exacts [.pure' r, follows (by rfl) _ _ _ (by trivial) (U.audit i l _)]
  case reply => exact follows (by rfl) _ _ _ (by trivial) (U.reply ..)
  case account => exact ((spent_counts w _).more (Nat.le_add_left ..)).map fun _ _ e => same r e
  case answer =>
    cases w.known
    · exact .pure' r
    refine .ite (fun _ => ((spent_counts w _).more (Nat.le_add_left ..)).bind ?_) fun _ => .pure' r
    intro z _ e
    have r' := same r e
    exact .ite (fun _ _ => .pure' r') fun _ => .pure' r'
  case closeRun => exact follows (by rfl) _ _ _ (by trivial) (by exact plain ..)
  case closeAttempt i x => cases item _ x; exacts [.pure' r, pass _]
  case drop i k x => cases item _ x; exacts [.pure' r, pass _]
  case restart => exact follows (by rfl) _ _ _ (by trivial) (by exact plain ..)
end ExactSeeds.Robust.Join.Proof.Counting
