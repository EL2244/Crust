import Common.OracleGames.Statement.Base
/-! # The counts of calls count the calls of runs

A count that is too strict shrinks the set of adversaries that a bound covers, and no proof fails. So each count is tied here,
in both directions, to a counter that a host keeps, or to a count that is tied already. -/
noncomputable section
namespace Common.Tally
open Classical
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The host h, with a counter of the calls that o marks. -/
def tally (o : Q → Bool) (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ × ℕ) : PMF (R x × σ × ℕ) :=
  (h x s.1).map fun r => (r.1, r.2, if o x then s.2 + 1 else s.2)
/-- Under each host, each run ends with a result and a counter that meet P. -/
def Runs (o : Q → Bool) (p : Prog Q R α) (P : α → ℕ → Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, ∀ r ∈ (lawWith (tally o h) p (s, 0)).support, P r.1 r.2.2
/-- The same program with any distributions at its draws. -/
inductive Redrawn : Prog Q R α → Prog Q R α → Prop
  | ret (a : α) : Redrawn (.ret a) (.ret a)
  | draw {β : Type} (p p' : PMF β) {k k'} : (∀ b, Redrawn (k b) (k' b)) → Redrawn (.draw p k) (.draw p' k')
  | ask (x : Q) {k k'} : (∀ r, Redrawn (k r) (k' r)) → Redrawn (.ask x k) (.ask x k')
/-- **Counts are counters.** Law.Calls and Law.Spends read the counter, if each call has an answer. Prog.Calls and Leaves
read it under all distributions of the draws. -/
def Counters : Prop := ∀ (Q α : Type) (R : Q → Type) (o : Q → Bool) (p : Prog Q R α) (n : ℕ),
  ((∀ x, Nonempty (R x)) → (Law.Calls o p n ↔ Runs o p fun _ c => c ≤ n) ∧
    (∀ P, Law.Spends o p n P ↔ Runs o p fun a c => c ≤ n ∧ P a (n - c)) ∧
    ∀ P, Leaves P p ↔ ∀ p', Redrawn p p' → Runs o p' fun a _ => P a) ∧
  (p.Calls o n ↔ ∀ p', Redrawn p p' → Law.Calls o p' n)

/-- A program on the first of two families of calls. -/
def left (p : Prog Q' R' α) : Prog (Q' ⊕ Q) (Two R' R) α := p.via fun y => call (R := Two R' R) (.inl y)
/-- The host that answers messages as h does, and leaves the calls that o marks open. -/
def opened (o : Q → Bool) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : Prog (Q' ⊕ Q) (Two R' R) (R x × σ) :=
  if o x then (·, s) <$> call (R := Two R' R) (.inr x) else left (h x s)
/-- **Hosts.** A plain routine draws nothing, has at most k calls and no unmarked one. A pointwise host answers a marked
call by such a routine that ends in the same state. Its own calls are those of the run in which marked calls stay open. -/
def Hosts : Prop := ∀ (Q Q' α σ : Type) (R : Q → Type) (R' : Q' → Type) o o' (h : (x : Q) → σ → Prog Q' R' (R x × σ))
  (p : Prog Q R α) (k : ℕ), (Law.Plain o p k ↔ NoDraw p ∧ p.Calls (fun _ => true) k ∧ p.Calls (!o ·) 0) ∧
  (Law.Pointwise o o' k h ↔ ∀ x s, o x → Law.Plain o' (h x s) k ∧ Leaves (·.2 = s) (h x s)) ∧
  ∀ s, Law.Own o o' h p s k ↔ Law.Calls (Sum.elim o' fun _ => false) (p.serve (opened o h) s) k
/-- **Coins.** The counts for programs with coins are the counts of these programs as programs with draws. -/
def Coins : Prop := ∀ (Q Q' α σ : Type) (R : Q → Type) (R' : Q' → Type) o o' (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ))
  (p : Coin.Prog Q R α) (k : ℕ), (p.Calls o k ↔ (ofCoins p).Calls o k) ∧ (Plain o p k ↔ Law.Plain o (ofCoins p) k) ∧
  (∀ P, Spends o p k P ↔ Law.Spends o (ofCoins p) k P) ∧
  (Pointwise o o' k h ↔ Law.Pointwise o o' k fun x s => ofCoins (h x s)) ∧
  ∀ s, Own o o' h p s k ↔ Law.Own o o' (fun x s => ofCoins (h x s)) (ofCoins p) s k

/-- A draw, a marked call, an unmarked one, and a second marked call on the answer true alone. -/
def mixed : Prog Bool (fun _ => Bool) Unit :=
  .draw (unif Bool) fun _ => .ask true fun _ => .ask false fun r => if r then .ask true fun _ => .ret () else .ret ()
/-- A call on a branch of probability zero. -/
def ghost : Prog Bool (fun _ => Bool) Unit := .draw (.pure false) fun b => if b then .ask true fun _ => .ret () else .ret ()
/-- **Small cases.** Both counts are met at two marked calls and one unmarked call, and not below. They differ on a branch of
probability zero. A program with calls alone draws nothing, and a draw after one of two answers counts. -/
def Small : Prop := (mixed.Calls id 2 ∧ ¬ mixed.Calls id 1 ∧ mixed.Calls (!·) 1 ∧ ¬ mixed.Calls (!·) 0) ∧
  (Law.Calls id mixed 2 ∧ ¬ Law.Calls id mixed 1 ∧ Law.Calls (!·) mixed 1 ∧ ¬ Law.Calls (!·) mixed 0) ∧
  (Law.Calls id ghost 0 ∧ ¬ ghost.Calls id 0 ∧ ghost.Calls id 1) ∧
  NoDraw (.ask true fun _ => .ask false .ret : Prog Bool (fun _ => Bool) Bool) ∧
  ¬ NoDraw (.ask true fun r => if r then sample (.pure r) else .ret r : Prog Bool (fun _ => Bool) Bool) ∧
  ∀ (Q α : Type) (R : Q → Type) (p : Prog Q R α), NoDraw p → ∀ g, ∃ a, fixed g p = .pure a
end Common.Tally
