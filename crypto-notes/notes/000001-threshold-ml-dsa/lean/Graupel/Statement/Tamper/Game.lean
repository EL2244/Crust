import Graupel.Statement.Reductions.Outer
/-! # Graupel after a tampered key generation: the game

The adversary sees the dealer's public output and the states of the corrupt parties. It may then change the dealt values
once. It adds any values to the halves c0 of the table, and it moves Γ by a short integer vector. It adds any values to
the honest parties' shares, or it names the whole part of each share that does not read the key, so that party i holds
a named value plus the multiple away i of ok. It picks the keys of pairs with a corrupt party and the handle of the
sharing. No honest party runs a step before the change, and the parties then run on the changed values.

A forgery counts only if each row of the changed table has a short error. The game reads this test with the dealer's
secrets, and no party runs it. Honest parties go on signing on a table that fails it, and the claims then say nothing.
Graupel/Keygen/Checks bounds the checks of the real protocol, and Graupel/Keygen/Whole joins them to IdealKeygen.Game.

The moves of Γ and of the seed values are names, which reach no party. They say against which payloads the test measures
the errors. A value that is added to a seed row moves the generator's seed. The row has no error beside its value w, so
it passes if the added value is m / tp for the named move m, and w + m is short. Section 8 of proofs/graupel.md takes m as the centred
product of tp and the added value, and Premise.SeedRule shows that on keys that pass the test the two rules pass the same changes.

The dealer, the parties' steps, the caps and the counts of signed messages are those of Game. There is one key generation
with no second try, and one change serves all honest parties. The seeds of A and of the table, t, the halves c1, the
signing key, ok, the lock secrets and sk apart from its seed values stay the dealer's, so the public key does not move.

Not covered here: the protocol of key generation, and these parts of the ideal key generation of proofs/graupel-keygen.md, which
IdealKeygen.Game takes up.
* The seeds of A and of the table are shown first, and the adversary then moves the centre of Γ by a real vector.
* Γ is rounded at width 2.00172 with the cut 28. Here the width is 2 and the cut is 27.
* The errors have width 3.2. Here the width is 4.53.
* A seed row holds a uniform seed, a draw of width 3.2 and a rest from a sampler that reads the seed, with an abort at
  a coefficient above 5,735. Here the seed values are Gaussian of width 284.3.
* Random functions stand for the PRF under honest keys. Here the PRF is real, and the bounds pay its term.

IdealKeygen/Game takes up the first, third and fourth parts, for the count at a true release, and names what differs there. -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold

/-- An integer vector of Euclidean norm at most 11,900. -/
abbrev Near := {d : Gamma // ∑ k, d k ^ 2 ≤ 11900 ^ 2}
/-- The change: the values added to the halves c0 under sk and under ok, the moves of the seed values and of Γ, the values
for the shares with the form in which they are read, the keys for the pairs that hold a corrupt party, and the handle of
the sharing, if the adversary picks one. -/
structure Change where
  (sk : rowsSk.R) (ok : rowsOk.R) (seed : Fin 3 → Parts) (gamma : Near) (whole : Bool) (shares : Party → RQ)
  (keys : Party × Party → Key) (handle : Option Digest)
variable (d : Change)
/-- The table with the added values. -/
def Change.table (T : Table) : Table := { T with bodiesSk := T.bodiesSk + d.sk, bodiesOk := T.bodiesOk + d.ok }
/-- The dealer's keys with this table, the moved seed values and the moved Γ. -/
def Change.moved (κ : Keys) : Keys := { κ with table := d.table κ.table, Γ := κ.Γ + d.gamma, sk := (κ.sk.1, κ.sk.2 + d.seed) }

/-! ## Short errors -/
/-- The coefficients have Euclidean norm at most b. -/
def NormLe (b : ℤ) (v : Parts) : Prop := ∑ a, ∑ k, v a k ^ 2 ≤ b ^ 2
/-- Each value has integer coefficients of norm at most b, and it is 0 on a seed row. The test takes b = 42,200. -/
def ShortRows (l : List Row) (e : RowValues l) (b : ℤ := 42200) : Prop := ∀ i : Fin l.length, ∃ v, NormLe b v ∧
  ((∃ b, l[i].kind = .seed b) → v = 0) ∧ e i = RingSk.reduce _ (RingSk.element v)
/-- The value is the image under f of integer coefficients of norm at most b. -/
def ShortBy {β : Type} (f : Coefficients → β) (e : β) (b : ℤ := 42200) : Prop := ∃ v, ∑ k, v k ^ 2 ≤ b ^ 2 ∧ e = f v
/-- The phase of each row less its payload is short, and the seed values have norm at most 9380 · 284.2. -/
def Short (κ : Keys) : Prop :=
  let e := κ.table.bodiesOk + κ.table.halvesOk * rowsOk.into κ.ok - payloadOk κ.sk κ.s.1 κ.g κ.ok
  ShortRows _ (κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk - payloadSk κ.sk κ.s κ.Γ) ∧
  (∀ b, NormLe 2665796 (κ.sk.2 b)) ∧ ShortRows _ e.1 ∧ ShortBy ringElement e.2.1 ∧ (∀ j, ShortBy ringElement (e.2.2.1 j)) ∧
  ∀ r, ShortBy LockRing.element (e.2.2.2 r)
/-- For all dealt keys but a set of chance ε, the evaluator is right after each change that leaves the errors short. -/
def Correct (E : Evaluator) (ε : ℝ) : Prop :=
  keyGenDist.toOuterMeasure {κ | ∃ d : Change, Short (d.moved κ) ∧ ¬ E.Right (d.moved κ)} ≤ .ofReal ε

/-! ## The game -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The dealer of Game, which here returns all its keys with the parties' states. -/
def dealer : Prog Oracle Oracle.Ans (Keys × (Party → State E)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure (κ, fun i => ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k,
    fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩)
/-- The value at the point of party i of the polynomial that is 1 at 0 and 0 at the points of the corrupt parties. -/
def away (i : Party) : ZQ := ∏ j ∈ C, (1 - Ring.inverse ((j.val + 1 : ℕ) : ZQ) * (i.val + 1 : ℕ))
/-- The new share of party i, for the key X and the old share x. The named value is added to the old share, or it is the
whole part of the new share that does not read the key. -/
def Change.share (X : RQ) (i : Party) (x : RQ) : RQ := (if d.whole then away C i • X else x) + d.shares i
/-- The state of party i after the change. The handle is the picked one, or else the hash of the changed table. -/
def Change.state (X : RQ) (i : Party) (s : State E) : State E := let p := s.secrets; let t := d.table p.table
  { s with secrets := { p with table := t, share := d.share C X i p.share
                               handle := d.handle.getD (F.hash (.sharing t.toPublished T N))
                               keys := fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else p.keys j } }
/-- The log and all states after the change. -/
def Change.config (κ : Keys) (g : Config (scheme F T N)) : Config (scheme F T N) :=
  ⟨{ g.log with pub := d.table g.log.pub }, fun i => d.state F T N C (ringElement κ.ok) i (g.state i), g.shared⟩
/-- The replies R, and an empty reply to a call that names a change. -/
abbrev Named {Q : Type} (R : Q → Type) (D : Type) : Q ⊕ D → Type := Two R fun _ => Unit
/-- The reply to a message that comes before the change. Calls of oracles are answered at all times. -/
def refusal : (x : Move (scheme F T N)) → x.Reply
  | .oracle z => z.dist.support_nonempty.some | .step .. | .corrupt _ => none | .ideal _ x => x.elim
/-- The game's answers. The state says whether the change was made, and it holds the keys and the state of Game. Only the
first change counts. -/
def answer : (x : Move (scheme F T N) ⊕ Change) → Bool × Keys × Config (scheme F T N) →
    Prog Oracle Oracle.Ans (Named (Moves F T N) Change x × Bool × Keys × Config (scheme F T N))
  | .inl x, s => if s.1 ∨ x.isOracle then (fun r => (r.1, s.1, s.2.1, r.2)) <$> (model F T N).answer x s.2.2
      else pure (refusal F T N x, s)
  | .inr d, s => pure ((), if s.1 then s else (true, d.moved s.2.1, d.config F T N C s.2.1 s.2.2))
/-- An adversary makes the moves of Game, and it names a change. -/
abbrev Adversary := Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) (Forgery types)
/-- What the adversary is shown, the keys, and the first state of Game. -/
def opening : Prog Oracle Oracle.Ans (Given E × Keys × Config (scheme F T N)) :=
  (fun y => ((y.1.table, fun i => if i ∈ C then some (y.2 i) else none), y.1, ⟨⟨y.1.table, C.toList.map .corrupt⟩, y.2, ()⟩)) <$>
    dealer F T N
/-- The chance that A makes a change that leaves all errors short, and then forges. -/
def forge (moment : Moment) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C) (false, y.2)
  (fun forged => r.2.1 ∧ Short r.2.2.1 ∧ forged) <$> goal F T N moment r.1 r.2.2.2
end Graupel.Tamper
