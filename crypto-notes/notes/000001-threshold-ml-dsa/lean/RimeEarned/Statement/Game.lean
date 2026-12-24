import RimeEarned.Statement.Credit
import RimeCapped.Statement.Continuous
/-! # One signer set: the game with earned responses, the reduction and Theorem 1

The game is that of RimeCapped/Statement/Game, with its ideal key, oracles and wins. Commit, Refine, Reveal, Sign and Expire run the code of that file. Open and
Respond are new. The books of that file serve as the game's counts of attempts and responses, and no test of the party reads them. -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Common RimeCapped Row
variable {ρ : Row} {U : Type} (pr : Price) (D : Draws ρ)

/-- A request of the base from the caller u, Respond on a list of attempts, and a copy of a credit (third remark). -/
inductive Request (ρ : Row) (U : Type)
  | base (u : U) (m : Move ρ) | respond (u : U) (h : ℕ) (js : List (Fin ρ.K)) | copy (u : U) (v : ℕ)
abbrev Request.Reply : Request ρ U → Type | base _ m => m.Reply D | respond .. => Answer (Vec 5 ℤ) | copy .. => Unit
def Request.isOracle : Request ρ U → Bool | base _ m => m.isOracle | _ => false
def Request.isOpen : Request ρ U → Bool | base _ (.open ..) => true | _ => false
def Request.isCopy : Request ρ U → Bool | copy .. => true | _ => false
abbrev Attacker (U : Type) := (Rho × Mat) × List ρ.Samples → Prog (Request ρ U) (Request.Reply D) Forgery

/-! ## The party -/
/-- (E0): the refusal that leaves the state as it is, if there is one. The Respond on one attempt of lean/RimeCapped/Statement/Game.lean is no request of this form. -/
def turned (p : Purse ρ.K U) (u : U) : (m : Move ρ) → Option (m.Reply D)
  | .open h .. => if p.Owns h u then none else some none
  | .refine h .. => if p.Owns h u then none else some none
  | .reveal h .. => if p.Owns h u then none else some none
  | .sign h .. => if p.Owns h u then none else some none
  | .expire h => if p.Owns h u then none else some ()
  | .respond .. => some none
  | _ => none
/-- A Commit that passes keeps its caller, and an Open that passes raises the credit. -/
def after (p : Purse ρ.K U) (u : U) : (m : Move ρ) → m.Reply D → Purse ρ.K U
  | .commit, r => if r.isSome then p.born u else p
  | .open .., r => if r.isSome then p.earn pr u else p
  | _, _ => p
variable (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)
/-- The steps of the base, with no (C2) at Open. -/
def step : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)
  | .open h list S, s => s.take D h fun
    | .committed u => do
      let gid ← need s.gid; test (list i = (u.cm, u.cm'))
      let v : Opened ρ := ⟨u, s.books.next, list, S, ← Code.ask D (.view gid list S)⟩
      pure (u.sd, { s with sessions := s.sessions.set h (.opened v), books := (s.books.opened ρ.ns).drawn ρ.K })
    | _ => failure
  | m, s => answer D i a x m s
/-- One response, which the game counts. -/
def give (first : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) (j : Fin ρ.K) : StateT (State ρ) (Step D) (Vec 5 ℤ) := fun s => do
  let r ← need (ready j)
  pure (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (first + j) r.I r.c })
/-- Each request is one act. Respond tests (E0) and (E1) before it takes the state, and a failure after that erases the state. -/
def party : (m : Request ρ U) → State ρ × Purse ρ.K U → Code D (m.Reply D × State ρ × Purse ρ.K U)
  | .base u m, (s, p) => (turned D p u m).elim ((fun r => (r.1, r.2, after pr D p u m r.1)) <$> step D i a x m s) fun no => pure (no, s, p)
  | .respond u h js, (s, p) => if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
    (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take D h fun
      | .flagged first ready => do test (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (give D x first ready)).run s
      | _ => failure
  | .copy u v, (s, p) => pure ((), s, p.copy pr u v)
def start : State ρ × Purse ρ.K U := (⟨none, none, [], .empty, [], []⟩, .empty)

/-! ## The game -/
/-- The wins of the base, on runs in which at most Q_a attempts passed Open and at most cp credits were copied. No party keeps or enforces these counts, Open needs no
approval, and nothing is claimed on other runs. -/
def play (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
    let (o, s, p) ← (𝒜 (a, checks)).serve (party pr D i a x) start
    s.key.elim (pure False) fun t => ((s.books.att ≤ ρ.Qa ∧ p.copies ≤ cp) ∧ ·) <$> forged (Code.hash D) (.of a t) o fun _ input =>
      if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
def chance (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (play pr D i cp w 𝒜))
/-- The adversary makes at most q calls of the hashes and at most n other moves. -/
def Counted (𝒜 : Attacker D U) (q n : ℕ) : Prop := ∀ y, Law.Calls Request.isOracle (𝒜 y) q ∧ Law.Calls (!·.isOracle) (𝒜 y) n

/-! ## The reduction -/
/-- The flags of a state are those that Sign showed, until another step takes the state. -/
def marks (f : ℕ → Fin ρ.K → Bool) : (m : Move ρ) → m.Reply D → ℕ → Fin ρ.K → Bool
  | .sign h _, r => update f h (r.getD fun _ => false)
  | .open h .., _ | .refine h .., _ | .reveal h .., _ | .expire h, _ => update f h fun _ => false
  | _, _ => f
/-- The layer keeps the purse from requests and replies alone. It passes a Respond on as one request for each attempt, or as Expire. -/
def layer : (m : Request ρ U) → Seen ρ.K U → Prog (Move ρ) (Move.Reply D) (m.Reply D × Seen ρ.K U)
  | .base u m, (p, f) => (turned D p u m).elim ((fun r => (r, after pr D p u m r, marks D f m r)) <$> call m) fun no => pure (no, p, f)
  | .respond u h js, (p, f) => if ¬ p.Owns h u then pure (.refused, p, f) else if p.Short pr u js then pure (.wait, p, f) else
    if p.Room pr h js ∧ ∀ j ∈ js, f h j then
      (fun z => (.sent z.reduceOption, p.pay pr h u js, f)) <$> js.mapM fun j => call (Move.respond h j)
    else (fun _ => (.refused, p, update f h fun _ => false)) <$> call (Move.expire h)
  | .copy u v, (p, f) => pure ((), p.copy pr u v, f)
/-- **The adversary against two counts.** -/
def toCounts (𝒜 : Attacker D U) : Adversary D := fun y => Prod.fst <$> (𝒜 y).serve (layer pr D) (.empty, fun _ _ => false)

/-! ## The claims -/
/-- There is no ledger, a slot is one attempt, and the count Q of the row covers the responses. The party's code reads neither Q_a nor Q. -/
def Earned (ρ : Row) (pr : Price) (cp : ℕ) : Prop := ρ.υ1 = 0 ∧ ρ.υ2 = 0 ∧ ρ.ns = ρ.K ∧ 1 ≤ pr.cap ∧ pr.Covers ρ.K ρ.Qa cp ρ.Q
/-- **The counting lemma in the game,** against any caller and on any answers of the oracles. -/
def Counts : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (U : Type) i a x (B : Prog (Request ρ U) (Request.Reply D) Forgery),
  Leaves (fun r => let b := r.2.1.books; pr.D * b.res ≤ b.att + r.2.2.copies * pr.C ∧ b.res ≤ pr.cap * (b.att / ρ.K)) (B.serve (party pr D i a x) start)
/-- **A rationed adversary keeps the counts.** If its callers together send at most o requests for Open and cp copies, each run that can occur has at most K o attempts. So the condition in the
win is idle if K o ≤ Q_a. -/
def Rationed : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (U : Type) i a x (B : Prog (Request ρ U) (Request.Reply D) Forgery) o cp,
  Law.Calls Request.isOpen B o → Law.Calls Request.isCopy B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve (party pr D i a x) start) t).support, r.1.2.1.books.att ≤ ρ.K * o ∧ r.1.2.2.copies ≤ cp
/-- **From earned responses to two counts,** with no loss in the chance. A move becomes at most cap moves. -/
def ToCounts : Prop := ∀ ρ pr cp, Earned ρ pr cp → 0 ≤ ρ.pool1 → 0 ≤ ρ.pool2 → ∀ (D : Draws ρ) (U : Type) (𝒜 : Attacker D U),
  (∀ i w, chance pr D i cp w 𝒜 ≤ RimeCapped.chance D i w (toCounts pr D 𝒜)) ∧
    ∀ q n, Counted D 𝒜 q n → RimeCapped.Counted D (toCounts pr D 𝒜) q (pr.cap * n)
/-- **Theorem 1 for one signer set,** with its second and third remark, and on grid pieces also from MLWE with continuous errors. -/
def Unforgeable : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ (U : Type) i w (𝒜 : Attacker D U) q n,
  Counted D 𝒜 q n → let B := front D i (toCounts pr D 𝒜); let target := World.rom.stmsis65 (toTarget D B)
    chance pr D i cp w 𝒜 ≤ bound κ D w q (pr.cap * n) (keyTerm D w B) target ∧
      (¬ ρ.stock → chance pr D i cp w 𝒜 ≤ bound κ D w q (pr.cap * n) ((1 + 1 / 2 ^ 14) * continuousTerm D w B) target)
/-- The calls of H of the solver of SelfTargetMSIS and of the distinguisher for stock pieces. Work is not counted. -/
def Hosts : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ (D : Draws ρ) (U : Type) i w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
  ∀ a t, let B := front D i (toCounts pr D 𝒜); let m := q + 2 * (pr.cap * n) + ρ.Qa
    Law.Calls (fun _ => true) (toTarget D B a t) (m + 3) ∧ Law.Calls (fun _ => true) (toStock D w B a t) (m + 7)
end RimeEarned
