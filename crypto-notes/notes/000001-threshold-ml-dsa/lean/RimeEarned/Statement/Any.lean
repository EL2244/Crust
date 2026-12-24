import RimeEarned.Statement.Game
import RimeCapped.Statement.Any.Continuous
import RimeCapped.Statement.Any.Rows
/-! # Any signer set: the game with earned responses, the reduction and Theorem 1

The game is that of RimeCapped/Statement/Any/Game, with the changes of Statement/Game at each holder. A request names the party to which it goes and its caller
there, so each holder has credits of its own. If late is set, the check on a rest runs at the Open that names its set, as (E2) does, and nowhere else. -/
noncomputable section
namespace RimeEarned.AnySet
open Classical Finset Function Common RimeCapped Row
open RimeCapped.Any (Party Masked Input Key Checks Keyed Released respond)
variable {G : Sharing} {U : Type} (pr : Price) (D : Any.Draws G)

inductive Request (G : Sharing) (U : Type)
  | base (u : Party G × U) (m : Any.Move G) | respond (u : Party G × U) (h : ℕ) (js : List (Fin G.ρ.K)) | copy (u : Party G × U) (v : ℕ)
abbrev Request.Reply : Request G U → Type | base _ m => m.Reply D | respond .. => Answer Masked | copy .. => Unit
def Request.isOracle : Request G U → Bool | base _ m => m.isOracle | _ => false
def Request.isOpen (i : Party G) : Request G U → Bool | base u (.open ..) => u.1 = i | _ => false
def Request.isCopy : Request G U → Bool | copy .. => true | _ => false
abbrev Attacker (U : Type) := Input G → Prog (Request G U) (Request.Reply D) Forgery
abbrev Purses (G : Sharing) (U : Type) := Purse G.ρ.K (Party G × U)

/-! ## The holders -/
/-- (E0). A Commit names its party twice, and the names must agree. -/
def turned (p : Purses G U) (u : Party G × U) : (m : Any.Move G) → Option (m.Reply D)
  | .commit i => if i = u.1 then none else some none
  | .open h .. => if p.Owns h u then none else some none
  | .refine h .. => if p.Owns h u then none else some none
  | .reveal h .. => if p.Owns h u then none else some none
  | .sign h .. => if p.Owns h u then none else some none
  | .expire h => if p.Owns h u then none else some ()
  | .respond .. => some none
  | _ => none
def after (p : Purses G U) (u : Party G × U) : (m : Any.Move G) → m.Reply D → Purses G U
  | .commit _, r => if r.isSome then p.born u else p
  | .open .., r => if r.isSome then p.earn pr u else p
  | _, _ => p
variable (late : Bool) (a : Rho × Mat) (key : Key G) (checks : Checks G)
/-- The steps of the base, with no (C2) at Open, and with (E2) there if late is set. -/
def step : (m : Any.Move G) → Any.State G → Any.Code D (m.Reply D × Any.State G)
  | .open h S list sums, s => s.take D h fun i => fun
    | .committed u => do
      let gid ← need s.gid
      test ((∃ n, S.at n = i ∧ list n = (u.cm, u.cm')) ∧ (late → G.check (key.rest i S) (checks i)))
      let v : Any.Opened G := ⟨u, (s.books i).next, S, list, sums, ← Any.Code.ask D (.view gid S list sums)⟩
      pure (u.sd, s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
    | _ => failure
  | m, s => Any.answer D a key m s
/-- One masked response, which the game counts at the holder i. -/
def give (h : ℕ) (i : Party G) (v : Any.Opened G) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) (j : Fin G.ρ.K) :
    StateT (Any.State G) (Any.Step D) Masked := fun s => do
  let r ← need (ready j)
  pure (← respond D i key v j r, s.put h i (.flagged v ready) ((s.books i).answered (v.first + j) r.1.I r.1.c))
def party : (m : Request G U) → Any.State G × Purses G U → Any.Code D (m.Reply D × Any.State G × Purses G U)
  | .base u m, (s, p) =>
    (turned D p u m).elim ((fun r => (r.1, r.2, after pr D p u m r.1)) <$> step D late a key checks m s) fun no => pure (no, s, p)
  | .respond u h js, (s, p) => if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
    (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take D h fun i => fun
      | .flagged v ready => do test (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (give D key h i v ready)).run s
      | _ => failure
  | .copy u v, (s, p) => pure ((), s, p.copy pr u v)
def start : Any.State G × Purses G U := (⟨none, none, [], fun _ => .empty, [], []⟩, .empty)

/-! ## The game -/
/-- The wins of the base, on runs in which at most Q_a attempts passed Open at each holder and at most cp credits were copied in all. No party keeps or enforces
these counts, Open needs no approval, and nothing is claimed on other runs. The win asks that all checks pass only if they run at key generation. -/
def play (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s, p) ← (𝒜 (a, key.shown, checks)).serve (party pr D late a key checks) start
  s.key.elim (pure False) fun t => (((¬ late → key.Passes checks) ∧ (∀ i, (s.books i).att ≤ G.ρ.Qa) ∧ p.copies ≤ cp) ∧ ·) <$>
    forged (Any.Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
def chance (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (play pr D late cp w 𝒜))
def Counted (𝒜 : Attacker D U) (q n : ℕ) : Prop := ∀ y, Law.Calls Request.isOracle (𝒜 y) q ∧ Law.Calls (!·.isOracle) (𝒜 y) n
/-- The chance that some rest of a holder fails its check. -/
def fails : ℝ := (mean D.key fun k => mean D.checks fun s => ind ¬ k.Passes s).toReal

/-! ## The reduction -/
def marks (f : ℕ → Fin G.ρ.K → Bool) : (m : Any.Move G) → m.Reply D → ℕ → Fin G.ρ.K → Bool
  | .sign h .., r => update f h (r.getD fun _ => false)
  | .open h .., _ | .refine h .., _ | .reveal h .., _ | .expire h, _ => update f h fun _ => false
  | _, _ => f
def layer : (m : Request G U) → Seen G.ρ.K (Party G × U) → Prog (Any.Move G) (Any.Move.Reply D) (m.Reply D × Seen G.ρ.K (Party G × U))
  | .base u m, (p, f) => (turned D p u m).elim ((fun r => (r, after pr D p u m r, marks D f m r)) <$> call m) fun no => pure (no, p, f)
  | .respond u h js, (p, f) => if ¬ p.Owns h u then pure (.refused, p, f) else if p.Short pr u js then pure (.wait, p, f) else
    if p.Room pr h js ∧ ∀ j ∈ js, f h j then
      (fun z => (.sent z.reduceOption, p.pay pr h u js, f)) <$> js.mapM fun j => call (Any.Move.respond h j)
    else (fun _ => (.refused, p, update f h fun _ => false)) <$> call (Any.Move.expire h)
  | .copy u v, (p, f) => pure ((), p.copy pr u v, f)
/-- **The adversary against two counts.** -/
def toCounts (𝒜 : Attacker D U) : Any.Adversary D := fun y => Prod.fst <$> (𝒜 y).serve (layer pr D) (.empty, fun _ _ => false)

/-! ## The claims -/
/-- **The counting lemma at each holder.** -/
def Counts : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) late a key checks (B : Prog (Request G U) (Request.Reply D) Forgery),
  Leaves (fun r => ∀ i, let b := r.2.1.books i; pr.D * b.res ≤ b.att + r.2.2.copies * pr.C ∧ b.res ≤ pr.cap * (b.att / G.ρ.K))
    (B.serve (party pr D late a key checks) start)
/-- **A rationed adversary keeps the counts,** at each holder i to which its callers together send at most o requests for Open. -/
def Rationed : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) late a key checks (B : Prog (Request G U) (Request.Reply D) Forgery) i o cp,
  Law.Calls (Request.isOpen i) B o → Law.Calls Request.isCopy B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve (party pr D late a key checks) start) t).support, (r.1.2.1.books i).att ≤ G.ρ.K * o ∧ r.1.2.2.copies ≤ cp
/-- **From earned responses to two counts.** A late check costs the chance that some rest fails it. -/
def ToCounts : Prop := ∀ (G : Sharing) pr cp, Earned G.ρ pr cp → 0 ≤ G.ρ.pool1 → 0 ≤ G.ρ.pool2 → ∀ (D : Any.Draws G) (U : Type) (𝒜 : Attacker D U),
  (∀ late w, chance pr D late cp w 𝒜 ≤ (if late then fails D else 0) + Any.chance D w (toCounts pr D 𝒜)) ∧
    ∀ q n, Counted D 𝒜 q n → Any.Counted D (toCounts pr D 𝒜) q (pr.cap * n)
/-- **Theorem 1 for any signer set,** with its second and third remark, and on grid pieces also from MLWE with continuous errors. -/
def Unforgeable : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Earned G.ρ pr cp → ∀ D : Any.Draws G, D.Near κ → ∀ (U : Type) w (𝒜 : Attacker D U) q n,
  Counted D 𝒜 q n → let B := Any.front D (toCounts pr D 𝒜); let target := World.rom.stmsis65 (Any.toTarget D B)
    chance pr D false cp w 𝒜 ≤ Any.bound (G := G) κ ℓ w q (pr.cap * n) (Any.keyTerm D w B) target ∧ (¬ G.stock →
      chance pr D false cp w 𝒜 ≤ Any.bound (G := G) κ ℓ w q (pr.cap * n) ((1 + 1 / 2 ^ 14) * Any.continuousTerm D w B) target)
/-- The calls of H of the solver of SelfTargetMSIS and of the distinguisher for stock pieces. Work is not counted. -/
def Hosts : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Earned G.ρ pr cp → ∀ (D : Any.Draws G) (U : Type) w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
  ∀ a t, let B := Any.front D (toCounts pr D 𝒜); let m := q + 2 * (pr.cap * n) + 2 * Any.holders G * G.ρ.Qa
    Law.Calls (fun _ => true) (Any.toTarget D B a t) (m + 3) ∧ Law.Calls (fun _ => true) (Any.toStock D w B a t) (m + 7)
/-- **The bound in numbers,** at the rows of the specification under two counts that have no ledger and one slot for each attempt (rows 3 and 10 to 18). They are not
the rows of section 6. It holds on runs within the row's Q_a alone, which about 2 Q_a/K moves pass, and Q_a is 2^44 at rows 16, 17 and 18 and at most 2^33 at the
others. The least prices that rows 16, 17 and 18 bear are 4, 6 and 12, above those of the rule of section 6, so signers would open spare sessions. No row bears the
form with no credit. -/
def Figures : Prop := ∀ r ∈ Any.rows, ∀ t : Any.Tests r, t.Sound → ∀ C pr cp, Earned (r.row t) pr cp → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Any.Draws (r.sharing t C), D.Near (r.choice nonce finer) → ∀ (U : Type) w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
    Any.hashes (r.sharing t C) q (pr.cap * n) ≤ 2 ^ 128 → pr.cap * n ≤ 2 ^ 64 → let B := Any.front D (toCounts pr D 𝒜)
    chance pr D false cp w 𝒜 ≤ 1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (Any.keyTerm D w B ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (Any.toTarget D B) ^ r.power)
end RimeEarned.AnySet
