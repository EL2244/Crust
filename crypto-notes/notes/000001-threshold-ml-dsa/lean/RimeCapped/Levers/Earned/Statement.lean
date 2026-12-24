import RimeEarned.Statement.Credit
import RimeCapped.Levers.Statement.Rows
/-! # Earned responses with levers, for one signer set

This is Theorem 1 of proofs/rime-earned.md for one signer set, with the levers of proofs/rime-capped-levers.md, at rows 1 and 2 of specs/rime-earned.md. The game is that of
RimeCapped/Levers/Statement/Game, and the credit, Open and Respond are those of RimeEarned/Statement/Game. The books serve as the game's counts, and no
test of the party reads them. **Q_a is a count of the game. No party stops at it, Open needs no approval, and nothing is claimed on runs that pass it or that copy more than
cp credits.** Rationed shows that the condition is idle for an adversary that sends at most Q_a/K requests for Open and makes at most cp copies. 2^41 Opens pass the count at row 1 and
2^38 at row 2, and neither row bears a copy.

*What the bound rests on.* It is the bound of RimeCapped/Levers/Statement.lean with its limits, at four times the moves: an ideal key, typed random oracles, classical
calls, one fixed honest party, MLWE and SelfTargetMSIS with two hash calls, times the flip under a pick in the released win. Both rows have grid pieces, so they end at MLWE with
a rounded secret at the widths 5.19 and 1.72, an assumption of its own, with a distinguisher that is a formula. The bound in numbers (Figures) stays above 2^-124 over the pass rate of the key check, which is estimated.
AnyRate of Plain/Statement lies below 1 with no estimate of this rate, at small advantages. The reductions also run Off, the moves of candidates, the score, the filters, the admission, the samplers and the key checks, and
no work is counted. The released win
excuses each pick whose flag was sent set, and waits and the cap of four leave such picks by design.

*What the types give.* No state is copied, each request is one act, a credit starts at 0 and passes to no other caller, fresh bytes are fresh, samples of the key check are independent, and a state keeps the bytes of its
file. An admission and a check that pass nothing are sound too. Witness/SignClaims plays sessions to a signature.

*What is left out.* Corollary 1, each κ₀ but 130, rows 3 and 4 of the proof, figures at continuous errors, any T of N (in the folder Any), rows with no check, ML-DSA-87's format, the key on small groups, key generation on messages, adaptive corruption,
the new values in the label of the token, the duties for progress and Table 8 of the proof. -/
noncomputable section
namespace RimeCapped.Levers.Earned
open Classical Finset Function Real Common Levers.Row
open RimeEarned (Price Purse Answer Seen)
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
/-- (E0): the refusal that leaves the state as it is, if there is one. The base's Respond on one attempt is no request of this form. -/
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
  | .open h F list S, s => s.take D h fun
    | .committed u => do
      let gid ← need s.gid; let t ← need s.key; test (list i = (u.cm, u.cm'))
      let fd : Dig ← Code.ask D (.file gid F)
      let v : Opened ρ := ⟨u, s.books.next, list, S, ← Code.ask D (.view gid fd list S), (a, t), F⟩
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
def Priced (ρ : Row) (pr : Price) (cp : ℕ) : Prop := ρ.υ1 = 0 ∧ ρ.υ2 = 0 ∧ ρ.ns = ρ.K ∧ 1 ≤ pr.cap ∧ pr.Covers ρ.K ρ.Qa cp ρ.Q
/-- **The counting lemma in the game,** against any caller and on any answers of the oracles. -/
def Counts : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (U : Type) i a x (B : Prog (Request ρ U) (Request.Reply D) Forgery),
  Leaves (fun r => let b := r.2.1.books; pr.D * b.res ≤ b.att + r.2.2.copies * pr.C ∧ b.res ≤ pr.cap * (b.att / ρ.K)) (B.serve (party pr D i a x) start)
/-- **A rationed adversary keeps the counts.** -/
def Rationed : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (U : Type) i a x (B : Prog (Request ρ U) (Request.Reply D) Forgery) o cp,
  Law.Calls Request.isOpen B o → Law.Calls Request.isCopy B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve (party pr D i a x) start) t).support, r.1.2.1.books.att ≤ ρ.K * o ∧ r.1.2.2.copies ≤ cp
/-- **From earned responses to two counts,** with no loss in the chance. A move becomes at most cap moves. -/
def ToCounts : Prop := ∀ ρ pr cp, Priced ρ pr cp → 0 ≤ ρ.pool1 → 0 ≤ ρ.pool2 → ∀ (D : Draws ρ) (U : Type) (𝒜 : Attacker D U),
  (∀ i w, chance pr D i cp w 𝒜 ≤ Levers.chance D i w (toCounts pr D 𝒜)) ∧
    ∀ q n, Counted D 𝒜 q n → Levers.Counted D (toCounts pr D 𝒜) q (pr.cap * n)
/-- **Theorem 1 for one signer set,** with its second and third remark, and on grid pieces also from MLWE with continuous errors. -/
def Unforgeable : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Priced ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ (U : Type) i w (𝒜 : Attacker D U) q n,
  Counted D 𝒜 q n → let B := front D i (toCounts pr D 𝒜); let target := World.rom.stmsis65 (toTarget D B)
    chance pr D i cp w 𝒜 ≤ bound κ D w q (pr.cap * n) (keyTerm D w B) target ∧
      (¬ ρ.stock → chance pr D i cp w 𝒜 ≤ bound κ D w q (pr.cap * n) ((1 + 1 / 2 ^ 14) * continuousTerm D w B) target)
/-- The calls of H of the solver of SelfTargetMSIS, of the distinguisher for stock pieces, and of the program inside the one for grid pieces. Work is not counted. -/
def Hosts : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Priced ρ pr cp → ∀ (D : Draws ρ) (U : Type) i w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
  ∀ a t, let B := front D i (toCounts pr D 𝒜); let m := q + 2 * (pr.cap * n) + (2 * ρ.G + 2 ^ 19) * ρ.Qa
    Law.Calls (fun _ => true) (toTarget D B a t) (m + 3) ∧ Law.Calls (fun _ => true) (toStock D w B a t) (m + 7) ∧
      ∀ (S : Source ρ) s, Law.Calls (fun _ => true) (Box.run true S a.2 (Sim.wins w a t (B (a, s)))) (m + 7)

/-! ## Rows 1 and 2 -/
/-- The integers of a row, in the order of Tables 4 to 8 of the specification. No value of a row reads pk, sq, hW, hA or hB: the filters, the list of sets and the
samplers of the specification are not defined here, and enter as premises or free programs. -/
structure Ints where
  (number T b1 bW bA bB L0 L L' L'' m : ℕ) (hW hA hB cW cA cB : ℕ) (d0 cap S0 ng nk nl pk sq K D C lm : ℕ)
  (R1 R2 chi a1 a2 nr fm fe nc lv dl : ℕ) (counts : List ℕ)
def rows : List Ints :=
  [⟨1, 9, 614, 2342, 6185, 22439, 16, 24, 4, 58, 34,
    8, 7, 12, 11114667304062137285, 12030563480259192664, 6739498861050102903,
    4, 300, 80714, 4, 3, 1024, 55296, 1152, 9, 19, 304, 21866,
    28296000, 3107300, 71300, 3380, 4439, 11564189, 50501, 47, 1000000000, 41171, 363,
    [570000000, 451000000, 339000000, 238000000, 160000000, 99300000, 59200000, 32800000, 17300000, 8490000, 3980000, 1750000, 728000, 285000, 106000, 37100, 12200, 3960, 1160, 344, 96, 25, 7, 2, 0]⟩,
   ⟨2, 13, 808, 3383, 8103, 27020, 22, 31, 3, 58, 34,
    9, 8, 11, 9718365657980595992, 10672436395162161442, 7765183326587533556,
    6, 500, 123712, 10, 7, 2048, 55296, 1152, 68, 121, 1936, 24077,
    28296000, 3107300, 58300, 3637, 4651, 12242714, 34918, 48, 1000000000, 53318, 458,
    [566000000, 445000000, 332000000, 233000000, 155000000, 95900000, 56400000, 31100000, 16300000, 7910000, 3660000, 1590000, 654000, 254000, 93100, 32400, 10600, 3330, 970, 289, 79, 21, 5, 1, 0]⟩]
/-- The order a and the split R are those of Table 14 of the specification. -/
def picks : List Picks :=
  [⟨16384, 64, 7.22e-9, [55700, 58800, 61100, 62900, 64400, 65700, 66900, 68000, 69000, 69900, 70700, 71500, 72300, 73100, 74700, 96550],
    [5.703e-1, 4.513e-1, 3.393e-1, 2.382e-1, 1.602e-1, 9.943e-2, 5.931e-2, 3.288e-2, 1.736e-2, 8.530e-3, 4.007e-3, 1.768e-3, 7.396e-4, 2.923e-4, 1.105e-4, 3.975e-5, 1.375e-5, 4.866e-6, 1.680e-6, 6.564e-7, 2.934e-7, 1.618e-7, 1.169e-7, 9.994e-8, 9.011e-8, 6.879e-8, 5.582e-8, 4.624e-8, 3.876e-8, 3.256e-8, 2.722e-8, 2.24e-8, 1.79e-8, 1.39e-8, 1.04e-8, 7.29e-9, 4.39e-9, 1.86e-9, 2.94e-10, 4.39e-13]⟩,
   ⟨16384, 64, 4.53e-8, [70800, 74500, 77300, 79600, 81500, 83200, 84700, 86100, 87300, 88500, 89600, 90600, 91600, 92700, 94600, 121630],
    [5.663e-1, 4.453e-1, 3.322e-1, 2.332e-1, 1.552e-1, 9.603e-2, 5.650e-2, 3.118e-2, 1.636e-2, 7.948e-3, 3.686e-3, 1.607e-3, 6.650e-4, 2.609e-4, 9.726e-5, 3.488e-5, 1.205e-5, 4.166e-6, 1.451e-6, 5.809e-7, 2.647e-7, 1.528e-7, 1.106e-7, 9.568e-8, 9.011e-8, 7.086e-8, 5.820e-8, 4.865e-8, 4.083e-8, 3.440e-8, 2.868e-8, 2.37e-8, 1.91e-8, 1.51e-8, 1.12e-8, 7.75e-9, 4.76e-9, 2.10e-9, 2.83e-10, 5.08e-13]⟩]
/-- The share of keys that pass is an estimate of the same table. -/
def printed : List Printed := [⟨0.747, 2.66, 0.86, 1.0⟩, ⟨0.739, 1.71, 0.86, 1.0⟩]
/-- Off, the score of candidates, the list of nl distinct sets of ranks below 16, the filters, the admission and the key check. -/
structure Programs (r : Ints) where
  (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
  (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin r.nl → Challenge) → Fin r.nl → ℕ) (sets : Fin r.nl ↪ Finset (Fin 16))
  (passes : Challenge → Prop) (admits : Sets true r.m → Challenge → Prop)
  (check : Pair → (Fin r.nc → Option (Sets true r.m × Challenge)) → Prop)
namespace Ints
variable (r : Ints)
def picked : Picks := picks.getD (r.number - 1) default
def shown : Printed := printed.getD (r.number - 1) default
def edge (b : ℕ) : ℕ := min b (r.L - b)
def square (z : ℕ) : ℕ := if z < r.counts.length then r.lv + z * r.dl else r.picked.more.getD (z - r.counts.length) 0
def price : Price := ⟨r.D, r.C, 4⟩
/-- The values of a row at Q_a = 2^44 and Q = ⌊Q_a/D⌋. With υ = 0 no charge reads the peak, so P is one that all c' of 48 terms meet, and the test of the box always passes. -/
abbrev row (t : Programs r) : Row where
  T := r.T; m := r.m; J := 2 ^ 16; K := r.K; ns := r.K; Qa := 2 ^ 44; Q := 2 ^ 44 / r.D; nc := r.nc; Z := 40
  L := r.L.toPNat'; L' := r.L'.toPNat'; L'' := r.L''.toPNat'; nK := 2 ^ 32
  V1 := 2 ^ 40 / r.b1; VA := 2 ^ 40 / r.bA; VB := 2 ^ 40 / r.bB
  NA := 2 ^ 64 / (r.cA * √(2 * π * (2 ^ 40 / r.bA)))
  NA' := 2 ^ 64 / (r.cA * √(2 * π * (2 ^ 40 / r.bA)))
  NB := 2 ^ 64 / (r.cB * √(2 * π * (2 ^ 40 * (r.bB - r.bA) / r.bB ^ 2)))
  score b := min ((r.edge b - r.d0) ^ 3) r.cap
  gain b := r.edge b
  S0 := r.S0; stock := false
  σ1 := √(r.R1 / 2 ^ 20); σ2 := √(r.R2 / 2 ^ 20); υ1 := 0; υ2 := 0
  M := exp (r.lm / 2 ^ 16); η := 0; P := 2401; pool1 := 0; pool2 := 0
  χ := r.chi; ϑ1 := r.a1 / 2 ^ 16 / (r.R1 / 2 ^ 20); ϑ2 := r.a2 / 2 ^ 16 / (r.R2 / 2 ^ 20)
  B := r.nr / 2 ^ 16; Ω0 := r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe)
  level z := √(r.square z / 2 ^ 24); count z := r.counts.getD z 0
  centred := true; L0 := r.L0.toPNat'; V0 := 2 ^ 40 / r.b1; VW := 2 ^ 40 / r.bW
  NW := 2 ^ 64 / (r.cW * √(2 * π * (2 ^ 40 / r.bW)))
  NW' := 2 ^ 64 / (r.cW * √(2 * π * (2 ^ 40 / r.bW)))
  off := t.off; G := r.nl; g := r.ng.toPNat'; k := r.nk.toPNat'
  moves I a n p := if p ∈ I.1 ∧ ∃ i ∈ t.sets n, i.val = nearer I.1 a p then if 0 < within (a p) then 1 else -1 else 0
  fixed i := if i = 0 then 1 else 0
  rate := t.rate; passes := t.passes; admits := t.admits; check := t.check
def choice (nonce finer : ℝ) : Choice where
  ζ := 0.14; ε := 1 / 2 ^ 1500; δ := 1 / 2 ^ 300; ζ' := 1 / 2 ^ 8; g0 := 110
  a := r.picked.a; R := r.picked.R; Γ0 := r.picked.Γ0; d0 := 1 / 2 ^ 57; p z := r.picked.rates.getD z 0
  piece := 2816 / 2 ^ 80; nonce := nonce; finer := finer
def power : ℝ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
end Ints
/-- The premises on the tests. For the filters of the specification the share of fit challenges is measured, and is a premise here. -/
structure Programs.Sound {r : Ints} (t : Programs r) : Prop where
  passes : ∀ c, (r.row t).Fits c → c ∈ Ball
  share : 1 / 2 ^ 11 ≤ fitShare (r.row t)
  admits : ∀ I c, t.admits I c → (r.row t).Admissible I c
  check : ∀ x s, t.check x s → (r.row t).excess (real x) ≤ 0 ∧
    ∀ z < r.counts.length, #{i | ∀ y ∈ s i, (r.row t).Over x ((r.row t).level z) y} ≤ (r.row t).count z
/-- Each row meets the premises of the theorem, with the printed flip. The last clause reads printed numbers alone. Figures ties the factor
and the exponent to the row, and nothing ties the share 0.86: at the advantage 2^-204 and the printed share of keys that pass, one power term loses at most the printed bits, beside the term 2^-124, which is larger. -/
def RowsFit : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → (∀ nonce finer, Fit (r.row t) (r.choice nonce finer)) ∧ Priced (r.row t) r.price 0 ∧
  flip (r.row t) .released ≤ 2 ^ (r.shown.flip : ℝ) ∧ 2 ^ (r.shown.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / r.shown.pass ≤ (2 : ℝ) ^ (r.shown.lost - 204 : ℝ)
/-- **Theorem 1 in numbers,** on runs with at most 2^44 opened attempts and no copied credit, at 2^128 calls of the hashes in all and 2^62 other moves. -/
def Figures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.row t), D.Near (r.choice nonce finer) → ∀ (U : Type) i w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
    hashes (r.row t) q (4 * n) ≤ 2 ^ 128 → n ≤ 2 ^ 62 → let B := front D i (toCounts r.price D 𝒜)
    chance r.price D i 0 w 𝒜 ≤ 1 / 2 ^ 189 + (1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w B ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (toTarget D B) ^ r.power)) / D.passRate
end RimeCapped.Levers.Earned
