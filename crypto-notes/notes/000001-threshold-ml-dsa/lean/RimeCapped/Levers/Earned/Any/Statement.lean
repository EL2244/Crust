import RimeCapped.Levers.Earned.Statement
import RimeCapped.Levers.Statement.Any.Rows
/-! # Earned responses with levers, for any signer set

This is Theorem 1 of proofs/rime-earned.md for any T of N, with the levers of proofs/rime-capped-levers.md, at row 5 of specs/rime-earned.md. The game is that of
RimeCapped/Levers/Statement/Any/Game, with the credit, Open and Respond of Levers/Earned/Statement at each holder. A request names the party to which it goes and its
caller there, so each holder has credits of its own. **Q_a is a count of the game at each party. No party stops at it, Open needs no approval, and nothing is claimed on runs that
pass it or that copy more than cp credits.** Rationed shows that the condition is idle for an adversary that sends each party at most Q_a/K requests for Open and makes at most cp
copies. At row 5, 2^41 Opens at one holder pass the count, and no copy is borne.

*What the bound rests on.* It is the bound of Levers/Statement/Any with the limits of Levers/Statement.lean, at four times the moves: an ideal key, typed random oracles, random
functions under the keys of holders and of pairs, classical calls, T - 1 corrupt parties that are fixed at the start, MLWE and SelfTargetMSIS with two hash calls, times the flip
in the released win. Row 5 has grid pieces, so it ends at MLWE with a rounded secret at the widths 5.19 and 1.72, an assumption of its own, with a distinguisher that is a formula.
The chance is that of a win together with passed checks in one run. The bound in numbers stays above 2^-124, and it says nothing if all checks pass with no more than this chance.
The reductions also run Off, the moves of candidates, the score, the tests and the samplers, and no work is counted. One Reveal at any holder excuses a message
for good, and the released win excuses each
pick whose flag all honest signers of a view sent set.

*What the types give.* No state is copied, each request is one act, a credit starts at 0 and passes to no other caller, and failed draws of pieces are conditioned away. An
admission and a check that refuse all are sound too, and then each chance is 0. Witness/SignClaims plays sessions to a signature.

*What is left out.* Corollary 1, key generation and further runs, each κ₀ but 130, row 6 of the proof, figures at continuous errors, checks at Open, listed sets, rows with no check,
ML-DSA-87's format, the key on small groups, adaptive corruption and the new values in the label of the token. -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet
open Classical Finset Function Real Common Levers.Row
open RimeEarned (Price Purse Answer Seen)
open RimeCapped.Any (Masked sevenOfTen)
open Levers.Any (Party Input Key Checks Keyed Released respond)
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
variable (a : Rho × Mat) (key : Key G)
/-- The steps of the base, with no (C2) at Open. -/
def step : (m : Any.Move G) → Any.State G → Any.Code D (m.Reply D × Any.State G)
  | .open h F S list sums, s => s.take D h fun i => fun
    | .committed u => do
      let gid ← need s.gid; let t ← need s.key
      test (∃ n, S.at n = i ∧ list n = (u.cm, u.cm'))
      let fd : Dig ← Any.Code.ask D (.file gid F)
      let v : Any.Opened G := ⟨u, (s.books i).next, S, list, sums, ← Any.Code.ask D (.view gid fd S list sums), (a, t), F⟩
      pure (u.sd, s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
    | _ => failure
  | m, s => Any.answer D a key m s
/-- One masked response, which the game counts at the holder i. -/
def give (h : ℕ) (i : Party G) (v : Any.Opened G) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) (j : Fin G.ρ.K) :
    StateT (Any.State G) (Any.Step D) Masked := fun s => do
  let r ← need (ready j)
  pure (← respond D i key v j r, s.put h i (.flagged v ready) ((s.books i).answered (v.first + j) r.1.I r.1.c))
/-- Respond waits if the credit is short, and else sends all responses of the list or erases the state. -/
def party : (m : Request G U) → Any.State G × Purses G U → Any.Code D (m.Reply D × Any.State G × Purses G U)
  | .base u m, (s, p) =>
    (turned D p u m).elim ((fun r => (r.1, r.2, after pr D p u m r.1)) <$> step D a key m s) fun no => pure (no, s, p)
  | .respond u h js, (s, p) => if ¬ p.Owns h u then pure (.refused, s, p) else if p.Short pr u js then pure (.wait, s, p) else
    (fun r => r.1.elim (.refused, r.2, p) fun z => (.sent z, r.2, p.pay pr h u js)) <$> s.take D h fun i => fun
      | .flagged v ready => do test (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome); (js.mapM (give D key h i v ready)).run s
      | _ => failure
  | .copy u v, (s, p) => pure ((), s, p.copy pr u v)
def start : Any.State G × Purses G U := (⟨none, none, [], fun _ => .empty, [], []⟩, .empty)

/-! ## The game -/
/-- The wins of the base, on runs in which at most Q_a attempts passed Open at each holder and at most cp credits were copied in all. No party keeps or enforces
these counts, Open needs no approval, and nothing is claimed on other runs. The win asks that all checks pass. -/
def play (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s, p) ← (𝒜 (a, key.shown, checks)).serve (party pr D a key) start
  s.key.elim (pure False) fun t => ((key.Passes checks ∧ (∀ i, (s.books i).att ≤ G.ρ.Qa) ∧ p.copies ≤ cp) ∧ ·) <$>
    forged (Any.Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
def chance (cp : ℕ) (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (play pr D cp w 𝒜))
/-- At most q calls of the oracles and n other moves. -/
def Counted (𝒜 : Attacker D U) (q n : ℕ) : Prop := ∀ y, Law.Calls Request.isOracle (𝒜 y) q ∧ Law.Calls (!·.isOracle) (𝒜 y) n

/-! ## The reduction -/
/-- The flags that the layer has seen. -/
def marks (f : ℕ → Fin G.ρ.K → Bool) : (m : Any.Move G) → m.Reply D → ℕ → Fin G.ρ.K → Bool
  | .sign h .., r => update f h (r.getD fun _ => false)
  | .open h .., _ | .refine h .., _ | .reveal h .., _ | .expire h, _ => update f h fun _ => false
  | _, _ => f
/-- The layer keeps the credits and the flags, and passes all else on. -/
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
def Counts : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) a key (B : Prog (Request G U) (Request.Reply D) Forgery),
  Leaves (fun r => ∀ i, let b := r.2.1.books i; pr.D * b.res ≤ b.att + r.2.2.copies * pr.C ∧ b.res ≤ pr.cap * (b.att / G.ρ.K))
    (B.serve (party pr D a key) start)
/-- **A rationed adversary keeps the counts,** at each holder i to which its callers together send at most o requests for Open. -/
def Rationed : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) a key (B : Prog (Request G U) (Request.Reply D) Forgery) i o cp,
  Law.Calls (Request.isOpen i) B o → Law.Calls Request.isCopy B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve (party pr D a key) start) t).support, (r.1.2.1.books i).att ≤ G.ρ.K * o ∧ r.1.2.2.copies ≤ cp
/-- **From earned responses to two counts.** -/
def ToCounts : Prop := ∀ (G : Sharing) pr cp, Priced G.ρ pr cp → 0 ≤ G.ρ.pool1 → 0 ≤ G.ρ.pool2 → ∀ (D : Any.Draws G) (U : Type) (𝒜 : Attacker D U),
  (∀ w, chance pr D cp w 𝒜 ≤ Any.chance D w (toCounts pr D 𝒜)) ∧
    ∀ q n, Counted D 𝒜 q n → Any.Counted D (toCounts pr D 𝒜) q (pr.cap * n)
/-- **Theorem 1 for any signer set,** with its second and third remark, and on grid pieces also from MLWE with continuous errors. -/
def Unforgeable : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Priced G.ρ pr cp → ∀ D : Any.Draws G, D.Near κ → ∀ (U : Type) w (𝒜 : Attacker D U) q n,
  Counted D 𝒜 q n → let B := Any.front D (toCounts pr D 𝒜); let target := World.rom.stmsis65 (Any.toTarget D B)
    chance pr D cp w 𝒜 ≤ Any.bound (G := G) κ ℓ w q (pr.cap * n) (Any.keyTerm D w B) target ∧ (¬ G.stock →
      chance pr D cp w 𝒜 ≤ Any.bound (G := G) κ ℓ w q (pr.cap * n) ((1 + 1 / 2 ^ 14) * Any.continuousTerm D w B) target)
/-- The calls of H of the solver of SelfTargetMSIS, of the distinguisher for stock pieces, and of the program inside the one for grid pieces. Work is not counted. -/
def Hosts : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Priced G.ρ pr cp → ∀ (D : Any.Draws G) (U : Type) w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
  ∀ a t, let B := Any.front D (toCounts pr D 𝒜); let m := q + 2 * (pr.cap * n) + (2 * G.ρ.G + 2 ^ 19) * (Any.holders G * G.ρ.Qa)
    Law.Calls (fun _ => true) (Any.toTarget D B a t) (m + 3) ∧ Law.Calls (fun _ => true) (Any.toStock D w B a t) (m + 7) ∧
      ∀ (S : Any.Source G) k s, Law.Calls (fun _ => true) (Any.Box.run true S a.2 (Any.Sim.wins w a k t (B (a, k, s)))) (m + 7)

/-! ## Row 5 -/
/-- The integers of the row, as for one signer set, then X1, X2 and the sharing. The row reads none of pk, sq, hW, hA, hB, R1 and R2. -/
structure Ints extends Earned.Ints where (X1 X2 : ℕ) (shape : RimeCapped.Any.Shape)
def rows : List Ints :=
  [⟨⟨5, 7, 477, 1822, 4363, 17453, 16, 22, 3, 44, 34,
    9, 8, 10, 9806561335465988027, 11033449601269437056, 8496332006061200525,
    4, 200, 51549, 10, 7, 2048, 55296, 1152, 9, 19, 304, 27846,
    52499738, 5765212, 54200, 3703, 4594, 13155577, 36197, 53, 50000000, 61644, 552,
    [30500000, 24700000, 18800000, 13700000, 9310000, 6020000, 3660000, 2120000, 1160000, 595000, 291000, 135000, 58900, 24500, 9650, 3630, 1300, 437, 144, 44, 14, 4, 2, 1, 0]⟩,
    28296000, 3107300, sevenOfTen⟩]
/-- The order a and the split R are those of Table 14 of the specification, and the share of runs in which all checks pass is an estimate there. -/
def picked : Picks :=
  ⟨16384, 64, 1.632e-9, [82300, 86700, 89900, 92400, 94500, 96300, 97900, 99300, 100600, 101800, 102900, 104000, 105000, 106100, 108200, 138560],
    [6.110e-1, 4.950e-1, 3.770e-1, 2.749e-1, 1.870e-1, 1.211e-1, 7.372e-2, 4.280e-2, 2.350e-2, 1.212e-2, 5.971e-3, 2.804e-3, 1.247e-3, 5.348e-4, 2.216e-4, 9.064e-5, 3.734e-5, 1.590e-5, 7.603e-6, 4.178e-6, 2.858e-6, 2.275e-6, 2.126e-6, 2.040e-6, 1.896e-6, 1.432e-6, 1.153e-6, 9.492e-7, 7.913e-7, 6.593e-7, 5.467e-7, 4.474e-7, 3.612e-7, 2.9e-7, 2.2e-7, 1.5e-7, 8.7e-8, 3.8e-8, 5.5e-9, 8.2e-12]⟩
def shown : Printed := ⟨0.881, 1.54, 0.96, 1.0⟩
/-- Off, the score, the list of sets of ranks, the filters, the admission and the check on one rest. -/
structure Programs (r : Ints) where
  (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
  (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin r.nl → Challenge) → Fin r.nl → ℕ) (sets : Fin r.nl ↪ Finset (Fin 16))
  (passes : Challenge → Prop) (admits : Sets true r.m → Challenge → Prop)
  (check : Centre → (Fin r.nc → Option (Sets true r.m × Challenge)) → Prop)
namespace Ints
variable (r : Ints)
/-- The square of ν_δ, read at the peak 2401, which all c' of 48 terms meet. It lies above the value of the specification, so the premise on the check is weaker. -/
def rounding : ℚ := (2401 * 1280 * r.b1 + (2401 * (1280 * r.bA + 256 * r.bW) + 48 ^ 2 * 5 * r.m * (r.bB - r.bA)) : ℕ) / 2 ^ 62
abbrev row (t : Programs r) : Row :=
  { r.toInts.row ⟨t.off, t.rate, t.sets, t.passes, t.admits, fun x => t.check (real x)⟩ with
    σ1 := √(r.shape.m0 * (r.X1 / 2 ^ 20)), σ2 := √(r.shape.m0 * (r.X2 / 2 ^ 20))
    ϑ1 := r.a1 / 2 ^ 16 / (r.shape.m0 * (r.X1 / 2 ^ 20)), ϑ2 := r.a2 / 2 ^ 16 / (r.shape.m0 * (r.X2 / 2 ^ 20))
    NA' := 1.0017 / (523776 / r.L : ℕ), NW' := 1.0015 / (523776 / r.L0 : ℕ)
    level z := if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding else √(picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) }
abbrev sharing (t : Programs r) (C : {U : Finset (Fin r.shape.N) // #U = r.T - 1}) : Sharing where
  ρ := r.row t; N := r.shape.N; stock := false
  σ1 := √(r.X1 / 2 ^ 20); σ2 := √(r.X2 / 2 ^ 20); γ := r.shape.gam / 2 ^ 8
  sizes := (r.shape.sizes.map (·.1)).toFinset
  v k := ((r.shape.sizes.lookup k).elim 0 (·.1) : ℕ) / 2 ^ 8
  weight k k' := ((r.shape.sizes.lookup k).elim 0 (·.2.getD (k' - 1) 0) : ℕ) / 2 ^ 12
  check := t.check; C := C; bound _ := ((r.row t).NA', (r.row t).NW'); bound' _ := ((r.row t).NA', (r.row t).NW')
def choice (nonce finer : ℝ) : Choice :=
  { r.toInts.choice nonce finer with a := picked.a, R := picked.R, Γ0 := picked.Γ0, p z := picked.rates.getD z 0 }
end Ints
def power : ℝ := (1 - 1 / (picked.a * (1 - 1 / picked.R))) * (1 - 1 / 2 ^ 14)
/-- The premises on the tests. For the filters of the specification the share of fit challenges is measured, and is a premise here. -/
structure Programs.Sound {r : Ints} (t : Programs r) : Prop where
  passes : ∀ c, (r.row t).Fits c → c ∈ Ball
  share : 1 / 2 ^ 11 ≤ fitShare (r.row t)
  admits : ∀ I c, t.admits I c → (r.row t).Admissible I c
  check : ∀ x s, t.check x s → (r.row t).excess x ≤ 0 ∧ ∀ z < r.counts.length,
    #{i | ∀ y ∈ s i, t.admits y.1 y.2 ∧ (r.row t).level z < (r.row t).nu y.1 y.2 x} ≤ (r.row t).count z
/-- The row meets the premises of the theorem, with the printed flip. The last clause reads printed numbers alone: at the advantage 2^-204 and the printed share
of runs that pass, one power term loses at most the printed bit, far under the constant 2^-124. Figures ties the factor and the exponent to the row, and nothing ties the share 0.96. -/
def RowsFit : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → (∀ C nonce finer, Any.Fit (r.sharing t C) (r.choice nonce finer) r.shape.ℓ) ∧
  Priced (r.row t) r.price 0 ∧ flip (r.row t) .released ≤ 2 ^ (shown.flip : ℝ) ∧
  2 ^ (shown.factor : ℝ) * (1 / 2 ^ 204) ^ power / shown.pass ≤ (2 : ℝ) ^ (shown.lost - 204 : ℝ)
/-- R_b is 2^20 times the variance of a rest, rounded up. The term for the key is read at the printed widths or above them. -/
def Widths : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C, let G := r.sharing t C
  (⌈r.shape.m0 * r.X1⌉₊ = r.R1 ∧ ⌈r.shape.m0 * r.X2⌉₊ = r.R2) ∧
    (5.194 : ℝ) ≤ √(kept G.σ1 (Any.holders G * G.ρ.pool1) - 1 / 2 ^ 18) ∧ (1.721 : ℝ) ≤ √(kept G.σ2 (Any.holders G * G.ρ.pool2) - 1 / 2 ^ 18)
/-- **Theorem 1 in numbers,** on runs with at most 2^44 opened attempts at each party and no copied credit, at 2^128 calls of the hashes in all and 2^62 other moves. The key is
ideal. With key generation the constant of proofs/rime-capped-any.md, read at this row by hand, passes 2^-124 at one run and stays under 2^-95 at 2^24 runs. The runs multiply both
advantages, and those against ML-KEM, the identity signatures and F join. -/
def Figures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ C (nonce finer : ℝ), nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Any.Draws (r.sharing t C), D.Near (r.choice nonce finer) → ∀ (U : Type) w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
    Any.hashes (r.sharing t C) q (4 * n) ≤ 2 ^ 128 → n ≤ 2 ^ 62 → let B := Any.front D (toCounts r.price D 𝒜)
    chance r.price D 0 w 𝒜 ≤ 1 / 2 ^ 124 + 2 ^ (shown.factor : ℝ) * (Any.keyTerm D w B ^ power +
      flip (r.row t) w * World.rom.stmsis65 (Any.toTarget D B) ^ power)
end RimeCapped.Levers.Earned.AnySet
