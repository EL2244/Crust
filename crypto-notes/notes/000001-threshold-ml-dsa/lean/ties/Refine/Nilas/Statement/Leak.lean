import Refine.Nilas.Statement.GameU
import Nilas.Statement.LeakWhole
/-!
# The game on the code, with leaks of single runs

The game of `Statement/Game.lean` with one more move. **Leak** shows what one run drew for its key and sessions, used or not: the seed and the bytes of
its share and of each nonce, and the party's lasting secret. It shows neither the identity key nor the coins of the run's vouch,
as in the model, and the step to a forgery against the standard needs both hidden. A host that keeps both in another process needs the step of `Statement/Apart.lean`. It corrupts nobody, the run goes on, and the adversary may leak it
again. The two wins are those of the model (`Nilas.Leak`). In the first, a party counts as corrupt for a certificate if a run of it
finished on the certificate's string and all such runs leaked. In the second (`whole`), it counts as corrupt if any run of it leaked.

The reduction `toLeak` draws the bytes of a share or a nonce when they are first shown (`backFrom`), and notes them. It draws the lasting
secrets itself. The draws read fresh bytes here, so a lasting secret that was shown does no work. With weak seeds it would, and no
claim joins this game to `Statement/Seeded.lean`. A Leak only reads: no move copies a run or sets it back. The other idealizations and
duties are those of `Statement/Game.lean`.
-/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Common Rust nilas Classical Function MeasureTheory ShortLived
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few fewQ forger mainTerms

/-! ## The game -/
/-- A move of the game on the code, or a Leak of the run with this number. -/
abbrev Move (Y : Setting) := Code.Move Y ⊕ ℕ
/-- The draw of a share and of each nonce. -/
abbrev Draws := Drawn × (ℕ → Option Drawn)
variable {Y : Setting}
abbrev Reply : Move Y → Type := Two Code.Move.Reply fun _ => Option (Dig × Draws)
/-- The state of the game on the code, and the numbers of the leaked runs. -/
abbrev State := Code.State × List ℕ
def host (X : Oracles → nilas.Ext) (O : Oracles) : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (Reply x × State)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> Code.host X O x s.1
  | .inr ℓ, s => pure (match s.1.runs ℓ with
    | some r => (some ((s.1.parties.map (·.lasting)).getD r.p 0, r.share, r.nonces), s.1, ℓ :: s.2)
    | none => (none, s))
/-- The run finished on the string `st`. -/
def Finished (r : Run) (st : Bytes) : Prop := (∃ x, r.stage = .signer x) ∧ r.vouch = st
/-- The state in which a party also counts as corrupt if a run of it finished on `st` and all such runs leaked. -/
def exposed (st : Bytes) (s : State) : Code.State := { s.1 with corrupt := (s.2.filterMap fun ℓ => ((s.1.runs ℓ).filter fun r =>
  Finished r st ∧ ∀ k r', s.1.runs k = some r' → r'.p = r.p → Finished r' st → k ∈ s.2).map (·.p)) ++ s.1.corrupt }
/-- The state in which a party also counts as corrupt if any run of it leaked. -/
def touched (s : State) : Code.State := { s.1 with corrupt := (s.2.filterMap fun ℓ => (s.1.runs ℓ).map (·.p)) ++ s.1.corrupt }
/-- The state that the test of a win reads. -/
def tested [nilas.Ext] (whole : Bool) (o : Output) (s : State) : Code.State := if whole then touched s else
  match verdict o with
  | some (some v) => exposed v.2 s
  | _ => s.1
abbrev Adversary (Y : Setting) := (Rho × Mat) × List Bytes → Prog (Move Y) Reply Output
def game (whole : Bool) (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure True
  | some ps => do
    let r ← (A (a, ps.map Party.key)).serve (host C.X (C.O g a)) (⟨ps, [], fun _ => none, 0, [], false, []⟩, [])
    pure (@wins Y (C.X (C.O g a)) r.1 (@tested (C.X (C.O g a)) whole r.1 r.2))
def chance (whole : Bool) (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g (game whole C g n A) True ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure

/-! ## The reduction to the model's game with leaks -/
/-- The notes of `Code.relay`, the bytes that were shown, by run and by nonce (`none` for the share), and the lasting secrets. -/
structure Book where (notes : Notes) (shown : ℕ × Option ℕ → Option Fresh) (lasting : List Dig)
/-- The draws of a run, from the values that the model shows: the bytes in `c`, and else a draw by `backFrom`. -/
def draws (c : Option ℕ → Option Fresh) (r : Note) (m : Nilas.Run Bytes Y.row.b) : PMF Draws := do
  let D ← (c none).elim (Y.shareBack (m.s, m.op)) PMF.pure
  let ns ← each r.made fun n => match r.nonces n.val, (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val) with
    | some seed, some e => (fun D => some (seed, D)) <$> (c (some n.val)).elim (Y.nonceBack (e.y, e.op)) PMF.pure
    | _, _ => PMF.pure none
  pure ((r.share, D), fun n => if h : n < r.made then ns ⟨n, h⟩ else none)
/-- The book after the draws `l` were shown. -/
def Book.noting (b : Book) (l : List (ℕ × Draws)) : Book :=
  { b with shown := fun z => (((l.lookup z.1).bind fun d => z.2.elim (some d.1) d.2).map (·.2)).or (b.shown z) }
abbrev Below (Y : Setting) := Prog (Nilas.Leak.Call Y.P Y.I) (Nilas.Leak.Reply Y.P Y.I)
def ask (x : Nilas.Leak.Call Y.P Y.I) : Below Y (Nilas.Leak.Reply Y.P Y.I x) := call x
def relay : (x : Move Y) → Book → Below Y (Reply x × Book)
  | .inl (.corrupt p), b => do
    match ← ask (.inl (.corrupt p)) with
    | some v => do
      let mine := (b.notes.runsOf p).zip v.2
      let ds ← sample (mine.mapM fun x => draws (fun k => b.shown (x.1.1, k)) x.1.2 x.2 : PMF _)
      pure (some ({ v.1 with lasting := b.lasting.getD p 0 }, coinsOf p b.notes.coins, ds),
        Book.noting { b with notes := { b.notes with corrupt := p :: b.notes.corrupt } } ((mine.map (·.1.1)).zip ds))
    | none => pure (none, b)
  | .inl x, b => (fun r => (r.1, { b with notes := r.2 })) <$> (Code.relay x b.notes).via fun y => ask (.inl y)
  | .inr ℓ, b => do
    match ← ask (.inr ℓ), b.notes.runs ℓ with
    | some m, some r => (fun d => (some (b.lasting.getD r.p 0, d), b.noting [(ℓ, d)])) <$> sample (draws (fun k => b.shown (ℓ, k)) r m)
    | _, _ => pure (none, b)
/-- The first book, with the lasting secrets `l`. -/
def start (l : List Dig) : Book := ⟨⟨[], fun _ => none, 0, []⟩, fun _ => none, l⟩
/-- One lasting secret for each of `n` parties. -/
def secrets (n : ℕ) : PMF (List Dig) := List.ofFn <$> each n fun _ => unif Dig
def toLeak (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) : Nilas.Leak.Adversary Y.P Y.I := fun i => do
  let l ← sample (secrets i.2.length)
  (fun r => r.1.read (mat i.1)) <$> (A i).serve relay (start l)

/-! ## The claims -/
def Move.isOracle : Move Y → Bool := Sum.elim Code.Move.isOracle fun _ => false
def Move.isOffer : Move Y → Bool := Sum.elim Code.Move.isOffer fun _ => false
/-- At most `qS` moves other than oracle calls, Leaks among them, at most `U` Offers, and at most `w` signatures. -/
def Moves (A : Adversary Y) (qS U w : ℕ) : Prop := ∀ i,
  (A i).Calls (fun x => !Move.isOracle x) qS ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **A win on the code is a win in the model's game with leaks**, for both wins, at the same counts and under the same rules on
oracles. The term `n / 2^256` pays for an identity key whose seed is `ρ`. -/
def Carried : Prop := ∀ (Y : Setting) (C : Calls Y) (n : ℕ) (A : Adversary Y), Y.Ok → let B := toLeak C.mat A
  chance false C.toOutside n A ≤ ENNReal.ofReal (Nilas.Leak.chance Y.P Y.I n B) + n / 2 ^ 256 ∧
  chance true C.toOutside n A ≤ ENNReal.ofReal (Nilas.Leak.whole Y.P Y.I n B) + n / 2 ^ 256 ∧
  (∀ qS U w, Moves A qS U w → Nilas.Leak.Moves Y.P Y.I B qS U w) ∧
  (∀ q, (∀ i, (A i).Calls Move.isOracle q) → ∀ i, (B i).Calls Nilas.Leak.Call.isOracle q) ∧
  ∀ v : Rules, v.Bounds Move.isOracle A → v.Bounds Nilas.Leak.Call.isOracle B
/-- **The code is unforgeable when runs leak**: the model's bounds at each row, against classical adversaries with `q` oracle calls
and under the rules `v` on oracles. -/
def Secure : Prop := ∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ) (A : Adversary Y), Y.Ok → Nilas.Bounded Y.I qI →
  Moves A qS U w → let B := toLeak C.mat A
  (∀ q, (∀ i, (A i).Calls Move.isOracle q) → chance false C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.Leak.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n q qS U w qI B) + n / 2 ^ 256) ∧
  ∀ v : Rules, v.Bounds Move.isOracle A → chance false C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.Leak.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS U w qI B v) + n / 2 ^ 256

abbrev Attacker (Y : Setting) := Quantum.Attacker ((Rho × Mat) × List Bytes) (Move Y) Reply Output
/-- The quantum program that the reduction makes of a quantum adversary. -/
def relayed (mat : Rho × Mat → Rho → Mat) (A : Attacker Y) :
    Quantum.Attacker ((Rho × Mat) × List Bytes) (Nilas.Leak.Call Y.P Y.I) (Nilas.Leak.Reply Y.P Y.I) (Nilas.Output Y.I) :=
  ⟨A.S, A.start, fun i => .draw (secrets i.2.length) fun l => (A.tree i).serve relay (fun o _ => pure (o.read (mat i.1))) (start l)⟩
/-- The adversary with each forgery on a list that holds a key twice dropped. The crate's verifier refuses these. -/
def few (A : Adversary Y) : Adversary Y := fun i => Output.drop 1 <$> A i
/-- The same as a classical last step of a quantum adversary. -/
def fewQ (A : Attacker Y) : Attacker Y := ⟨A.S, A.start, fun i => ending (Output.drop 1) (A.tree i)⟩
/-- **The reduction keeps a quantum adversary quantum**, with the same counts, so `Nilas.Leak.Solvers` and `SolversU` apply to it.
Dropping forgeries keeps moves and counts. -/
def StaysQuantum : Prop := ∀ Y : Setting,
  (∀ X O, Law.Pointwise Move.isOracle (fun _ => true) 1 (host (Y := Y) X O)) ∧
  ∀ mat (A : Attacker Y) q d h, A.Caps Move.isOracle 1 q d h → (relayed mat A).Caps Nilas.Leak.Call.isOracle 1 q d h ∧
    (∀ i, Alike (toLeak mat A.shadow i) ((relayed mat A).shadow i)) ∧ (fewQ A).shadow = few A.shadow ∧
    (fewQ A).Caps Move.isOracle 1 q d h ∧ ∀ qS U w, Moves A.shadow qS U w → Moves (few A.shadow) qS U w

/-- The forgers against the standard for party `p`. The first is `Code.forger` around `Nilas.Leak.toEuf`, and the second, for Theorem B of proofs/nilas.md, is
`Code.forger` itself at `Nilas.Leak.gather`. -/
def forger (Λ : Layout) (n p : ℕ) : (whole : Bool) → Nilas.Leak.Adversary Y.P Y.I → Forger
  | false, B => fun pk => (Nilas.Leak.toEuf Y.P Y.I n p B pk).via fun
    | .inl y => (fun (o : Fips204.Long) i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> call (R := Fips204.RealReplies) (.inl (Λ.e.symm y).1)
    | .inr m => Option.map (.replicate 32 0 ++ ·) <$> call (R := Fips204.RealReplies) (.inr m)
  | true, B => Code.forger Λ n p (Nilas.Leak.gather Y.P Y.I B)
/-- The forgeries of identity keys against the standard, MSIS if two signatures may be output, and `f` times MLWE and
SelfTargetMSIS for each Offer, at the reductions of `Nilas.Leak`. -/
def mainTerms (Λ : Layout) (G : Stream) (n U w : ℕ) (f : ℝ) (B : Nilas.Leak.Adversary Y.P Y.I) : ℝ :=
  ∑ p ∈ Finset.range n, againstStandard G (Mldsa.par Y.ids) (forger Λ n p false B) +
    (if 1 < w then World.rom.msis65 (Nilas.Leak.toMsis Y.P Y.I n B) else 0) + f * ∑ u ∈ Finset.range U,
      (max 0 (World.rom.mlwe65 (toKey Y.row.widths (Nilas.Leak.toCore Y.P Y.I n U u B))) +
        World.rom.stmsis65 (toSis Y.row.widths (Nilas.Leak.toCore Y.P Y.I n U u B)))
/-- **With numbers, and FIPS 204 as the identity scheme** (ML-DSA-65 or ML-DSA-87). The premises and small terms are those of
`Nilas.Leak.AtRows` and `AtRowsQuantum`. The identity terms are forgeries against the standard's internal algorithms, with the bounds
on loops that `Statement/Stock.lean` names. `Forgers` carries them further. -/
def SecureStock : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (n qS U w qI : ℕ),
  Y.Ok → Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → let mat := fun a => Fips204.matrixOf (S.G' a) Mldsa.used
  let e := Nilas.Leak.extra Y.P qS qI
  (∀ (A : Adversary Y) q, Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) →
    Nilas.calls Y.P n (q + e) (2 * qS + n) w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance false S.toOutside n A ≤ ENNReal.ofReal (mainTerms Λ G n U w 1.004 (toLeak mat A) + 1 / 2 ^ 203) + n / 2 ^ 256) ∧
  ∀ (A : Attacker Y) (q d h N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    q + h + (Nilas.own Y.P n (2 * qS + n) w qI + e) ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
    chance false S.toOutside n A.shadow ≤ ENNReal.ofReal (mainTerms Λ G n U w 1.006 (toLeak mat A.shadow) +
      N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359) + n / 2 ^ 256

/-- **Theorem B of proofs/nilas.md when runs leak**, for a party none of whose runs leaked, under the assumptions that `Statement/GameU.lean` lists. The
bounds are the model's at `R = 1`, classical and under the rules. With FIPS 204 as the identity scheme, and for at most `2^128` calls
and `2^40` Offers, the classical bound has the terms and figures of `Code.SecureStockU`. So has the quantum one, where `C` bounds the
classical calls of one run and `N` all calls. -/
def SecureU : Prop :=
  (∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ) (A : Adversary Y), Y.Ok → Nilas.Bounded Y.I qI → Moves A qS U w →
    let B := Nilas.Leak.gather Y.P Y.I (toLeak C.mat (few A)); let e := Nilas.Leak.extra Y.P qS qI
    (∀ q, (∀ i, (A i).Calls Move.isOracle q) → chance true C.toOutside n A ≤ ENNReal.ofReal (Nilas.U.classicalSide Y.P Y.I U
      Y.row.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n 1 (q + e) qS w qI B) + n / 2 ^ 256) ∧
    ∀ v : Rules, v.Bounds Move.isOracle A → chance true C.toOutside n A ≤ ENNReal.ofReal (Nilas.U.rulesSide Y.P Y.I U
      Y.row.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n 1 qS w qI B (v.under id e)) + n / 2 ^ 256) ∧
  (∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (n q qS U w qI : ℕ) (A : Adversary Y),
    Y.Ok → Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) →
    Nilas.calls Y.P n (q + Nilas.Leak.extra Y.P qS qI) qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance true S.toOutside n A ≤ ENNReal.ofReal (mainTermsU Λ G n 1 U w (1 + 1 / 2 ^ 23) (Nilas.Leak.gather Y.P Y.I
      (toLeak (fun a => Fips204.matrixOf (S.G' a) Mldsa.used) (few A))) + 1 / 2 ^ 203 + n / 2 ^ 149 + n / 2 ^ 240) + n / 2 ^ 256) ∧
  ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (n qS U w qI q d h C N : ℕ) (A : Attacker Y),
    Y.Ok → Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    h + Nilas.own Y.P n qS w qI + 2 * Nilas.Leak.extra Y.P qS qI + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → U ≤ 2 ^ 40 →
    N ≤ 2 ^ 256 → chance true S.toOutside n A.shadow ≤ ENNReal.ofReal (mainTermsU Λ G n 1 U w 1.002 (Nilas.Leak.gather Y.P Y.I
      (toLeak (fun a => Fips204.matrixOf (S.G' a) Mldsa.used) (fewQ A).shadow)) + N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 +
      n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496) + n / 2 ^ 256
open Fips204 in
/-- **The forgers of identity keys**, as in `Code.Outer`, `Code.SecureStock` and `Code.ForgersSolve`. Each has the same chance against
ML-DSA.Sign and ML-DSA.Verify. It asks for at most `qS` signatures, and against ML-DSA-65 it is bounded by a forger on ideal draws,
at terms that are paid once for each key: `2^-126` classically, and a gap of `2^-31` between the roots at `2^128` quantum calls in `2^64` layers, which adds about `2^-46.5` to the `2^-33` that a search among challenges is estimated to reach there,
beside the chance that ExpandA passes its bound. Around a quantum adversary of the model's game, which `StaysQuantum` gives,
all four forgers are quantum programs, with one call and two calls for each of its calls. -/
def Forgers : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (n p qI : ℕ), Nilas.Bounded Y.I qI →
  (∀ whole mat qS U w, let F (A : Adversary Y) := forger Λ n p whole (toLeak mat A); let e := Nilas.Leak.extra Y.P qS qI
    (∀ A s, againstStandard G s (F A) = (∫⁻ T, ENNReal.ofReal ((outerAt G s T).euf (Env.fixed T) (outward (F A))) ∂tables).toReal) ∧
    (∀ A q, Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) → let N := Nilas.calls Y.P n (q + e) qS w qI
      (∀ pk, (F A pk).Calls (·.isLeft) N ∧ (F A pk).Calls (·.isRight) qS) ∧
      (N ≤ 2 ^ 128 → qS ≤ 2 ^ 64 → againstStandard G ml65 (F A) ≤ againstIdeal G (F A) + matrixFails G Mldsa.used + 1 / 2 ^ 126)) ∧
    ∀ (A : Attacker Y) q d h, A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w → √(againstStandard G ml65 (F A.shadow)) ≤
      √(againstIdeal G (F A.shadow) + Fips204.inner G Mldsa.used q d (h + (e + Nilas.own Y.P n qS w qI)) qS) + Fips204.outer q d qS) ∧
  let real := byBlock (b := Y.P.b) Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))
  let ideal := byBlock (b := Y.P.b) Λ (R := IdealReplies) fun x => (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$>
    call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*> call (R := Two IdealReplies _) (.inl (.inl (.inr x)))
  let m := Nilas.perMove Y.P n qI
  Nilas.Leak.Solves Y.P Y.I Nilas.Point.law Sum.isLeft (forger Λ n p false) (fun _ : Unit => True) (fun _ => real) 1 m 2 ∧
  Nilas.Leak.Solves Y.P Y.I Nilas.Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger Λ n p false B pk.1)
    (fun _ : Unit => True) (fun _ => ideal) 2 (2 * m) 4 ∧
  Nilas.Leak.SolvesAround Y.P Y.I Nilas.Point.law Sum.isLeft (Code.forger Λ n p) (fun _ : Unit => True) (fun _ => real) qI 1 m 2 ∧
  Nilas.Leak.SolvesAround Y.P Y.I Nilas.Point.law Sum.isLeft
    (fun B => toIdeal false 1000 G Mldsa.used fun pk => Code.forger Λ n p B pk.1) (fun _ : Unit => True) (fun _ => ideal) qI 2 (2 * m) 4
end Refine.Nilas.Leaky
